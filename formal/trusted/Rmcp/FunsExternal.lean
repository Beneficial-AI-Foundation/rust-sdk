/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Aeneas
public import Rmcp.Types

/-!
External functions of the `rmcp` translation (`Rmcp.Funs` imports this module).

Started at plan step S04a from the template that Aeneas generated
(`formal/translation/Rmcp/FunsExternal_Template.lean`) for the translation of commit
`f8fb6a7` with the Charon settings of S04a part 2 (derived `Debug` impls excluded), Aeneas
`nightly-2026.08.20-5d08da4`. Since the D2 fallback (2026-11-23) the translated source is the
patched copy (patch 01 on origin/main 7caec76), which gives the same translation; the `Source:`
line numbers below refer to it. Plan steps S08 (HMAC and Base64 `prim` functions) and S09
(standard library, `HashMap`, clock) replaced every placeholder of the template by a
definition with the generated name and signature, keeping the template's `@[rust_fun]` attribute
where it has one (the external functions of other crates; the five opaque `rmcp` functions, the
four `prim` functions and `RequestStateCodec::now_ms`, have none in the template). **This module
declares no axiom.** The two things the models cannot compute are `opaque` constants, which
add no axiom: the HMAC-SHA256 reference function `ExtModel.hmacSha256` and the clock reading
`ExtModel.nowMs` (and, for the unused hasher, `ExtModel.sipHash13`). The 26 external functions
that the Phase 2 translation (plan step S21) added were temporary `opaque` placeholders; plan
steps S26/S27 replaced them by definitions (sections "Phase 2", plan Section 18): string and
`Arc` equality and deref; `Option::or_else`, `Option` equality, `Result::ok`, `slice::first`,
`slice::strip_suffix`, slice-array equality, `SlicePattern::as_slice` of arrays and
`RangeInclusive::contains`, each the `core` body transcribed; `str::parse` and
`i64::from_str` (Rust's radix-10 grammar and error kinds); and the `Ipv4Addr`/`Ipv6Addr`
functions transcribed from `core/src/net/ip_addr.rs`. None of them needs an `opaque` constant.
Translation patch 03 (human decisions 2026-11-24, targets R09–R15) added the models of the last
section, for `seal`/`seal_with`, `with_rs1_signing`/`with_rs1_fallback`, `open_json`/
`open_json_with` and `new_with_keyring`, with two more `opaque` constants (no axiom):
`ExtModel.randomState` (the hash keys of a new map) and `ExtModel.serdeJsonFromSlice` (the
outcome of a caller's `Deserialize` impl).
Translation patch 04 (human decisions 2026-11-25, targets K01–K20 of `skill.rs`) added the models
of the section "Public `skill.rs` API": the twelve `skill::prim` wrappers and 28 functions of
`core`, `alloc`, `std`, `serde_json` and `unicode-general-category`, with three more `opaque`
constants (no axiom): `ExtModel.sha256`, `ExtModel.nfkc` and `ExtModel.generalCategory`.
Translation patch 05 (human decisions 2026-11-25, targets N01, N03–N11 of `metadata_resolver.rs`)
added the models of the section "`metadata_resolver.rs` address policy": the five
`metadata_resolver::prim` functions, three functions of `url` and eight of `core` and `alloc`,
with five more `opaque` constants (no axiom): `ExtModel.urlParse`, `ExtModel.urlHost`,
`ExtModel.urlHostStr`, `ExtModel.systemLookup` and `ExtModel.proxyEnvValues` (an environment
reading, under the review rule of `ExtModel.nowMs`).
Translation patch 06 (human decisions 2026-11-26 and 2026-11-27, AD1–AD8, targets A04–A10 of
`auth.rs`) added the models of the section "`auth.rs` OAuth metadata URL and issuer checks": the ten `auth::prim`
functions, seven functions of `url::Url` and two of `core`, with seven more `opaque` constants (no
axiom): `ExtModel.urlScheme`, `ExtModel.urlPath`, `ExtModel.urlFragment`, `ExtModel.urlPort`,
`ExtModel.urlSerialization`, `ExtModel.urlJoin` and `ExtModel.issuerUrl`.
Translation patch 07 (human decisions GD1 and GD2, 2026-11-27, targets G01–G04 of
`mcp_headers.rs`) added the models of the section "`mcp_headers.rs` header-value encoding": the
eight `mcp_headers::prim` functions (padded standard Base64 by renaming the alphabet of the
Base64url models, which are unchanged) and three functions of `core`, with no `opaque` constant
and no axiom.
Translation patch 08 (human decision XD1, 2026-11-28, targets X01–X75 of
`elicitation_schema.rs`) added the models of the section "Elicitation schema builders": the two
`elicitation_schema::prim` functions and seven functions of `core` and `alloc`, with no `opaque`
constant and no axiom.
Translation patch 09 (human decision YD1, 2026-11-29, targets Y01–Y27 of `meta.rs`) added the
models of the section "`_meta` helpers": the 13 `meta::prim` wrappers (`string_value`,
`extend_map`, which is how `Map::extend` is reached, and the (de)serializers of the reserved
`_meta` values: exact `NumberOrString` codecs for `ProgressToken`/`RequestId`, the
`ProtocolVersion` decoder, the `LoggingLevel` codecs, and the `Implementation` and
`ClientCapabilities` codecs over the opaque outcomes) and six functions of `core` and
`serde_json`: the `str` order (`Ord::cmp`, `PartialOrd::partial_cmp`), `Option::and_then`,
`Map::get` and `Map::default`, and `Value::as_str`. It added five `opaque` constants (no axiom):
`ExtModel.f64IntegralToI64`, `ExtModel.decodeImplementation`, `ExtModel.encodeImplementation`,
`ExtModel.decodeClientCapabilities` and `ExtModel.encodeClientCapabilities`; and it removed the
opaque carrier `ExtModel.SerdeJsonValue` from `Rmcp.TypesExternal`, where `serde_json::Value` and
`serde_json::Number` are now inductive mirrors of the Rust enums.
Translation patch 10 (human decision QD2, 2026-11-29, targets Q01–Q16 of `task.rs`) added the
models of the section "`task.rs` Tasks API": the three `task::prim` message functions,
`Option::ok_or_else` and `PartialEq<&str>` of `Cow<str>`, with no `opaque` constant and no axiom.
Translation patch 11 (targets L01–L18 of `tool.rs`) added the models of the section "`tool.rs`
Tool builders": the `tool::prim` constructor wrapper `object_value`, `AsRef` of `Arc` and `Clone`
of `serde_json::Map<String, Value>`, with no `opaque` constant and no axiom.
The `resource.rs` cycle (targets U01–U19, no translation patch) added the model of the section
"`resource.rs` builders": `From<&str>` of `String`, with no `opaque` constant and no axiom.
Translation patch 12 (human decisions BD1 and BD2, 2026-11-30, targets B01–B30 of `content.rs`)
added the model of the section "`content.rs` content blocks": `String::new`, with no `opaque`
constant and no axiom.
The conventions below apply to all models.

Ordering note (S21): the generated external `core.result.Result.ok` shadows Aeneas' `ok` for
every declaration after it in the namespace `core.result.Result` (and for proofs that open it), so
such code must write `Aeneas.Std.Result.ok`; the models above it (`is_err`, `map_err`) are
unaffected.

Each definition returns `ok` exactly where the Rust function returns and `fail` where it
panics, with the exceptions stated in its docstring. Two conventions apply throughout:

* **Memory.** Allocation failure (out of memory) is not modelled (plan Section 4: unlimited
  memory is not established). A `String` that would grow beyond `isize::MAX` bytes is a
  deterministic Rust panic ("capacity overflow": `RawVec::grow_amortized`, lines 524–555 of
  `alloc/src/raw_vec/mod.rs`, through `finish_grow`, lines 565–588, and
  `RawVec::try_allocate_in`, lines 466–504, compute the layout with `layout_array`, lines
  935–941, which returns `CapacityOverflow` for a layout larger than `isize::MAX`; `handle_error`,
  lines 926–931, turns it into the panic) and is modelled as `fail panic`
  (`ExtModel.growString`). A panic that depends on the capacity history (amortized doubling
  past `isize::MAX` while the length still fits) is not modelled, so `ok` from a `String`
  model means "returns, or aborts or panics for memory reasons".
* **`Str`.** The Aeneas `Str` is `Slice U8` and admits byte sequences that are not UTF-8,
  while a Rust `&str` is always UTF-8. Functions that only read the bytes (`str::len`,
  `str::as_bytes`, `str` equality, `i64::from_str`) are modelled on all of `Str`;
  `String::push_str`, which builds a `String` from the bytes, returns `fail undef` outside the
  Rust domain (a non-UTF-8 `&str` is undefined behaviour in Rust).
* **Size convention.** A `Slice` or `String` of the model may be up to `Usize.max` bytes long,
  more than any machine can hold. The models make no claim about inputs of at least `2^61`
  bytes (2 EiB): such an input cannot exist in a running process on the translated target
  `x86_64-unknown-linux-gnu`, whose virtual address space is at most `2^57` bytes (5-level
  paging), and plan Section 4 does not model memory limits. The only behaviour this convention
  hides is the SHA-256 length overflow of the HMAC functions (section HMAC).

Source paths: `/rustc/library/…` is the `rust-src` of the pinned toolchain `nightly-2026-11-25`
(unchanged by the Aeneas upgrades to `nightly-2026.12.24-e70d34e`, 2026-12-29, and to
`nightly-2026.12.08-0a8562f`, 2026-12-11, which keep that nightly; record in
`formal/trusted/evidence/README.md`; Aeneas upgrade to `nightly-2026.11.28-b434e6e`, 2026-11-29,
human decision AU2: every cited `rust-src` range was compared with `nightly-2026-09-17` and
renumbered; no change of behaviour. Textual changes: `Arc` moved from `alloc/src/sync.rs` to
`alloc/src/rcs/arc.rs`, and `From<Vec<T>> for Arc<[T]>` bounds its allocator by `AllocatorNightly`;
the loop of `from_ascii_bytes_radix_impl` for short inputs uses `wrapping_mul` and `wrapping_add` or
`wrapping_sub` instead of plain arithmetic, which cannot overflow there (`can_not_overflow`);
`SlicePartialEq::equal_same_length` is a `while` loop again; `RawVec::try_allocate_in` no longer
wraps the pointer in `Unique`; the `Pattern` impls carry the safety qualifier the trait now
requires, `Ord` and `PartialOrd` of `str` are `const impl`; `core` follows Unicode 18.0.0 with the
same `White_Space` table; allocator attributes and comments. Record:
`formal/trusted/evidence/README.md`, "Citation re-check of the Aeneas upgrade of 2026-11-29". Until
then `nightly-2026-09-17`; Aeneas upgrade, 2026-11-24: every cited `rust-src` range was compared
with `nightly-2026-06-01` and renumbered. Behaviour was unchanged except for
`core.ops.range.RangeInclusive.contains` (`RangeBounds::end_bound` of an exhausted `RangeInclusive`
is now `Excluded(start)`; changed in the Aeneas upgrade, human decision 2026-11-24; model reviewed
2026-11-24, re-signed 2026-11-24). Textual changes without a change of behaviour then:
`RawVec::finish_grow` uses `map_err` instead of a `match`, `SlicePartialEq::equal_same_length` a
`for` instead of a `while` loop, `i64::from_ascii_radix` became `from_ascii_bytes_radix_impl` (same
body, renamed panic helper), and comments); `/cargo/registry/…` is the crate at the version in the
path. `scripts/aeneas-translate.sh` pins every crate cited here (`PINNED_DEPS`): `hmac 0.13.0`,
`sha2 0.11.3`, `base64 0.23.1`, `digest 0.11.3`, `zeroize 1.9.2`, `chrono 0.4.46`,
`serde_json 1.0.157` (plan Section 4) and, since translation patch 04, `percent-encoding 2.3.2`,
`unicode-normalization 0.1.26` and `unicode-general-category 1.1.0`, since translation patch 05
`url 2.5.9`, and since translation patch 23 `http 1.6.0`, `bytes 1.12.2`, `http-body 1.1.0`,
`http-body-util 0.1.5` and `uuid 1.26.1`, and since translation patch 27 `tokio-util 0.7.20`. One
crate is cited without a pin: tokio 1.54.2, as resolved on 2026-12-14 (not pinned; cited only for a
stated exception, no model relies on it). The Rust tests that check the models are listed in
`formal/trusted/evidence/README.md`.
-/
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
open rmcp

/-! ## Model functions

Pure functions used by the definitions below. They are root-level names in the namespace
`ExtModel` (never `rmcp`, see `formal/docs/TRUSTED_BASE.md`, "Namespace rule for `trusted/`"). -/

namespace ExtModel

/-- The byte with value `n % 256`. -/
def byte (n : Nat) : Std.U8 := ⟨BitVec.ofNat _ n⟩

/-- The UTF-8 bytes of a Lean `String` (its `toByteArray`, as `U8` values; the same conversion
as the Aeneas `toStr` for literals). A Lean `String` is always valid UTF-8, as is a Rust
`String`. -/
def utf8 (s : String) : List Std.U8 := s.toByteArray.toList.map (fun x => byte x.toNat)

/-- **UTF-8 premise** (the Rust `&str` invariant as a proposition): the bytes `l` are the UTF-8
encoding of a string. Every Rust `&str` is valid UTF-8; an Aeneas `Str` need not be (the `Str`
convention above). Review rule (translation patch 05, human decisions 2026-11-25/2026-11-26: rule
(ii) 2026-11-26, nested `&str` 2026-11-26; the same statement is in `formal/docs/TRUSTED_BASE.md`
("Review rules") and `formal/trusted/evidence/README.md`). A statement may assume that a `Str` is
valid UTF-8 (the Rust `&str` invariant) (i) only as the premise `ExtModel.IsUtf8 s.val`
(`ExtModel.IsUtf8 l := ∃ t : String, l = ExtModel.utf8 t`, a definition in
`formal/trusted/Rmcp/FunsExternal.lean`; no axiom asserts it, and it holds by definition of the
`http` URI texts below), and (ii) only for (a) a `&str` argument of the function the statement is
about, or a `&str` carried by an argument (such as the domain `d` of the argument
`host : Host<&str>` of `AuthorizationManager::is_loopback_metadata_host`,
`host = url.host.Host.Domain d`), or a `String` carried by an argument (such as an element of a
`&[String]` argument; human decision TRD11 of 2026-12-10), and (b) the hosts that the opaque `url`
functions return:
`ExtModel.IsUtf8 d.val` for `ExtModel.urlHost u = some (url.host.Host.Domain d)` and
`ExtModel.IsUtf8 h.val` for `ExtModel.urlHostStr u = some h`. No premise is needed for the scheme
and host texts of the `http` URI functions: `ExtModel.uriSchemeStr` and `ExtModel.authorityHost`
return `ExtModel.SliceString` values, whose `Str` (`SliceString.toStr`) is `ExtModel.utf8` of a Lean
`String`, so `ExtModel.IsUtf8` holds of it by definition (human decision TRD8 of 2026-12-10). That a
`Str` computed from such values is UTF-8 is proved, not assumed (`isUtf8_dropTrailingDots`,
`isUtf8_map_asciiLowercase` in `Proofs.External.MetadataResolver`).
Approved exception (spec owner, 2026-11-27): G04 `decode_header_value` assumes the conditional form
`Defs.McpHeaders.sentinelInner? value.val = none → IsUtf8 value.val`, weaker than `IsUtf8 value.val`
and shown exact by
`Theorems.mcp_headers.decode_header_value_fail_undef` (both in the `Proofs` library).
Approved exception (spec owner, 2026-12-08): HS15 `into_tool_argument_error` assumes the conditional
form `error.code = rmcp.model.ErrorCode.INVALID_PARAMS → Defs.utf8Bytes "failed to deserialize
parameters:" <+: Defs.Handler.cowBytes error.message → ∀ b, error.message = .Borrowed b → IsUtf8
b.val` (UTF-8 only where the borrowed message is copied into the tool result,
`handler/server/router/tool.rs` line 152), weaker than `IsUtf8` of every borrowed message and shown
exact by `Theorems.tool.into_tool_argument_error_fail_utf8` (it and `Defs.Handler.cowBytes` in the
`Proofs` library, `Defs.utf8Bytes` in `Defs`; `rmcp.model.ErrorCode.INVALID_PARAMS` is the
translated constant of the `Rmcp` library). -/
def IsUtf8 (l : List Std.U8) : Prop := ∃ t : String, l = utf8 t

/-- The `String` whose UTF-8 encoding is `l`, or `none` if `l` is not valid UTF-8 (Lean's
`String.fromUTF8?`, which accepts exactly the encodings of lists of Unicode scalar values: no
surrogates, no overlong forms, nothing above `U+10FFFF`; the same set as Rust's
`core::str::from_utf8`, `core/src/str/validations.rs`, `run_utf8_validation`). -/
def strOfBytes? (l : List Std.U8) : Option String :=
  String.fromUTF8? ⟨(l.map (fun b => b.val.toUInt8)).toArray⟩

/-- The largest byte length of a Rust `String`: `isize::MAX` (`alloc/src/raw_vec/mod.rs`,
`layout_array` fails above it). -/
def maxStringBytes : Nat := Isize.max.toNat

/-- `ok r` if `r` fits in a Rust `String`, otherwise the "capacity overflow" panic of the
reservation that would create it. -/
def growString (r : String) : Result String :=
  if r.utf8ByteSize ≤ maxStringBytes then ok r else fail panic

/-! ### HMAC-SHA256 -/

/-- **HMAC-SHA256 reference function** (opaque): `hmacSha256 key msg` is the 32-byte
HMAC-SHA256 tag of `msg` under `key` (RFC 2104 with SHA-256, FIPS 180-4), for a key of any
length. Opaque because its value is not modelled (plan Section 4; the correctness of the
`hmac`/`sha2` crates is not established). The value given here only shows that the type is
inhabited; an `opaque` constant does not unfold to it. -/
opaque hmacSha256 : List Std.U8 → List Std.U8 → Std.Array Std.U8 32#usize :=
  fun _ _ => Std.Array.from (List.replicate 32 (byte 0)) (by simp)

/-! ### Base64url without padding -/

/-- The symbol of the URL-safe alphabet for the 6-bit value `n` (RFC 4648 Section 5, Table 2:
`A`–`Z` = 0–25, `a`–`z` = 26–51, `0`–`9` = 52–61, `-` = 62, `_` = 63; `base64-0.23.1`
`src/alphabet.rs` lines 259–262, `URL_SAFE`). Values above 63 do not occur. -/
def b64Sym (n : Nat) : Std.U8 :=
  if n < 26 then byte (65 + n)
  else if n < 52 then byte (97 + (n - 26))
  else if n < 62 then byte (48 + (n - 52))
  else if n = 62 then byte 45
  else byte 95

/-- The 6-bit value of a symbol of the URL-safe alphabet, `none` for every other byte
(including the padding byte `=` and the standard-alphabet symbols `+` and `/`). -/
def b64Val (c : Std.U8) : Option Nat :=
  if 65 ≤ c.val ∧ c.val ≤ 90 then some (c.val - 65)
  else if 97 ≤ c.val ∧ c.val ≤ 122 then some (c.val - 71)
  else if 48 ≤ c.val ∧ c.val ≤ 57 then some (c.val + 4)
  else if c.val = 45 then some 62
  else if c.val = 95 then some 63
  else none

/-- **Base64url encoding without padding** (RFC 4648 Section 5; Section 3.2 without the `=`
padding): every 3 bytes give 4 symbols, a final 1 or 2 bytes give 2 or 3 symbols whose unused
low bits are zero. This is the output of `base64-0.23.1` `URL_SAFE_NO_PAD`
(`src/engine/general_purpose/mod.rs` line 472: alphabet `URL_SAFE`, config `NO_PAD` =
`encode_padding = false`, lines 499–501), produced by `Engine::encode_string`
(`src/engine/mod.rs` lines 188–201) through `ChunkedEncoder` (`src/chunked_encoder.rs`), which
encodes 768-byte chunks (a multiple of 3, so the chunking does not change the output). -/
def b64 : List Std.U8 → List Std.U8
  | a :: b :: c :: rest =>
    b64Sym (a.val / 4) :: b64Sym (a.val % 4 * 16 + b.val / 16) ::
      b64Sym (b.val % 16 * 4 + c.val / 64) :: b64Sym (c.val % 64) :: b64 rest
  | [a, b] => [b64Sym (a.val / 4), b64Sym (a.val % 4 * 16 + b.val / 16), b64Sym (b.val % 16 * 4)]
  | [a] => [b64Sym (a.val / 4), b64Sym (a.val % 4 * 16)]
  | [] => []

/-- **Strict Base64url decoding without padding**, as `base64-0.23.1` `URL_SAFE_NO_PAD`
decodes (`Engine::decode`, `src/engine/mod.rs` lines 277–301; `decode_helper`,
`src/engine/general_purpose/decode.rs`; `decode_suffix`,
`src/engine/general_purpose/decode_suffix.rs`), with the error collapsed to `none`:

* every byte must be a symbol of the URL-safe alphabet; `=` is rejected in any position
  (config `NO_PAD` has `DecodePaddingMode::RequireNone`, `mod.rs` line 501: padding in the
  final quad is `InvalidPadding` or `InvalidByte`, in an earlier quad `InvalidByte`);
* a length `≡ 1 (mod 4)` is rejected (`InvalidLength`);
* a final group of 2 or 3 symbols must have zero unused low bits (the config default
  `decode_allow_trailing_bits = false`, `mod.rs` line 341; `InvalidLastSymbol` otherwise);
* otherwise the result is the standard decoding (4 symbols give 3 bytes, a final 2 or 3 give
  1 or 2). -/
def b64Decode : List Std.U8 → Option (List Std.U8)
  | [] => some []
  | c0 :: c1 :: c2 :: c3 :: rest => do
    let v0 ← b64Val c0
    let v1 ← b64Val c1
    let v2 ← b64Val c2
    let v3 ← b64Val c3
    let tail ← b64Decode rest
    some (byte (v0 * 4 + v1 / 16) :: byte (v1 % 16 * 16 + v2 / 4) :: byte (v2 % 4 * 64 + v3) ::
      tail)
  | [c0, c1, c2] => do
    let v0 ← b64Val c0
    let v1 ← b64Val c1
    let v2 ← b64Val c2
    if v2 % 4 = 0 then some [byte (v0 * 4 + v1 / 16), byte (v1 % 16 * 16 + v2 / 4)] else none
  | [c0, c1] => do
    let v0 ← b64Val c0
    let v1 ← b64Val c1
    if v1 % 16 = 0 then some [byte (v0 * 4 + v1 / 16)] else none
  | [_] => none

/-- Decoding never produces more bytes than it reads (so the result fits in a `Vec`). -/
theorem b64Decode_length_le :
    ∀ (s l : List Std.U8), b64Decode s = some l → l.length ≤ s.length
  | [], l, h => by simp [b64Decode] at h; simp [← h]
  | _ :: _ :: _ :: _ :: rest, l, h => by
    simp only [b64Decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, _, _, tail, ht, hl⟩ := h
    have := b64Decode_length_le rest tail ht
    simp at hl; subst hl; simp; omega
  | [_, _, _], l, h => by
    simp only [b64Decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, hl⟩ := h
    split at hl <;> simp at hl; subst hl; simp
  | [_, _], l, h => by
    simp only [b64Decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, hl⟩ := h
    split at hl <;> simp at hl; subst hl; simp
  | [_], l, h => by simp [b64Decode] at h

/-! ### Hasher and clock -/

/-- **SipHash-1-3 reference function** (opaque): `sipHash13 k0 k1 msg` is the value of
`finish` of a `SipHasher13` with keys `k0`, `k1` after writing the byte stream `msg`
(`core/src/hash/sip.rs`). Opaque because no statement depends on hash values: the
`HashMap::get` model does not hash (see `std.collections.hash.map.HashMap.get`). -/
opaque sipHash13 : Std.U64 → Std.U64 → List Std.U8 → Std.U64

/-- **Clock reading** (opaque): the value of `chrono::Utc::now().timestamp_millis()` that
`RequestStateCodec::now_ms` returns. A single constant cannot model that two readings differ,
and it makes every function that reads the clock (`now_ms`, `open`, `open_with` and, since
translation patch 03, `open_json`, `open_json_with`, `seal`, `seal_with`) pure. Review rule: no
spec statement mentions the functions `rmcp.model.request_state.RequestStateCodec.now_ms`,
`…RequestStateCodec.open`, `…RequestStateCodec.open_with`, `…RequestStateCodec.open_json`,
`…RequestStateCodec.open_json_with`, `…RequestStateCodec.seal` or
`…RequestStateCodec.seal_with` (a variable named `now_ms`, such as the time parameter of E01
`open_authenticated_body`, is not covered; `formal/docs/TRUSTED_BASE.md`, "Review rules").
Exceptions (human decisions 2026-11-24, extended 2026-11-25; `formal/docs/TRUSTED_BASE.md`, "Review
rules"): only the spec theorems of `open`, `open_with`, `open_json`, `open_json_with`, `seal` and
`seal_with`, their `Theorems.*` restatements and the corollaries `open_with_spec_of_length_le`,
`seal_with_spec_of_length_le` and `seal_spec_of_length_le` (and their restatements) may name
these functions and `nowMs`, and only with these postconditions: `open`/`open_with`,
`resultBytes result = openAt … nowMs.val`; `open_json`/`open_json_with`, the error of
`openAt … nowMs.val` unchanged, otherwise the `serdeJsonFromSlice` outcome for the opened
payload with `Err` mapped to `Deserialization`; `seal`/`seal_with`,
`sealAt … nowMs.val = some (utf8 result)`, with `sealAt` the `Defs.CodecState` model of the
private `seal_at` (human decision 2026-11-25; it replaces the earlier wording "the result of the
translated `seal_at` at `nowMs`"). Their docstrings state the one-reading caveat and the
inherited exceptions. Besides these, only the model's own spec theorem
`model.request_state.RequestStateCodec.now_ms_spec` (postcondition `result = nowMs`; human
decision 2026-11-25) names `now_ms` and `nowMs`. In addition (human decisions AND7, AND7a, AND7b
and AND7c, 2026-12-06; the governing text is `formal/docs/TRUSTED_BASE.md`, "Review rules"),
only (i) the spec theorem of AN04 `model.annotated.Annotations.with_timestamp_now` and its
restatement and (ii) the unrestated step lemma `chrono.offset.utc.Utc.now_spec` may mention
`with_timestamp_now`, `chrono.offset.utc.Utc.now`, `nowMs`, `nowSubmilliNanos` or the
`Defs` definition of the `Utc::now` model value, each only with the conclusion stated in
`TRUSTED_BASE.md`, "Review rules": AN04, that the result is `self` with `last_modified := some
(ExtModel.rfc3339 …)` of that model value at offset 0; `now_spec`, that the result is that model
value. Of these names that definition itself names only `nowMs` and `nowSubmilliNanos`; any mention
of it counts as a mention of both (AND7c). No other statement names `nowMs`; no statement has a
premise or conclusion about the values of `nowMs` or `nowSubmilliNanos`, and none relates two
clock readings or two calls of `with_timestamp_now` or `Utc::now`; the internal statements of
`seal_at` (R10a) and of its round trip with `open_at` (R10b) use explicit times. -/
opaque nowMs : Std.I64

end ExtModel

/-! ## HMAC -/

/-- [rmcp::model::request_state_wire::prim::hmac_sha256]:
    Source: 'crates/rmcp/src/model/request_state_wire.rs', lines 253:4-258:5
    Visibility: public

**Model:** `ok (hmacSha256 key msg)`. Succeeds: `Hmac::<Sha256>::new_from_slice`
returns `Ok` for every key length (`hmac-0.13.0/src/block_api.rs` lines 53–69: the key is
hashed or padded to the block size by `get_der_key`, `src/utils.rs` lines 9–32, no error path),
so the `expect` never panics; `update` and `finalize` do not fail within the size convention of
this module (module docstring).
Exception (not modelled): SHA-256 finalisation computes the length of the hashed input in bits
as a `u64` (`sha2-0.11.3/src/block_api.rs` line 66, `8 * (buffer.get_pos() as u64 + bs *
self.block_len)`), which overflows, and panics under `overflow-checks`, when the hashed input
reaches `2^61` bytes. This happens for a **message** of at least `2^61 − 64` bytes (the inner
hash covers the 64-byte key block and the message) and for a **key** of at least `2^61` bytes
(`get_der_key` hashes a key longer than the 64-byte block with `D::digest`). The model does not
represent that panic: both inputs lie outside the size convention (at least `2^61` bytes, more
than the at most `2^57`-byte address space of `x86_64`), like out of memory, which plan
Section 4 does not model. -/
def model.request_state_wire.prim.hmac_sha256 (key : Slice Std.U8) (msg : Slice Std.U8) :
    Result (Std.Array Std.U8 32#usize) :=
  ok (ExtModel.hmacSha256 key.val msg.val)

/-- [rmcp::model::request_state_wire::prim::hmac_sha256_verify]:
    Source: 'crates/rmcp/src/model/request_state_wire.rs', lines 261:4-266:5
    Visibility: public

**Model:** `ok (tag = hmacSha256 key msg)`, compared as byte lists, so a tag of any length
other than 32 is rejected. `Mac::verify_slice` (`digest-0.11.3/src/mac.rs` lines 139–146)
returns `Err` if `tag.len() != OutputSize` (32 for SHA-256) and otherwise compares the computed
tag with `tag` (constant-time `ct_eq`; timing is not modelled); `is_ok()` turns that into the
`bool`. Key setup always succeeds, as for `hmac_sha256`, with the same unmodelled
key- and message-length exception (a key of at least `2^61` bytes or a message of at least
`2^61 − 64` bytes, outside the size convention). -/
def model.request_state_wire.prim.hmac_sha256_verify (key : Slice Std.U8) (msg : Slice Std.U8)
    (tag : Slice Std.U8) : Result Bool :=
  ok (decide (tag.val = (ExtModel.hmacSha256 key.val msg.val).val))

/-! ## Base64 -/

/-- [rmcp::model::request_state_wire::prim::b64_encode_into]:
    Source: 'crates/rmcp/src/model/request_state_wire.rs', lines 269:4-271:5
    Visibility: public

**Model:** appends the symbols `b64 input` (ASCII, one `Char` per byte) to `out`.
`URL_SAFE_NO_PAD.encode_string` (`base64-0.23.1/src/engine/mod.rs` lines 188–201) pushes the
encoded chunks with `String::push_str` (`src/chunked_encoder.rs`, `StringSink`); the
`str::from_utf8(..).unwrap()` there cannot fail on ASCII. The result is subject to the
`String` length limit (`ExtModel.growString`). -/
def model.request_state_wire.prim.b64_encode_into (input : Slice Std.U8) (out : String) :
    Result String :=
  ExtModel.growString
    (out ++ String.ofList ((ExtModel.b64 input.val).map (fun b => Char.ofNat b.val)))

/-- [rmcp::model::request_state_wire::prim::b64_decode]:
    Source: 'crates/rmcp/src/model/request_state_wire.rs', lines 274:4-276:5
    Visibility: public

**Model:** `ok (b64Decode input)`, the decoded bytes as a `Vec` (`URL_SAFE_NO_PAD.decode(input)
.ok()`; `Engine::decode` allocates a buffer of the conservative estimate and never reaches its
`unreachable!`). -/
def model.request_state_wire.prim.b64_decode (input : Slice Std.U8) :
    Result (Option (alloc.vec.Vec Std.U8)) :=
  match h : ExtModel.b64Decode input.val with
  | none => ok none
  | some l => ok (some (alloc.vec.Vec.from l ((ExtModel.b64Decode_length_le _ _ h).trans input.property)))

/-! ## Standard library -/

/-- [core::option::{impl core::default::Default for core::option::Option<T>}::default]:
    Source: '/rustc/library/core/src/option.rs', lines 2314:4-2314:29
    Name pattern: [core::option::{core::default::Default<core::option::Option<@T>>}::default]
    Visibility: public

**Model:** `None` (lines 2314–2316). -/
@[rust_fun
  "core::option::{core::default::Default<core::option::Option<@T>>}::default"]
def core.option.Option.Insts.CoreDefaultDefault.default (T : Type) : Result (Option T) :=
  ok none

/-- [core::result::{core::result::Result<T, E>}::is_err]:
    Source: '/rustc/library/core/src/result.rs', lines 647:4-647:38
    Name pattern: [core::result::{core::result::Result<@T, @E>}::is_err]
    Visibility: public

**Model:** `true` exactly for `Err` (`!self.is_ok()`, lines 647–649). -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::is_err"]
def core.result.Result.is_err {T : Type} {E : Type} (self : core.result.Result T E) :
    Result Bool :=
  match self with
  | core.result.Result.Ok _ => ok false
  | core.result.Result.Err _ => ok true

/-- [core::slice::{impl core::default::Default for &'_0 [T]}::default]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 5698:4-5698:24
    Name pattern: [core::slice::{core::default::Default<&'0 [@T]>}::default]
    Visibility: public

**Model:** the empty slice (`&[]`, lines 5698–5700). -/
@[rust_fun "core::slice::{core::default::Default<&'0 [@T]>}::default"]
def Shared0Slice.Insts.CoreDefaultDefault.default (T : Type) : Result (Slice T) :=
  ok (Slice.new T)

/-- [core::str::{str}::len]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 155:4-155:36
    Name pattern: [core::str::{str}::len]
    Visibility: public

**Model:** the number of bytes (`self.as_bytes().len()`, lines 155–157), for every `Str`. -/
@[rust_fun "core::str::{str}::len"]
def core.str.Str.len (self : Str) : Result Std.Usize :=
  ok (Slice.len (self : Slice Std.U8))

/-- [core::str::{str}::as_bytes]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 515:4-515:41
    Name pattern: [core::str::{str}::as_bytes]
    Visibility: public

**Model:** the same bytes (a `transmute` of `&str` to `&[u8]`, lines 515–518), for every
`Str`. -/
@[rust_fun "core::str::{str}::as_bytes"]
def core.str.Str.as_bytes (self : Str) : Result (Slice Std.U8) :=
  ok self

/-- The value of the first entry of `entries` whose key, borrowed as `Q`, is equal to `k`
(`k == key.borrow()`, through the `Borrow` and `Eq` instances; their failures propagate). -/
def ExtModel.HashMap.find {K V Q : Type} (coreborrowBorrowInst : core.borrow.Borrow K Q)
    (corecmpEqInst : core.cmp.Eq Q) (k : Q) : List (K × V) → Result (Option V)
  | [] => ok none
  | (key, v) :: rest => do
    let kb ← coreborrowBorrowInst.borrow key
    let b ← corecmpEqInst.partialEqInst.eq k kb
    if b then ok (some v) else ExtModel.HashMap.find coreborrowBorrowInst corecmpEqInst k rest

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::get]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1034:4-1037:21
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::get]
    Visibility: public

**Model:** lookup by key equality: the value of the first entry whose key `key` satisfies
`k == key.borrow()` (`ExtModel.HashMap.find`). The Rust function is `self.base.get(k)`
(lines 1034–1040), i.e. hashbrown 0.17.1 `HashMap::get` (`src/map.rs`): `None` on an empty
table, otherwise it hashes `k` with `make_hash` and returns the entry for which
`Equivalent::equivalent` (`k == key.borrow()`) holds among the entries with a matching hash.

Why hashing is not modelled: for a `Hash`/`Eq` pair that agree (`a == b → hash a = hash b`,
required by the `HashMap` documentation, lines 37–47, and for the borrowed form `Q`, lines
1018–1020), the probe finds the entry with an equal key whatever the hash values are, and a map
has at most one such entry. The instances in the translation are `K = String` with `Q = String`
(the blanket `Borrow<T> for T`, `core.borrow.Borrow.Blanket`; six call sites) and with `Q = str`
(`Borrow<str> for String`, `alloc.string.String.Insts.CoreBorrowBorrowStr`, with
`Str.Insts.CoreHashHash` and `Str.Insts.CoreCmpEq`; `model.CompletionContext.get_argument`, F03).
In both, equality is byte equality (`String`: derived, `alloc/src/string.rs` line 354; `str`:
`self.as_bytes() == other.as_bytes()`, `core/src/str/traits.rs` lines 28–33, `Eq` line 37), `Hash
for String` is `(**self).hash(hasher)` (`alloc/src/string.rs` lines 2849–2854), i.e. `Hash for
str`, which writes the bytes (`state.write_str(self)`, `core/src/hash/mod.rs` lines 863–867), and
`Borrow<str> for String` returns the same bytes (`&self[..]`, `alloc/src/str.rs` lines 239–244;
lines in `rust-src` of `nightly-2026-11-25`), so they agree; hashing a `String` or `str` never
panics, and their equality does not fail. The model is therefore faithful for `Hash`/`Eq`
instances that agree and do not fail. One Lean-only failure: with `Q = str` the model borrows each
key it compares through the `Borrow<str>` model, which is `String.as_bytes` and is `fail
maximumSizeExceeded` for a Lean `String` of more than `Usize.max` bytes, which no Rust `String` is
(the size convention, as for M13/M14). Pairwise distinct keys are needed only to identify *which*
value is returned: `find` returns `some` exactly when an entry with an equal key exists, with or
without duplicates (see `std.collections.hash.map.HashMap`). Since translation patch 25 also
`K = Cow<'static, str>` (`ToolRouter`) with `Q = str` (`Borrow<B> for Cow`,
`alloc.borrow.Cow.Insts.CoreBorrowBorrow`): `Hash for Cow` hashes `&**self` (`alloc/src/borrow.rs`
lines 446–454) and that `Borrow` returns `&**self` (lines 186–193), so both hash the bytes of the
`str`, and `Cow`'s equality is that of the `str`s it derefs to (lines 386–395): they agree and do
not fail (the `Cow` models of the section "`ToolRouter` registration and visibility"). -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::get"]
def std.collections.hash.map.HashMap.get
    {K : Type} {V : Type} {S : Type} {A : Type} {Q : Type} {Clause2_Hasher : Type}
    (_corecmpEqInst : core.cmp.Eq K) (_corehashHashInst : core.hash.Hash K)
    (_corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher)
    (coreborrowBorrowInst : core.borrow.Borrow K Q) (_corehashHashInst1 : core.hash.Hash Q)
    (corecmpEqInst1 : core.cmp.Eq Q)
    (self : std.collections.hash.map.HashMap K V S A) (k : Q) : Result (Option V) :=
  ExtModel.HashMap.find coreborrowBorrowInst corecmpEqInst1 k self.entries

/-- [std::collections::hash::map::{impl core::clone::Clone for std::collections::hash::map::HashMap<K, V, S, A>}::clone]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1437:4-1437:27
    Name pattern: [std::collections::hash::map::{core::clone::Clone<std::collections::hash::map::HashMap<@K, @V, @S, @A>>}::clone]
    Visibility: public

**Model:** clones the hash builder, the allocator and every key and value
(`Self { base: self.base.clone() }`, lines 1437–1439; hashbrown 0.17.1 `src/map.rs`
`impl Clone for HashMap`: `hash_builder.clone()`, `table.clone()`). -/
@[rust_fun
  "std::collections::hash::map::{core::clone::Clone<std::collections::hash::map::HashMap<@K, @V, @S, @A>>}::clone"]
def std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone
    {K : Type} {V : Type} {S : Type} {A : Type} (corecloneCloneInst : core.clone.Clone K)
    (corecloneCloneInst1 : core.clone.Clone V) (corecloneCloneInst2 : core.clone.Clone S)
    (corecloneCloneInst3 : core.clone.Clone A)
    (self : std.collections.hash.map.HashMap K V S A) :
    Result (std.collections.hash.map.HashMap K V S A) := do
  let hash_builder ← corecloneCloneInst2.clone self.hash_builder
  let alloc ← corecloneCloneInst3.clone self.alloc
  let entries ← self.entries.mapM (fun (e : K × V) => do
    let k ← corecloneCloneInst.clone e.1
    let v ← corecloneCloneInst1.clone e.2
    ok (k, v))
  ok { hash_builder, alloc, entries }

/-- [std::hash::random::{impl core::clone::Clone for std::hash::random::RandomState}::clone]:
    Source: '/rustc/library/std/src/hash/random.rs', lines 34:9-34:14
    Name pattern: [std::hash::random::{core::clone::Clone<std::hash::random::RandomState>}::clone]
    Visibility: public

**Model:** the same value (derived `Clone` of two `u64` fields). -/
@[rust_fun
  "std::hash::random::{core::clone::Clone<std::hash::random::RandomState>}::clone"]
def std.hash.random.RandomState.Insts.CoreCloneClone.clone
    (self : std.hash.random.RandomState) : Result std.hash.random.RandomState :=
  ok self

/-- [std::hash::random::{impl core::hash::Hasher for std::hash::random::DefaultHasher}::finish]:
    Source: '/rustc/library/std/src/hash/random.rs', lines 140:4-140:27
    Name pattern: [std::hash::random::{core::hash::Hasher<std::hash::random::DefaultHasher>}::finish]
    Visibility: public

**Model:** `ok (sipHash13 k0 k1 written)` (`self.0.finish()`, lines 140–142; SipHash-1-3 of
the keys and the byte stream). -/
@[rust_fun
  "std::hash::random::{core::hash::Hasher<std::hash::random::DefaultHasher>}::finish"]
def std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish
    (self : std.hash.random.DefaultHasher) : Result Std.U64 :=
  ok (ExtModel.sipHash13 self.k0 self.k1 self.written)

/-- [std::hash::random::{impl core::hash::Hasher for std::hash::random::DefaultHasher}::write]:
    Source: '/rustc/library/std/src/hash/random.rs', lines 130:4-130:35
    Name pattern: [std::hash::random::{core::hash::Hasher<std::hash::random::DefaultHasher>}::write]
    Visibility: public

**Model:** appends `msg` to the byte stream (`self.0.write(msg)`, lines 130–132). -/
@[rust_fun
  "std::hash::random::{core::hash::Hasher<std::hash::random::DefaultHasher>}::write"]
def std.hash.random.DefaultHasher.Insts.CoreHashHasher.write
    (self : std.hash.random.DefaultHasher) (msg : Slice Std.U8) :
    Result std.hash.random.DefaultHasher :=
  ok { self with written := self.written ++ msg.val }

/-- [std::hash::random::{impl core::hash::BuildHasher<std::hash::random::DefaultHasher> for std::hash::random::RandomState}::build_hasher]:
    Source: '/rustc/library/std/src/hash/random.rs', lines 83:4-83:43
    Name pattern: [std::hash::random::{core::hash::BuildHasher<std::hash::random::RandomState, std::hash::random::DefaultHasher>}::build_hasher]
    Visibility: public

**Model:** a hasher with the map's keys and an empty byte stream
(`DefaultHasher(SipHasher13::new_with_keys(self.k0, self.k1))`, lines 83–85). -/
@[rust_fun
  "std::hash::random::{core::hash::BuildHasher<std::hash::random::RandomState, std::hash::random::DefaultHasher>}::build_hasher"]
def std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher
    (self : std.hash.random.RandomState) : Result std.hash.random.DefaultHasher :=
  ok { k0 := self.k0, k1 := self.k1, written := [] }

/-- [alloc::string::{impl core::cmp::PartialEq<alloc::string::String> for alloc::string::String}::eq]:
    Source: '/rustc/library/alloc/src/string.rs', lines 354:9-354:18
    Name pattern: [alloc::string::{core::cmp::PartialEq<alloc::string::String, alloc::string::String>}::eq]
    Visibility: public

**Model:** equality (derived `PartialEq` of `String { vec: Vec<u8> }`, line 354: byte
equality, which is equality of the strings). -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::string::String, alloc::string::String>}::eq"]
def alloc.string.String.Insts.CoreCmpPartialEqString.eq (self : String) (other : String) :
    Result Bool :=
  ok (decide (self = other))

/-- [alloc::string::{impl core::cmp::Eq for alloc::string::String}::assert_fields_are_eq]:
    Source: '/rustc/library/alloc/src/string.rs', lines 354:32-354:34
    Name pattern: [alloc::string::{core::cmp::Eq<alloc::string::String>}::assert_fields_are_eq]
    Visibility: public

**Model:** `ok ()` (a derived marker method with an empty body). -/
@[rust_fun
  "alloc::string::{core::cmp::Eq<alloc::string::String>}::assert_fields_are_eq"]
def alloc.string.String.Insts.CoreCmpEq.assert_fields_are_eq (_self : String) : Result Unit :=
  ok ()

/-- [alloc::string::{alloc::string::String}::with_capacity]:
    Source: '/rustc/library/alloc/src/string.rs', lines 497:4-497:51
    Name pattern: [alloc::string::{alloc::string::String}::with_capacity]
    Visibility: public

**Model:** the empty string; `fail panic` if `capacity > isize::MAX`
(`String { vec: Vec::with_capacity(capacity) }`, lines 497–499; `RawVec::try_allocate_in`
rejects the layout and `handle_error` panics with "capacity overflow"). Capacity is not part of
the value model. -/
@[rust_fun "alloc::string::{alloc::string::String}::with_capacity"]
def alloc.string.String.with_capacity (capacity : Std.Usize) : Result String :=
  if capacity.val ≤ ExtModel.maxStringBytes then ok "" else fail panic

/-- [alloc::string::{alloc::string::String}::from_utf8]:
    Source: '/rustc/library/alloc/src/string.rs', lines 573:4-573:67
    Name pattern: [alloc::string::{alloc::string::String}::from_utf8]
    Visibility: public

**Model:** `Ok s` if the bytes are the UTF-8 encoding of a string `s`, otherwise
`Err { bytes := vec }` (lines 573–578: `str::from_utf8(&vec)` decides; see
`ExtModel.strOfBytes?`). -/
@[rust_fun "alloc::string::{alloc::string::String}::from_utf8"]
def alloc.string.String.from_utf8 (vec : alloc.vec.Vec Std.U8) :
    Result (core.result.Result String alloc.string.FromUtf8Error) :=
  match ExtModel.strOfBytes? vec.val with
  | some s => ok (core.result.Result.Ok s)
  | none => ok (core.result.Result.Err { bytes := vec })

/-- [alloc::string::{alloc::string::String}::push_str]:
    Source: '/rustc/library/alloc/src/string.rs', lines 1130:4-1130:44
    Name pattern: [alloc::string::{alloc::string::String}::push_str]
    Visibility: public

**Model:** appends the string whose UTF-8 bytes are `string`
(`self.vec.extend_from_slice(string.as_bytes())`, lines 1130–1132), subject to the `String`
length limit (`ExtModel.growString`). `fail undef` if `string` is not UTF-8, which no Rust
`&str` is. -/
@[rust_fun "alloc::string::{alloc::string::String}::push_str"]
def alloc.string.String.push_str (self : String) (string : Str) : Result String :=
  match ExtModel.strOfBytes? string.val with
  | some t => ExtModel.growString (self ++ t)
  | none => fail undef

/-- [alloc::string::{alloc::string::String}::push]:
    Source: '/rustc/library/alloc/src/string.rs', lines 1460:4-1460:36
    Name pattern: [alloc::string::{alloc::string::String}::push]
    Visibility: public

**Model:** appends the character (its UTF-8 encoding, lines 1460–1470), subject to the
`String` length limit (`ExtModel.growString`). A Lean `Char` is a Unicode scalar value, as a
Rust `char` is. -/
@[rust_fun "alloc::string::{alloc::string::String}::push"]
def alloc.string.String.push (self : String) (ch : Char) : Result String :=
  ExtModel.growString (self.push ch)

/-- [alloc::string::{alloc::string::String}::as_bytes]:
    Source: '/rustc/library/alloc/src/string.rs', lines 1489:4-1489:41
    Name pattern: [alloc::string::{alloc::string::String}::as_bytes]
    Visibility: public

**Model:** the UTF-8 bytes (`self.vec.as_slice()`, lines 1489–1491). A Rust `String` has at
most `isize::MAX` bytes, so the bytes always fit in a slice; a Lean `String` longer than
`Usize.max` bytes, which no Rust `String` is, gives `fail maximumSizeExceeded`. -/
@[rust_fun "alloc::string::{alloc::string::String}::as_bytes"]
def alloc.string.String.as_bytes (self : String) : Result (Slice Std.U8) :=
  if h : (ExtModel.utf8 self).length ≤ Usize.max then ok (Std.Slice.from (ExtModel.utf8 self) h)
  else fail maximumSizeExceeded

/-- [alloc::string::{impl core::clone::Clone for alloc::string::String}::clone]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2433:4-2433:27
    Name pattern: [alloc::string::{core::clone::Clone<alloc::string::String>}::clone]
    Visibility: public

**Model:** the same string (`String { vec: self.vec.clone() }`, lines 2433–2435). -/
@[rust_fun "alloc::string::{core::clone::Clone<alloc::string::String>}::clone"]
def alloc.string.String.Insts.CoreCloneClone.clone (self : String) : Result String :=
  ok self

/-- [alloc::string::{impl core::hash::Hash for alloc::string::String}::hash]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2851:4-2851:51
    Name pattern: [alloc::string::{core::hash::Hash<alloc::string::String>}::hash]
    Visibility: public

**Model:** writes the UTF-8 bytes, then the byte `0xff`, through the hasher instance
(`(**self).hash(hasher)`, lines 2851–2853; `impl Hash for str` calls `state.write_str(self)`,
`core/src/hash/mod.rs` lines 863–867, whose default is `self.write(s.as_bytes());
self.write_u8(0xff)`, lines 550–553). For `DefaultHasher` the same bytes are written:
`DefaultHasher::write_str` forwards to `SipHasher13::write_str` (`std/src/hash/random.rs`
lines 135–137, `core/src/hash/sip.rs` lines 237–239), which reaches the override
of `Hasher<S>::write_str`, `core/src/hash/sip.rs` lines 303–308: `self.write(s.as_bytes());
self.write_u8(0xFF)`; `write_u8` is not overridden there (the note at line 248), so it is the
default `self.write(&[i])` (`core/src/hash/mod.rs` lines 362–364). The `Hasher` instance of
the Aeneas library has only `write` and `finish`, so `write_u8(0xff)` is the `write` of the
one-byte slice. -/
@[rust_fun "alloc::string::{core::hash::Hash<alloc::string::String>}::hash"]
def alloc.string.String.Insts.CoreHashHash.hash {H : Type}
    (corehashHasherInst : core.hash.Hasher H) (self : String) (state : H) : Result H := do
  let bytes ← alloc.string.String.as_bytes self
  let state ← corehashHasherInst.write state bytes
  corehashHasherInst.write state (Std.Slice.from [ExtModel.byte 255] (by scalar_tac))

set_option linter.dupNamespace false in
/-- [zeroize::{impl zeroize::Zeroize for Z}::zeroize]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/zeroize-1.9.2/src/lib.rs', lines 282:4-282:25
    Name pattern: [zeroize::{zeroize::Zeroize<@Z>}::zeroize]
    Visibility: public

**Model:** `Z::default()` (`volatile_write(self, Z::default())`, lines 282–284; the volatile
write is not modelled, only its value). -/
@[rust_fun "zeroize::{zeroize::Zeroize<@Z>}::zeroize"]
def zeroize.Zeroize.Blanket.zeroize {Z : Type}
    (DefaultIsZeroesInst : zeroize.DefaultIsZeroes Z) (_self : Z) : Result Z :=
  DefaultIsZeroesInst.coredefaultDefaultInst.default

/-- [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}::zeroize]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/zeroize-1.9.2/src/lib.rs', lines 505:4-505:25
    Name pattern: [zeroize::{zeroize::Zeroize<alloc::vec::Vec<@Z>>}::zeroize]
    Visibility: public

**Model:** zeroizes every element through the element instance (failures propagate) and then
clears the vector, so the result is empty (lines 505–516: spare capacity, which the value
model does not have, then `iter_mut().zeroize()`, then `clear()`). -/
@[rust_fun "zeroize::{zeroize::Zeroize<alloc::vec::Vec<@Z>>}::zeroize"]
def alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize {Z : Type} (ZeroizeInst : zeroize.Zeroize Z)
    (self : alloc.vec.Vec Z) : Result (alloc.vec.Vec Z) := do
  let _ ← self.val.mapM ZeroizeInst.zeroize
  ok (alloc.vec.Vec.new Z)

/-- [zeroize::{zeroize::Zeroizing<Z>}::new]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/zeroize-1.9.2/src/lib.rs', lines 599:4-599:32
    Name pattern: [zeroize::{zeroize::Zeroizing<@Z>}::new]
    Visibility: public

**Model:** wraps the value (`Self(value)`, lines 599–601). -/
@[rust_fun "zeroize::{zeroize::Zeroizing<@Z>}::new"]
def zeroize.Zeroizing.new {Z : Type} (_ZeroizeInst : zeroize.Zeroize Z) (value : Z) :
    Result (zeroize.Zeroizing Z) :=
  ok { inner := value }

/-- [zeroize::{impl core::clone::Clone for zeroize::Zeroizing<Z>}::clone]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/zeroize-1.9.2/src/lib.rs', lines 606:4-606:27
    Name pattern: [zeroize::{core::clone::Clone<zeroize::Zeroizing<@Z>>}::clone]
    Visibility: public

**Model:** wraps a clone of the value (`Self(self.0.clone())`, lines 606–608). -/
@[rust_fun "zeroize::{core::clone::Clone<zeroize::Zeroizing<@Z>>}::clone"]
def zeroize.Zeroizing.Insts.CoreCloneClone.clone {Z : Type} (_ZeroizeInst : zeroize.Zeroize Z)
    (corecloneCloneInst : core.clone.Clone Z) (self : zeroize.Zeroizing Z) :
    Result (zeroize.Zeroizing Z) := do
  let v ← corecloneCloneInst.clone self.inner
  ok { inner := v }

/-- [zeroize::{impl core::ops::deref::Deref<Z> for zeroize::Zeroizing<Z>}::deref]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/zeroize-1.9.2/src/lib.rs', lines 634:4-634:25
    Name pattern: [zeroize::{core::ops::deref::Deref<zeroize::Zeroizing<@Z>, @Z>}::deref]
    Visibility: public

**Model:** the wrapped value (`&self.0`, lines 634–636). -/
@[rust_fun
  "zeroize::{core::ops::deref::Deref<zeroize::Zeroizing<@Z>, @Z>}::deref"]
def zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref {Z : Type}
    (_ZeroizeInst : zeroize.Zeroize Z) (self : zeroize.Zeroizing Z) : Result Z :=
  ok self.inner

/-! ## Clock -/

/-- [rmcp::model::request_state::{rmcp::model::request_state::RequestStateCodec}::now_ms]:
    Source: 'crates/rmcp/src/model/request_state.rs', lines 733:4-735:5

**Model:** `ok nowMs`, an opaque value (`chrono::Utc::now().timestamp_millis()`).
Environmental assumption (stated exception, not modelled): `Utc::now` panics if the system
clock is before 1970 or outside chrono's range (`chrono-0.4.46/src/offset/utc.rs` lines 96–98:
`duration_since(UNIX_EPOCH).expect("system time before Unix epoch")` and
`DateTime::from_timestamp(..).unwrap()`); the model assumes a clock within that range. Called
by the translated wrappers `open` and `open_with` (hence, since translation patch 03,
`open_json` and `open_json_with`) and, since translation patch 03, `seal_with` (hence `seal`).
Because `nowMs` is one constant, those wrappers are pure in the model; no spec statement may
mention the functions `rmcp.model.request_state.RequestStateCodec.now_ms`,
`…RequestStateCodec.open`, `…RequestStateCodec.open_with`, `…RequestStateCodec.open_json`,
`…RequestStateCodec.open_json_with`, `…RequestStateCodec.seal` or
`…RequestStateCodec.seal_with` (a variable named `now_ms`, such as the time parameter of E01
`open_authenticated_body`, is not covered), except as stated at `ExtModel.nowMs` (the spec
theorems of `open`/`open_with`, `open_json`/`open_json_with` and `seal`/`seal_with`, their
restatements and the listed `_of_length_le` corollaries; human decisions 2026-11-24, extended
2026-11-25), and the model's own spec theorem `now_ms_spec` (`result = nowMs`; human decision
2026-11-25). The same reading feeds the model of `Utc::now` (`chrono.offset.utc.Utc.now`, human
decision AND4); in addition to the exceptions above, only the mentions listed at `ExtModel.nowMs`
under human decisions AND7, AND7a, AND7b and AND7c may name it (the spec theorem of AN04
`model.annotated.Annotations.with_timestamp_now` and its restatement and the step lemma
`chrono.offset.utc.Utc.now_spec`, each only with the conclusions stated there; the `Defs` definition
of the `Utc::now` model value names only `nowMs` and `nowSubmilliNanos` of these, and a mention of
it counts as a mention of `nowMs` and `nowSubmilliNanos`; `formal/docs/TRUSTED_BASE.md`, "Review
rules"). -/
def model.request_state.RequestStateCodec.now_ms : Result Std.I64 :=
  ok ExtModel.nowMs

/-! ## Phase 2: strings and `Arc`

Plan steps S26/S27 replaced the 26 placeholders of plan step S21 by the models of this and the
following sections (plan Section 18). -/

/-- [core::str::traits::{impl core::cmp::PartialEq<str> for str}::eq]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 30:4-30:37
    Name pattern: [core::str::traits::{core::cmp::PartialEq<str, str>}::eq]
    Visibility: public

**Model:** byte-list equality (`self.as_bytes() == other.as_bytes()`, lines 30–32; slice
equality of `u8`: equal lengths and equal bytes, `core/src/slice/cmp.rs` lines 14–29), for every
`Str`. -/
@[rust_fun "core::str::traits::{core::cmp::PartialEq<str, str>}::eq"]
def Str.Insts.CoreCmpPartialEqStr.eq (self : Str) (other : Str) : Result Bool :=
  ok (decide (self.val = other.val))

/-- [alloc::string::{impl core::ops::deref::Deref<str> for alloc::string::String}::deref]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2946:4-2946:27
    Name pattern: [alloc::string::{core::ops::deref::Deref<alloc::string::String, str>}::deref]
    Visibility: public

**Model:** the UTF-8 bytes of the string, the identity on bytes (`self.as_str()`, lines
2946–2948; `String::as_str` is `str::from_utf8_unchecked(self.vec.as_slice())`), defined as the
model of `String::as_bytes`, which returns the same bytes: `fail maximumSizeExceeded` only for a
Lean `String` longer than `Usize.max` bytes, which no Rust `String` is. -/
@[rust_fun
  "alloc::string::{core::ops::deref::Deref<alloc::string::String, str>}::deref"]
def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (self : String) : Result Str :=
  alloc.string.String.as_bytes self

/-- [alloc::rcs::arc::{impl core::ops::deref::Deref<T> for alloc::rcs::arc::Arc<T>}::deref]:
    Source: '/rustc/library/alloc/src/rcs/arc.rs', lines 2563:4-2563:25
    Name pattern: [alloc::rcs::arc::{core::ops::deref::Deref<alloc::rcs::arc::Arc<@T>, @T>}::deref]
    Visibility: public

**Model:** the shared value, a projection (`&self.inner().data`, lines 2563–2565). The
allocator parameter `A` is not used. -/
@[rust_fun
  "alloc::rcs::arc::{core::ops::deref::Deref<alloc::rcs::arc::Arc<@T>, @T>}::deref"]
def alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref {T : Type} (_A : Type)
    (self : alloc.rcs.arc.Arc T) : Result T :=
  ok self.data

/-- [alloc::rcs::arc::{impl core::cmp::PartialEq<alloc::rcs::arc::Arc<T>> for alloc::rcs::arc::Arc<T>}::eq]:
    Source: '/rustc/library/alloc/src/rcs/arc.rs', lines 3744:4-3744:43
    Name pattern: [alloc::rcs::arc::{core::cmp::PartialEq<alloc::rcs::arc::Arc<@T>, alloc::rcs::arc::Arc<@T>>}::eq]
    Visibility: public

**Model:** value equality, through the instance of `T` (its failure propagates): `**self ==
**other`, the generic `ArcEqIdent::eq` (lines 3744–3746, 3693–3697).
Stated exception: for `T: Eq` Rust specializes to `ptr::eq(self, other) || **self == **other`
(lines 3712–3716). The model has no pointers, so it always compares the values. The two agree
whenever the equality of `T` is reflexive and does not fail; `Eq` asks for reflexivity
(`core/src/cmp.rs` lines 295–304; `MarkerEq`, `alloc/src/rcs/rc.rs` lines 2784–2786), not for
the absence of failure. The only instance in the translation, `T = str`, is byte equality, which
has both. -/
@[rust_fun
  "alloc::rcs::arc::{core::cmp::PartialEq<alloc::rcs::arc::Arc<@T>, alloc::rcs::arc::Arc<@T>>}::eq"]
def alloc.rcs.arc.Arc.Insts.CoreCmpPartialEqArc.eq {T : Type} (_A : Type)
    (corecmpPartialEqInst : core.cmp.PartialEq T T) (self : alloc.rcs.arc.Arc T)
    (other : alloc.rcs.arc.Arc T) : Result Bool :=
  corecmpPartialEqInst.eq self.data other.data

/-! ## Phase 2: `Option`, `Result`, slices and ranges -/

/-- [core::option::{core::option::Option<T>}::or_else]:
    Source: '/rustc/library/core/src/option.rs', lines 1645:4-1650:28
    Name pattern: [core::option::{core::option::Option<@T>}::or_else]
    Visibility: public

**Model:** `Some x ↦ Some x`; `None ↦ f()`, calling the closure through its `FnOnce`
instance, whose failure propagates (lines 1645–1656). -/
@[rust_fun "core::option::{core::option::Option<@T>}::or_else"]
def core.option.Option.or_else {T : Type} {F : Type}
    (opsfunctionFnOnceFTupleOptionInst : core.ops.function.FnOnce F Unit (Option T))
    (self : Option T) (f : F) : Result (Option T) :=
  match self with
  | some x => ok (some x)
  | none => opsfunctionFnOnceFTupleOptionInst.call_once f ()

/-- [core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq]:
    Source: '/rustc/library/core/src/option.rs', lines 2441:4-2441:38
    Name pattern: [core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq]
    Visibility: public

**Model:** `(Some l, Some r) ↦ l == r` through the instance of `T` (its failure propagates);
`(None, None) ↦ true`; otherwise `false` (lines 2441–2450). -/
@[rust_fun
  "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq"]
def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type}
    (cmpPartialEqInst : core.cmp.PartialEq T T) (self : Option T) (other : Option T) :
    Result Bool :=
  match self, other with
  | some l, some r => cmpPartialEqInst.eq l r
  | some _, none => ok false
  | none, some _ => ok false
  | none, none => ok true

/-- [core::result::{core::result::Result<T, E>}::ok]:
    Source: '/rustc/library/core/src/result.rs', lines 709:4-712:28
    Name pattern: [core::result::{core::result::Result<@T, @E>}::ok]
    Visibility: public

**Model:** `Ok x ↦ Some x`, `Err _ ↦ None` (lines 709–718). Inside its own namespace `ok`
names this definition, hence `Aeneas.Std.Result.ok` (module docstring, ordering note). -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok {T : Type} {E : Type} (self : core.result.Result T E) :
    Result (Option T) :=
  match self with
  | core.result.Result.Ok x => Aeneas.Std.Result.ok (some x)
  | core.result.Result.Err _ => Aeneas.Std.Result.ok none

/-- [core::slice::{[T]}::first]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 157:4-157:43
    Name pattern: [core::slice::{[@T]}::first]
    Visibility: public

**Model:** the first element, `None` for the empty slice
(`if let [first, ..] = self { Some(first) } else { None }`, lines 157–159). -/
@[rust_fun "core::slice::{[@T]}::first"]
def core.slice.Slice.first {T : Type} (self : Slice T) : Result (Option T) :=
  match self.val with
  | first :: _ => ok (some first)
  | [] => ok none

/-- Slice equality for slices of equal length (`SlicePartialEq::equal_same_length`,
`core/src/slice/cmp.rs` lines 117–132): compares the elements left to right with `ne` of the
instance (`*lhs.add(idx) != *rhs.add(idx)`) and returns `false` at the first pair for which `ne`
holds, `true` at the end; a failure of `ne` propagates. Rust specializes the loop to a byte
comparison for `BytewiseEq` types (lines 138–152; such as `u8`, `u16`), whose `ne` is the
negation of byte equality and does not fail, so the result is the same. On lists of different
lengths it compares the common prefix; the callers below check the lengths first. -/
def ExtModel.sliceEqSameLength {T U : Type} (inst : core.cmp.PartialEq T U) :
    List T → List U → Result Bool
  | a :: l, b :: r => do
    let d ← inst.ne a b
    if d then ok false else ExtModel.sliceEqSameLength inst l r
  | _, _ => ok true

/-- Slice equality `[T] == [U]` (`impl PartialEq<[U]> for [T]`, `core/src/slice/cmp.rs` lines
14–29): `false` if the lengths differ, otherwise `ExtModel.sliceEqSameLength`. -/
def ExtModel.sliceEq {T U : Type} (inst : core.cmp.PartialEq T U) (l : List T) (r : List U) :
    Result Bool :=
  if l.length = r.length then ExtModel.sliceEqSameLength inst l r else ok false

/-- [core::slice::{[T]}::strip_suffix]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 2749:4-2751:21
    Name pattern: [core::slice::{[@T]}::strip_suffix]
    Visibility: public

**Model:** the Rust body transcribed (lines 2749–2763): take the suffix as a slice through the
`SlicePattern` instance; if `n = suffix.len() ≤ len = self.len()`, split `self` at `len - n`
(`core.slice.Slice.split_at` of the Aeneas library) and return `Some head` if the tail equals
the suffix (`ExtModel.sliceEq`, i.e. `tail == suffix`); otherwise `None`. Failures of
`as_slice` and of the element equality propagate; the subtraction and the split do not fail
since `n ≤ len`. -/
@[rust_fun "core::slice::{[@T]}::strip_suffix"]
def core.slice.Slice.strip_suffix {T : Type} {P : Type}
    (SlicePatternInst : core.slice.SlicePattern P T) (cmpPartialEqInst : core.cmp.PartialEq T T)
    (self : Slice T) (suffix : P) : Result (Option (Slice T)) := do
  let suffix ← SlicePatternInst.as_slice suffix
  let len := Slice.len self
  let n := Slice.len suffix
  if n ≤ len then
    let mid ← len - n
    let (head, tail) ← core.slice.Slice.split_at self mid
    let b ← ExtModel.sliceEq cmpPartialEqInst tail.val suffix.val
    if b then ok (some head) else ok none
  else ok none

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::eq]:
    Source: '/rustc/library/core/src/array/equality.rs', lines 48:4-48:40
    Name pattern: [core::array::equality::{core::cmp::PartialEq<[@T], [@U; @N]>}::eq]
    Visibility: public

**Model:** `false` unless the slice has length `N` (`self.as_array::<N>()` is `None`,
`core/src/slice/mod.rs` lines 875–885); otherwise array equality `[T; N] == [U; N]`
(lines 48–53, then lines 10–12 and `SpecArrayEq::spec_eq`, lines 143–145: `a[..] == b[..]`),
which is slice equality of two slices of length `N` (`ExtModel.sliceEqSameLength`). The
`BytewiseEq` specialization of `spec_eq` (lines 152–158) gives the same result, as for slices
(see `ExtModel.sliceEqSameLength`). -/
@[rust_fun "core::array::equality::{core::cmp::PartialEq<[@T], [@U; @N]>}::eq"]
def Slice.Insts.CoreCmpPartialEqArray.eq {T : Type} {U : Type} {N : Std.Usize}
    (cmpPartialEqInst : core.cmp.PartialEq T U) (self : Slice T) (other : Array U N) :
    Result Bool :=
  if self.val.length = N.val then ExtModel.sliceEqSameLength cmpPartialEqInst self.val other.val
  else ok false

/-- [core::slice::{impl core::slice::SlicePattern<T> for [T; N]}::as_slice]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 5739:4-5739:39
    Name pattern: [core::slice::{core::slice::SlicePattern<[@T; @N], @T>}::as_slice]
    Visibility: public

**Model:** the same elements as a slice (`self`, an unsizing coercion, lines 5739–5741;
`Array.to_slice` of the Aeneas library). -/
@[rust_fun "core::slice::{core::slice::SlicePattern<[@T; @N], @T>}::as_slice"]
def Array.Insts.CoreSliceSlicePattern.as_slice {T : Type} {N : Std.Usize} (self : Array T N) :
    Result (Slice T) :=
  ok (Aeneas.Std.Array.to_slice self)

/-- [core::ops::range::{core::ops::range::RangeInclusive<Idx>}::contains]:
    Source: '/rustc/library/core/src/ops/range.rs', lines 538:4-541:44
    Name pattern: [core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains]
    Visibility: public

**Model:** `start <= item && item <= end`, or `start <= item && item < start` when the range is
exhausted, with `&&` short-circuiting and failures of the comparisons propagating. `contains`
calls `RangeBounds::contains` (lines 538–544), which is `(match start_bound { Included(s) => s
<= item, .. }) && (match end_bound { Included(e) => item <= e, Excluded(e) => item < e, .. })`
(lines 885–899); for `RangeInclusive` the start bound is `Included(start)` and the end bound is
`Excluded(start)` if `exhausted` ("bounds which are always empty: Included(start)..Excluded(start)"),
else `Included(end)` (lines 1071–1086). `start <= item` is `le` of the instance
`Idx: PartialOrd<U>`; `item <= end` and `item < start` are `le` and `lt` of `U: PartialOrd<Idx>`;
the instance `Idx: PartialOrd<Idx>` is not called. For an exhausted range the result is `false`
whenever the two instances are consistent (`start <= item` and `item < start` cannot both hold),
but the model still calls `lt`, as Rust does, so its failure propagates. Changed in the Aeneas
upgrade (human decision 2026-11-24; model reviewed 2026-11-24, re-signed 2026-11-24): up to `nightly-2026-06-01` the end
bound of an exhausted range was `Excluded(end)`. -/
@[rust_fun
  "core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains"]
def core.ops.range.RangeInclusive.contains {Idx : Type} {U : Type}
    (_cmpPartialOrdInst : core.cmp.PartialOrd Idx Idx)
    (cmpPartialOrdInst1 : core.cmp.PartialOrd Idx U)
    (cmpPartialOrdInst2 : core.cmp.PartialOrd U Idx)
    (self : core.ops.range.RangeInclusive Idx) (item : U) : Result Bool := do
  let lower ← cmpPartialOrdInst1.le self.start item
  if lower then
    if self.exhausted then cmpPartialOrdInst2.lt item self.start
    else cmpPartialOrdInst2.le item self.«end»
  else ok false

/-! ## Phase 2: integer parsing -/

/-- The value of an ASCII decimal digit, `none` for every other byte: `(*c as char)
.to_digit(10)` (`core/src/char/methods.rs` lines 409–431, `to_digit`: `'0'`–`'9'` only for
radix 10; a byte cast to `char` is `U+0000`–`U+00FF`, so no other byte is a digit). -/
def ExtModel.decDigit? (c : Std.U8) : Option Nat :=
  if 48 ≤ c.val ∧ c.val ≤ 57 then some (c.val - 48) else none

/-- The digit loop of `i64::from_ascii_bytes_radix_impl` for radix 10 (`core/src/num/mod.rs` lines
1819–1874): from the accumulated value `acc`, read the digits left to right; a byte that is not
a digit is `InvalidDigit`; otherwise the next value is `acc * 10 + d` (positive) or
`acc * 10 - d` (negative), and a value outside `[-2^63, 2^63)` is `PosOverflow` (positive) or
`NegOverflow` (negative). This is the checked loop of the source (lines 1846–1872): at each
digit the digit is checked before the overflow of `checked_mul`, then `checked_add` or
`checked_sub` is checked, and for an accumulated value of the right sign the next value is out
of range exactly when the multiplication or the addition overflows. For at most 15 digits Rust
runs a loop without overflow checks instead (`wrapping_mul`, then `wrapping_add` or
`wrapping_sub`; lines 1819–1845; `can_not_overflow`, lines 1582–1594:
`digits.len() <= 2 * 8 - 1`), whose values lie in range, so the checks above never fire there
either. -/
def ExtModel.i64DigitLoop (positive : Bool) (acc : Int) :
    List Std.U8 → Except ExtModel.IntErrorKind Int
  | [] => .ok acc
  | c :: rest =>
    match ExtModel.decDigit? c with
    | none => .error .InvalidDigit
    | some d =>
      let next : Int := if positive then acc * 10 + d else acc * 10 - d
      if -2 ^ 63 ≤ next ∧ next < 2 ^ 63 then ExtModel.i64DigitLoop positive next rest
      else .error (if positive then .PosOverflow else .NegOverflow)

/-- `i64::from_ascii_bytes_radix_impl(src, 10)` (`core/src/num/mod.rs` lines 1784–1875), as an
integer or an error kind: empty input is `Empty`; a single `+` or `-` is `InvalidDigit`; a leading
`+` or `-` is removed and sets the sign (the type is signed); then `ExtModel.i64DigitLoop` from `0`.
-/
def ExtModel.i64FromAscii (src : List Std.U8) : Except ExtModel.IntErrorKind Int :=
  match src with
  | [] => .error .Empty
  | [c] =>
    if c.val = 43 ∨ c.val = 45 then .error .InvalidDigit
    else ExtModel.i64DigitLoop true 0 [c]
  | c :: rest =>
    if c.val = 43 then ExtModel.i64DigitLoop true 0 rest
    else if c.val = 45 then ExtModel.i64DigitLoop false 0 rest
    else ExtModel.i64DigitLoop true 0 (c :: rest)

/-- [core::num::{impl core::str::traits::FromStr<core::num::error::ParseIntError> for i64}::from_str]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 1649:12-1649:68
    Name pattern: [core::num::{core::str::traits::FromStr<i64, core::num::error::ParseIntError>}::from_str]
    Visibility: public

**Model:** `Ok v` where `ExtModel.i64FromAscii` gives the integer `v`, `Err { kind }` where it
gives the error kind. Rust: `from_str(src) = i64::from_str_radix(src, 10)` (lines 1649–1651),
which is `i64::from_ascii_bytes_radix_impl(src.as_bytes(), 10)` (lines 1700–1702); radix 10 passes
the radix check, so this never panics. Grammar: an optional single `+` or `-`, then at least one
ASCII digit and nothing else; leading zeros are allowed; whitespace, `_` and non-ASCII digits
are `InvalidDigit`; error kinds as reported by Rust (`Empty`, `InvalidDigit`, `PosOverflow`,
`NegOverflow`; the first error met from the left wins, a non-digit before an overflow at the
same position). The model reads only the bytes, as Rust does, so it is defined on every `Str`.
The integer `v` lies in `[-2^63, 2^63)` (checked by the loop), so it is the value of the
`I64` built from it. -/
@[rust_fun
  "core::num::{core::str::traits::FromStr<i64, core::num::error::ParseIntError>}::from_str"]
def I64.Insts.CoreStrTraitsFromStrParseIntError.from_str (src : Str) :
    Result (core.result.Result Std.I64 core.num.error.ParseIntError) :=
  match ExtModel.i64FromAscii src.val with
  | .ok v => ok (core.result.Result.Ok ⟨BitVec.ofInt 64 v⟩)
  | .error kind => ok (core.result.Result.Err { kind })

/-- [core::str::{str}::parse]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 2797:4-2797:56
    Name pattern: [core::str::{str}::parse]
    Visibility: public

**Model:** dispatches to the `FromStr` instance (`FromStr::from_str(self)`, lines 2797–2799);
its failure propagates. -/
@[rust_fun "core::str::{str}::parse"]
def core.str.Str.parse {F : Type} {Clause0_Err : Type}
    (traitsFromStrInst : core.str.traits.FromStr F Clause0_Err) (self : Str) :
    Result (core.result.Result F Clause0_Err) :=
  traitsFromStrInst.from_str self

/-! ## Phase 2: IP addresses

Transcribed from `library/core/src/net/ip_addr.rs` of the pinned toolchain. An `Ipv4Addr` is
its four octets and an `Ipv6Addr` its eight segments (`Rmcp.TypesExternal`); every function
below is total and never panics, like its Rust source. -/

/-- The number whose big-endian digits in base `b` are `l` (most significant first):
`u32::from_be_bytes` for four octets with `b = 256`, and `u128::from_be_bytes` of the sixteen
octets of an IPv6 address for its eight segments with `b = 65536`. -/
def ExtModel.beNat (b : Nat) (l : List Nat) : Nat :=
  l.foldl (fun acc d => acc * b + d) 0

/-- The octets of an IPv4 address as natural numbers, most significant first. -/
def ExtModel.ipv4Nats (a : core.net.ip_addr.Ipv4Addr) : List Nat :=
  a.addrOctets.val.map (fun o => o.val)

/-- The segments of an IPv6 address as natural numbers, most significant first. -/
def ExtModel.ipv6Nats (a : core.net.ip_addr.Ipv6Addr) : List Nat :=
  a.addrSegments.val.map (fun s => s.val)

/-- [core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::octets]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 698:4-698:41
    Name pattern: [core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::octets]
    Visibility: public

**Model:** the four octets (`self.octets`, lines 698–700). -/
@[rust_fun "core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::octets"]
def core.net.ip_addr.Ipv4Addr.octets (self : core.net.ip_addr.Ipv4Addr) :
    Result (Array Std.U8 4#usize) :=
  ok self.addrOctets

/-- [core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_unspecified]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 759:4-759:46
    Name pattern: [core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_unspecified]
    Visibility: public

**Model:** `u32::from_be_bytes(self.octets) == 0` (lines 759–761), i.e. `0.0.0.0`. -/
@[rust_fun
  "core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_unspecified"]
def core.net.ip_addr.Ipv4Addr.is_unspecified (self : core.net.ip_addr.Ipv4Addr) :
    Result Bool :=
  ok (decide (ExtModel.beNat 256 (ExtModel.ipv4Nats self) = 0))

/-- [core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_loopback]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 781:4-781:43
    Name pattern: [core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_loopback]
    Visibility: public

**Model:** `self.octets()[0] == 127` (lines 781–783), i.e. `127.0.0.0/8`. The index is in
bounds (four octets); the default of `getD` is never used. -/
@[rust_fun "core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_loopback"]
def core.net.ip_addr.Ipv4Addr.is_loopback (self : core.net.ip_addr.Ipv4Addr) : Result Bool :=
  ok (decide ((ExtModel.ipv4Nats self).getD 0 0 = 127))

/-- [core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_private]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 812:4-812:42
    Name pattern: [core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_private]
    Visibility: public

**Model:** the match of lines 812–819: `[10, ..]`, `[172, b, ..]` with `16 ≤ b ≤ 31`, and
`[192, 168, ..]` are private (`10.0.0.0/8`, `172.16.0.0/12`, `192.168.0.0/16`); everything else
is not. -/
@[rust_fun "core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_private"]
def core.net.ip_addr.Ipv4Addr.is_private (self : core.net.ip_addr.Ipv4Addr) : Result Bool :=
  match ExtModel.ipv4Nats self with
  | 10 :: _ => ok true
  | 172 :: b :: _ => ok (decide (b ≥ 16 ∧ b ≤ 31))
  | 192 :: 168 :: _ => ok true
  | _ => ok false

/-- [core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_link_local]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 840:4-840:45
    Name pattern: [core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_link_local]
    Visibility: public

**Model:** `matches!(self.octets(), [169, 254, ..])` (lines 840–842), i.e. `169.254.0.0/16`. -/
@[rust_fun "core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_link_local"]
def core.net.ip_addr.Ipv4Addr.is_link_local (self : core.net.ip_addr.Ipv4Addr) :
    Result Bool :=
  match ExtModel.ipv4Nats self with
  | 169 :: 254 :: _ => ok true
  | _ => ok false

/-- [core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_multicast]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 1043:4-1043:44
    Name pattern: [core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_multicast]
    Visibility: public

**Model:** `self.octets()[0] >= 224 && self.octets()[0] <= 239` (lines 1043–1045), i.e.
`224.0.0.0/4`. The default of `getD` is never used (four octets). -/
@[rust_fun "core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_multicast"]
def core.net.ip_addr.Ipv4Addr.is_multicast (self : core.net.ip_addr.Ipv4Addr) :
    Result Bool :=
  ok (decide ((ExtModel.ipv4Nats self).getD 0 0 ≥ 224 ∧
    (ExtModel.ipv4Nats self).getD 0 0 ≤ 239))

/-- [core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_broadcast]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 1065:4-1065:44
    Name pattern: [core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_broadcast]
    Visibility: public

**Model:** `u32::from_be_bytes(self.octets()) == u32::from_be_bytes(Self::BROADCAST.octets())`
(lines 1065–1067), with `BROADCAST = 255.255.255.255` (line 682). -/
@[rust_fun "core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::is_broadcast"]
def core.net.ip_addr.Ipv4Addr.is_broadcast (self : core.net.ip_addr.Ipv4Addr) :
    Result Bool :=
  ok (decide (ExtModel.beNat 256 (ExtModel.ipv4Nats self) =
    ExtModel.beNat 256 [255, 255, 255, 255]))

/-- [core::net::ip_addr::{impl core::convert::From<u32> for core::net::ip_addr::Ipv4Addr}::from]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 1322:4-1322:32
    Name pattern: [core::net::ip_addr::{core::convert::From<core::net::ip_addr::Ipv4Addr, u32>}::from]
    Visibility: public

**Model:** the big-endian bytes of `ip` as octets: `Ipv4Addr::from_bits(ip)` (lines 1322–1324),
which is `Ipv4Addr { octets: bits.to_be_bytes() }` (lines 638–640), so the first octet is
`ip / 2^24` and the last `ip mod 256` (`ExtModel.byte` takes the value modulo 256). -/
@[rust_fun
  "core::net::ip_addr::{core::convert::From<core::net::ip_addr::Ipv4Addr, u32>}::from"]
def core.net.ip_addr.Ipv4Addr.Insts.CoreConvertFromU32.from (ip : Std.U32) :
    Result core.net.ip_addr.Ipv4Addr :=
  ok { addrOctets := Std.Array.from [ExtModel.byte (ip.val / 2 ^ 24), ExtModel.byte (ip.val / 2 ^ 16),
                   ExtModel.byte (ip.val / 2 ^ 8), ExtModel.byte ip.val] (by simp) }

/-- [core::net::ip_addr::{core::net::ip_addr::Ipv6Addr}::segments]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 1529:4-1529:44
    Name pattern: [core::net::ip_addr::{core::net::ip_addr::Ipv6Addr}::segments]
    Visibility: public

**Model:** the eight segments, which the model stores (lines 1529–1544 compute them from the
sixteen octets as big-endian `u16` values; see `core.net.ip_addr.Ipv6Addr`). -/
@[rust_fun "core::net::ip_addr::{core::net::ip_addr::Ipv6Addr}::segments"]
def core.net.ip_addr.Ipv6Addr.segments (self : core.net.ip_addr.Ipv6Addr) :
    Result (Array Std.U16 8#usize) :=
  ok self.addrSegments

/-- [core::net::ip_addr::{core::net::ip_addr::Ipv6Addr}::is_unspecified]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 1592:4-1592:46
    Name pattern: [core::net::ip_addr::{core::net::ip_addr::Ipv6Addr}::is_unspecified]
    Visibility: public

**Model:** `u128::from_be_bytes(self.octets()) == u128::from_be_bytes(Ipv6Addr::UNSPECIFIED
.octets())` (lines 1592–1594), with `UNSPECIFIED = ::` (line 1513), i.e. all segments zero. The
`u128` of the octets is `ExtModel.beNat 65536` of the segments. -/
@[rust_fun
  "core::net::ip_addr::{core::net::ip_addr::Ipv6Addr}::is_unspecified"]
def core.net.ip_addr.Ipv6Addr.is_unspecified (self : core.net.ip_addr.Ipv6Addr) :
    Result Bool :=
  ok (decide (ExtModel.beNat 65536 (ExtModel.ipv6Nats self) =
    ExtModel.beNat 65536 [0, 0, 0, 0, 0, 0, 0, 0]))

/-- [core::net::ip_addr::{core::net::ip_addr::Ipv6Addr}::is_loopback]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 1616:4-1616:43
    Name pattern: [core::net::ip_addr::{core::net::ip_addr::Ipv6Addr}::is_loopback]
    Visibility: public

**Model:** `u128::from_be_bytes(self.octets()) == u128::from_be_bytes(Ipv6Addr::LOCALHOST
.octets())` (lines 1616–1618), with `LOCALHOST = ::1` (line 1496). -/
@[rust_fun "core::net::ip_addr::{core::net::ip_addr::Ipv6Addr}::is_loopback"]
def core.net.ip_addr.Ipv6Addr.is_loopback (self : core.net.ip_addr.Ipv6Addr) : Result Bool :=
  ok (decide (ExtModel.beNat 65536 (ExtModel.ipv6Nats self) =
    ExtModel.beNat 65536 [0, 0, 0, 0, 0, 0, 0, 1]))

/-- [core::net::ip_addr::{core::net::ip_addr::Ipv6Addr}::is_multicast]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 1980:4-1980:44
    Name pattern: [core::net::ip_addr::{core::net::ip_addr::Ipv6Addr}::is_multicast]
    Visibility: public

**Model:** `(self.segments()[0] & 0xff00) == 0xff00` (lines 1980–1982), i.e. `ff00::/8`. The
default of `getD` is never used (eight segments). -/
@[rust_fun "core::net::ip_addr::{core::net::ip_addr::Ipv6Addr}::is_multicast"]
def core.net.ip_addr.Ipv6Addr.is_multicast (self : core.net.ip_addr.Ipv6Addr) :
    Result Bool :=
  ok (decide ((self.addrSegments.val.getD 0 0#u16 &&& 0xff00#u16) = 0xff00#u16))

/-! ## Public `request_state.rs` API (R09–R15)

External functions reached by the public functions `seal`, `seal_with` (through the private
`seal_at`), `with_rs1_signing`, `with_rs1_fallback`, `open_json`, `open_json_with` and
`new_with_keyring` once their `exclude` entries are removed (translation patch 03). Every model
is a definition; the two values a model cannot compute are the `opaque` constants
`ExtModel.randomState` (the hash keys of a new map) and `ExtModel.serdeJsonFromSlice` (the
outcome of a user `Deserialize` impl), which add no axiom. -/

/-- [core::time::{core::time::Duration}::as_millis]:
    Source: '/rustc/library/core/src/time.rs', lines 683:4-683:41
    Name pattern: [core::time::{core::time::Duration}::as_millis]
    Visibility: public

**Model:** `secs * 1000 + nanos / 1_000_000` as a `u128` (`self.secs as u128 * MILLIS_PER_SEC
as u128 + (self.nanos.as_inner() / NANOS_PER_MILLI) as u128`, lines 683–686, with
`NANOS_PER_MILLI = 1_000_000` and `MILLIS_PER_SEC = 1_000`, lines 28 and 30). Exact: the value
is below `2^64 * 1000 + 1000 < 2^128`, so the `u128` arithmetic neither overflows nor panics and
`BitVec.ofNat 128` does not wrap. -/
@[rust_fun "core::time::{core::time::Duration}::as_millis"]
def core.time.Duration.as_millis (self : core.time.Duration) : Result Std.U128 :=
  ok ⟨BitVec.ofNat 128 (self.secs.val * 1000 + self.nanos.val / 1000000)⟩

/-- [alloc::str::{impl alloc::borrow::ToOwned<alloc::string::String> for str}::to_owned]:
    Source: '/rustc/library/alloc/src/str.rs', lines 260:4-260:32
    Name pattern: [alloc::str::{alloc::borrow::ToOwned<str, alloc::string::String>}::to_owned]
    Visibility: public

**Model:** the `String` with the same UTF-8 bytes
(`String::from_utf8_unchecked(self.as_bytes().to_owned())`, lines 260–263). `fail undef` if
the bytes are not UTF-8, which no Rust `&str` is (the `Str` convention above, as for
`String::push_str`). A Rust `&str` has at most `isize::MAX` bytes, so the copy never hits the
capacity-overflow panic (memory convention above). -/
@[rust_fun "alloc::str::{alloc::borrow::ToOwned<str, alloc::string::String>}::to_owned"]
def Str.Insts.AllocBorrowToOwnedString.to_owned (self : Str) : Result String :=
  match ExtModel.strOfBytes? self.val with
  | some s => ok s
  | none => fail undef

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::contains_key]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1268:4-1271:21
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::contains_key]
    Visibility: public

**Model:** `true` exactly when some entry's key `key` satisfies `k == key.borrow()`, i.e. when
`ExtModel.HashMap.find` (the lookup of the `get` model) returns `some`. The Rust function is
`self.base.contains_key(k)` (lines 1268–1274), i.e. hashbrown 0.17.1 `HashMap::contains_key`
(`src/map.rs` lines 1382–1392): `false` on an empty table, otherwise
`self.table.get(hash, equivalent_key(k)).is_some()`, the same hash and `Equivalent` probe as
`get`. Hashing is not modelled, for the reason given at `std.collections.hash.map.HashMap.get`:
faithful for `Hash`/`Eq` instances that agree and do not fail. The instances in the translation
are `K = String` with `Q = str` (`with_rs1_signing`, `with_rs1_fallback`) and with `Q = String`
(`new_with_keyring`); `String` and `str` equality are byte equality, `Hash for String` hashes the
bytes as `Hash for str` does (`(**self).hash(hasher)`), and `Borrow<str> for String` returns the
same bytes, so they agree, and none fails. Unlike `get`, the result does not depend on which of
several equal keys is found, so it is exact also for a map with duplicate keys. Since translation
patch 25 also `K = Cow<'static, str>` (`ToolRouter`; `has_route`, `is_disabled`, `disable_route`,
`notify_if_visible`) with `Q = str` (`Borrow<B> for Cow`, `alloc.borrow.Cow.Insts.CoreBorrowBorrow`)
and with `Q = Cow<'static, str>` (the blanket `Borrow`): `Hash for Cow` hashes `&**self`
(`alloc/src/borrow.rs` lines 446–454) and that `Borrow` returns `&**self` (lines 186–193), so both
hash the bytes of the `str`, and `Cow`'s equality is that of the `str`s it derefs to (lines
386–395): they agree and do not fail (the `Cow` models of the section "`ToolRouter` registration and
visibility"). Since translation patch 26 also `PromptRouter::has_route` (PRR06; `K = Cow<'static,
str>` with `Q = str`, the same instances). -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::contains_key"]
def std.collections.hash.map.HashMap.contains_key
    {K : Type} {V : Type} {S : Type} {A : Type} {Q : Type} {Clause2_Hasher : Type}
    (_corecmpEqInst : core.cmp.Eq K) (_corehashHashInst : core.hash.Hash K)
    (_corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher)
    (coreborrowBorrowInst : core.borrow.Borrow K Q) (_corehashHashInst1 : core.hash.Hash Q)
    (corecmpEqInst1 : core.cmp.Eq Q)
    (self : std.collections.hash.map.HashMap K V S A) (k : Q) : Result Bool := do
  let r ← ExtModel.HashMap.find coreborrowBorrowInst corecmpEqInst1 k self.entries
  ok r.isSome

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::is_empty]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 745:4-745:34
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::is_empty]
    Visibility: public

**Model:** `true` exactly when the map has no entry (`self.base.is_empty()`, lines 745–747;
hashbrown 0.17.1 `self.len() == 0`, `src/map.rs` lines 824–826). Exact also for an entry list
with duplicate keys (emptiness does not depend on duplicates). -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::is_empty"]
def std.collections.hash.map.HashMap.is_empty {K : Type} {V : Type} {S : Type} {A : Type}
    (self : std.collections.hash.map.HashMap K V S A) : Result Bool :=
  ok self.entries.isEmpty

/-- **Hash keys of a new map** (opaque): the `RandomState` that `HashMap::new` stores. Rust
takes it from a per-thread pair of random keys, read once from the operating system, whose
first key is incremented on every `RandomState::new` (`std/src/hash/random.rs` lines 55–76), so
two maps built on the same thread get different keys (maps on different threads get independent
random keys). One constant cannot model that, and nothing in the value model
depends on the keys (no model hashes for a lookup; `std.collections.hash.map.HashMap.get`).
Review rule: no statement has a premise or conclusion about the value of `randomState` or about
the `hash_builder` of a map built by `HashMap::new`; and no statement states or relies on the
equality (or inequality) of two maps, or of two codecs containing them, built by distinct
`HashMap::new` calls (for example two results of `new_with_keyring`): in the model they share
`randomState`, in Rust their `RandomState` keys differ on the same thread and are independent random keys
otherwise (`std/src/hash/random.rs` lines 71–75).
The `hash_builder` is unobservable through the modelled API. A conclusion that a result's
`hash_builder` equals that of an argument map (the same map, changed in place or moved through)
names no value and is allowed (TRD13; `docs/TRUSTED_BASE.md`, "Review rules"). -/
opaque ExtModel.randomState : std.hash.random.RandomState :=
  { k0 := 0#u64, k1 := 0#u64 }

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, std::hash::random::RandomState, alloc::alloc::Global>}::new]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 269:4-269:46
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, std::hash::random::RandomState, alloc::alloc::Global>}::new]
    Visibility: public

**Model:** the empty map with hash builder `ExtModel.randomState` and the `Global` allocator
(`Default::default()`, lines 269–271, i.e. `HashMap::with_hasher(RandomState::new())`, lines
1488–1497; `RandomState::new`, `std/src/hash/random.rs` lines 55–76). Stated exception: the
keys of the `RandomState` are random in Rust and an unknown constant here (see
`ExtModel.randomState`). Not modelled: `hashmap_random_keys` panics if the operating system's
random source fails (`std/src/sys/random/linux.rs` lines 166–172, `getrandom`), an
environmental assumption like the clock's. -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, std::hash::random::RandomState, alloc::alloc::Global>}::new"]
def std.collections.hash.map.HashMapKVRandomStateGlobal.new (K : Type) (V : Type) :
    Result (std.collections.hash.map.HashMap K V std.hash.random.RandomState
      alloc.alloc.Global) :=
  ok { hash_builder := ExtModel.randomState, alloc := alloc.alloc.Global.mk, entries := [] }

/-- The first entry of `entries` whose key is equal to `key` as `rustc_entry` compares
(`stored.eq(&key)` through the `Eq` instance of `K`; its failures propagate). -/
def ExtModel.HashMap.lookupEntry {K V : Type} (corecmpEqInst : core.cmp.Eq K) (key : K) :
    List (K × V) → Result (Option (K × V))
  | [] => ok none
  | (k, v) :: rest => do
    let b ← corecmpEqInst.partialEqInst.eq k key
    if b then ok (some (k, v)) else ExtModel.HashMap.lookupEntry corecmpEqInst key rest

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::entry]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1012:4-1012:57
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::entry]
    Visibility: public

**Model:** if an entry with a key equal to `key` exists (`ExtModel.HashMap.lookupEntry`), an
`Occupied` entry with that slot's key and value, and a backward function that returns the map
unchanged; otherwise a `Vacant` entry for `key` with nothing inserted, and a backward function
that adds `(key, v)` to the map if the final entry holds an inserted value `v`, and otherwise
returns the map unchanged. The Rust function is `map_entry(self.base.rustc_entry(key))` (lines
1012–1014), i.e. hashbrown 0.17.1 `rustc_entry` (`src/rustc_entry.rs` lines 35–54): it hashes
`key`, probes for a slot whose key satisfies `q.0.eq(&key)`, and returns `Occupied` (the passed
`key` is dropped) or, after `self.reserve(1)`, `Vacant` with the hash and the key. Hashing is
not modelled, for the reason given at `std.collections.hash.map.HashMap.get` (faithful for
`Hash`/`Eq` instances that agree and do not fail; the only instance is `K = String`). The
backward function of an `Occupied` entry ignores the final entry: no translated function and no
model changes an occupied entry. Not modelled: the allocation of `reserve(1)` (memory
convention above; its capacity-overflow panic needs more than `isize::MAX` bytes of
entries). -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::entry"]
def std.collections.hash.map.HashMap.entry
    {K : Type} {V : Type} {S : Type} {A : Type} {Clause2_Hasher : Type}
    (corecmpEqInst : core.cmp.Eq K) (_corehashHashInst : core.hash.Hash K)
    (_corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher)
    (self : std.collections.hash.map.HashMap K V S A) (key : K) :
    Result ((std.collections.hash.map.Entry K V A) ×
      (std.collections.hash.map.Entry K V A → std.collections.hash.map.HashMap K V S A)) := do
  let found ← ExtModel.HashMap.lookupEntry corecmpEqInst key self.entries
  match found with
  | some (k, v) =>
    ok (std.collections.hash.map.Entry.Occupied { key := k, value := v }, fun _ => self)
  | none =>
    ok (std.collections.hash.map.Entry.Vacant { key := key, inserted := none },
      fun e => match e with
        | std.collections.hash.map.Entry.Vacant { key := k, inserted := some v } =>
          { self with entries := self.entries ++ [(k, v)] }
        | _ => self)

/-- [std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, K, V, A>}::insert]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2976:4-2976:46
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, @K, @V, @A>}::insert]
    Visibility: public

**Model:** returns `value` (the new slot, as the `&'a mut V` that Rust returns), with a
backward function that records the final value `v` of that reference as the entry's inserted
value. The Rust function is `self.base.insert(value)` (lines 2976–2978), i.e. hashbrown 0.17.1
`RustcVacantEntry::insert` (`src/rustc_entry.rs` lines 574–579): `insert_no_grow` of
`(self.key, value)` at the hash, into capacity that `rustc_entry` reserved, then a reference to
the value; it does not fail. The map is updated by the backward function of
`std.collections.hash.map.HashMap.entry`. -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::VacantEntry<'a, @K, @V, @A>}::insert"]
def std.collections.hash.map.VacantEntry.insert {K : Type} {V : Type} {A : Type}
    (self : std.collections.hash.map.VacantEntry K V A) (value : V) :
    Result (V × (V → std.collections.hash.map.VacantEntry K V A)) :=
  ok (value, fun v => { self with inserted := some v })

/-- **Outcome of `serde_json::from_slice`** (opaque): `serdeJsonFromSlice inst v` is what
`serde_json::from_slice::<T>(v)` returns for the `Deserialize` instance `inst` of `T`: `Ok` of
the value it builds or `Err` of a `serde_json` error. Opaque because it depends on the
`Deserialize` impl of the caller's type `T` (arbitrary code, derived or hand-written) and on the
whole `serde_json` parser, neither of which is translated (plan Section 4: the crate's
correctness is out of scope). A statement can only say that the result of `open_json_with` is
this outcome, for the opened payload, mapped as the Rust code maps it. The model is a function
of `inst` and the bytes, so it assumes a deterministic `Deserialize` impl without side effects;
stated exception: an impl that is non-deterministic or has side effects (global or thread-local
state, a random number generator). Review rule (as for two clock readings): no statement relates
two calls of `open_json`/`open_json_with` (or of `serde_json::from_slice`), for example by
equating their results. -/
noncomputable opaque ExtModel.serdeJsonFromSlice {T : Type} (inst : serde_core.de.Deserialize T)
    (v : List Std.U8) : core.result.Result T serde_json.error.Error :=
  core.result.Result.Err (Classical.choice inferInstance)

/-- [serde_json::de::from_slice]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/de.rs', lines 2787:0-2789:27
    Name pattern: [serde_json::de::from_slice]
    Visibility: public

**Model:** `ok (serdeJsonFromSlice inst v)`, an opaque outcome (`from_trait(read::SliceRead::new
(v))`, lines 2787–2792: `T::deserialize` on a slice deserializer, then `Deserializer::end`,
which rejects trailing non-whitespace). Stated exceptions: the model claims that the call
returns; a `Deserialize` impl of the caller's type that panics, aborts or does not terminate is
not modelled (derived impls and `serde_json`'s own code return an `Err` instead of panicking;
its recursion limit of 128 nested levels turns deep input into `Err`, `de.rs`
`check_recursion!`); nor is one that is non-deterministic or has side effects (global or
thread-local state, a random number generator), since the model returns the same outcome for
the same instance and bytes. Review rule (as for two clock readings): no statement relates two
calls of `from_slice` (or of `open_json`/`open_json_with`). -/
@[rust_fun "serde_json::de::from_slice"]
noncomputable def serde_json.de.from_slice {T : Type} (serde_coredeDeserializeInst : serde_core.de.Deserialize T)
    (v : Slice Std.U8) : Result (core.result.Result T serde_json.error.Error) :=
  ok (ExtModel.serdeJsonFromSlice serde_coredeDeserializeInst v.val)

/-- [core::hash::impls::{impl core::hash::Hash for str}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 865:8-865:48
    Name pattern: [core::hash::impls::{core::hash::Hash<str>}::hash]
    Visibility: public

**Model:** writes the bytes, then the byte `0xff`, through the hasher instance
(`state.write_str(self)`, lines 865–867; the default `Hasher::write_str` is `self.write(s.as_bytes());
self.write_u8(0xff)`, and `DefaultHasher` writes the same bytes, as stated at
`alloc.string.String.Insts.CoreHashHash.hash`, which is the same function on the `String`'s
bytes). Defined for every `Str`. No model hashes for a lookup; the instance is required by the
signatures of `HashMap::contains_key` with `Q = str`. -/
@[rust_fun "core::hash::impls::{core::hash::Hash<str>}::hash"]
def Str.Insts.CoreHashHash.hash {H : Type} (HasherInst : core.hash.Hasher H) (self : Str)
    (state : H) : Result H := do
  let state ← HasherInst.write state self
  HasherInst.write state (Std.Slice.from [ExtModel.byte 255] (by scalar_tac))

/-- [alloc::str::{impl core::borrow::Borrow<str> for alloc::string::String}::borrow]:
    Source: '/rustc/library/alloc/src/str.rs', lines 241:4-241:28
    Name pattern: [alloc::str::{core::borrow::Borrow<alloc::string::String, str>}::borrow]
    Visibility: public

**Model:** the UTF-8 bytes of the string (`&self[..]`, lines 241–243: the full-range index of
`String`, which is `self.as_str()`), defined as the model of `String`'s `Deref<str>`, which
returns the same bytes: `fail maximumSizeExceeded` only for a Lean `String` longer than
`Usize.max` bytes, which no Rust `String` is. -/
@[rust_fun "alloc::str::{core::borrow::Borrow<alloc::string::String, str>}::borrow"]
def alloc.string.String.Insts.CoreBorrowBorrowStr.borrow (self : String) : Result Str :=
  alloc.string.String.Insts.CoreOpsDerefDerefStr.deref self

/-- [alloc::string::{impl core::cmp::PartialEq<str> for alloc::string::String}::eq]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2790:12-2790:46
    Name pattern: [alloc::string::{core::cmp::PartialEq<alloc::string::String, str>}::eq]
    Visibility: public

**Model:** byte equality of the string's UTF-8 bytes and `other`
(`PartialEq::eq(&self[..], &other[..])`, lines 2790–2792, generated by `impl_eq! { String,
str }`, line 2813: `str` equality of the two byte sequences), for every `Str`. -/
@[rust_fun "alloc::string::{core::cmp::PartialEq<alloc::string::String, str>}::eq"]
def alloc.string.String.Insts.CoreCmpPartialEqStr.eq (self : String) (other : Str) :
    Result Bool :=
  ok (decide (ExtModel.utf8 self = other.val))

/-- The model of `slice::Iter::any`: given the list of remaining elements, call the closure on each in
order and stop at the first `true`. Returns the result and the number of elements consumed. -/
def ExtModel.sliceIterAny {T F : Type} (inst : core.ops.function.FnMut F T Bool) :
    List T → F → Result (Bool × Nat)
  | [], _ => ok (false, 0)
  | x :: rest, f => do
    let (b, f) ← inst.call_mut f x
    if b then ok (true, 1)
    else do
      let (r, n) ← ExtModel.sliceIterAny inst rest f
      ok (r, n + 1)

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any]:
    Source: '/rustc/library/core/src/slice/iter/macros.rs', lines 321:12-324:45
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::any]
    Visibility: public

**Model:** calls the closure (through its `FnMut` instance, whose failures propagate) on the
remaining elements in order, stops at the first `true`, and returns whether one was found and
the iterator advanced past every element it consumed. The Rust function is the slice override
of `Iterator::any` (lines 321–332, instantiated for `Iter` by `iterator!`,
`core/src/slice/iter.rs` lines 140–148): `while let Some(x) = self.next() { if f(x) { return
true; } } false`. The remaining elements of the Aeneas `Iter` are `slice[i..]`
(`Aeneas.Std.core.slice.iter.IteratorSliceIter.next`). -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::any"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any {T : Type} {F : Type}
    (opsfunctionFnMutFTupleSharedATBoolInst : core.ops.function.FnMut F T Bool)
    (self : core.slice.iter.Iter T) (f : F) : Result (Bool × (core.slice.iter.Iter T)) := do
  let (b, n) ← ExtModel.sliceIterAny opsfunctionFnMutFTupleSharedATBoolInst
    (self.slice.val.drop self.i) f
  ok (b, { self with i := self.i + n })

/-- [core::iter::traits::iterator::Iterator::any]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 2906:4-2909:37
    Name pattern: [core::iter::traits::iterator::Iterator::any]
    Visibility: public

**Model:** calls `next` and the closure alternately until the closure returns `true` (result
`true`) or `next` returns `None` (result `false`), through the `loop` combinator of the Aeneas
library, which is `div` if this never happens. The Rust default method is
`self.try_fold((), check(f)) == ControlFlow::Break(())` (lines 2906–2919), and the default
`try_fold` is that `next` loop. Stated exception: an iterator that overrides `try_fold` is
modelled by the loop. Declared by the Aeneas template. Since translation patch 18 (hunk V1, human decision OD1)
the private `CreateMessageRequestParams::validate_message` (reached by O34) calls it on
`vec::IntoIter<&SamplingMessageContentBlock>`, whose `try_fold` override
(`alloc/src/vec/into_iter.rs` lines 401–425) reads the elements in order, advancing past each
before calling the closure, as the `next` loop does (`next`, lines 269–289): exact there. -/
@[rust_fun "core::iter::traits::iterator::Iterator::any"]
def core.iter.traits.iterator.Iterator.any.default {Self : Type} {F : Type} {Clause0_Item : Type}
    (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
    (opsfunctionFnMutFTupleClause0_ItemBoolInst :
      core.ops.function.FnMut F Clause0_Item Bool)
    (self : Self) (f : F) : Result (Bool × Self) :=
  loop (fun (st : Self × F) => do
      let (o, it) ← IteratorInst.next st.1
      match o with
      | none => ok (ControlFlow.done (false, it))
      | some x => do
        let (b, f) ← opsfunctionFnMutFTupleClause0_ItemBoolInst.call_mut st.2 x
        if b then ok (ControlFlow.done (true, it)) else ok (ControlFlow.cont (it, f)))
    (self, f)

/-! ## Public `skill.rs` API (K01–K20, translation patch 04)

External functions reached by the twenty public functions of `crates/rmcp/src/model/skill.rs`
(human decisions 2026-11-25). Translation patch 04 adds the private module `skill::prim`, whose
twelve one-line wrappers (`Source:` lines refer to the patched copy, patch 04 on top of patches
01–03) are opaque in the translation and modelled here, and makes the remaining code use only
standard-library functions whose models follow. Every model is a definition; the three values a
model cannot compute are the `opaque` constants `ExtModel.sha256` (SHA-256, FIPS 180-4),
`ExtModel.nfkc` (Unicode normalization form NFKC) and `ExtModel.generalCategory` (the Unicode
General_Category property), which add no axiom. Their laws are not stated here: a statement that
needs one takes it as a hypothesis (human decision 2026-11-25). Every other model is exact and
computable by structural recursion, so it can be evaluated on small inputs (examples in
`Proofs.External.Skill`).

Crates cited (pinned in `scripts/aeneas-translate.sh`, `PINNED_DEPS`): `sha2 0.11.3`,
`percent-encoding 2.3.2`, `unicode-normalization 0.1.26`, `unicode-general-category 1.1.0`,
`serde_json 1.0.157`; std's `hashbrown 0.17.1` as for `HashMap`. -/

namespace ExtModel

/-- **SHA-256 reference function** (opaque): `sha256 msg` is the 32-byte SHA-256 digest of
`msg` (FIPS 180-4). Opaque because its value is not modelled (plan Section 4; the correctness of
the `sha2` crate is not established), as for `ExtModel.hmacSha256`. The value given here only
shows that the type is inhabited; an `opaque` constant does not unfold to it. Compiled
evaluation (the compiled code of any definition that reaches it, run by Lean's evaluation
command or an executable) returns this placeholder, 32 zero bytes, not the SHA-256 digest, so
evaluating anything that reaches `sha256`, or comparing it differentially with Rust, is
meaningless (lead decision 2026-11-25: no compiled replacement is attached). -/
opaque sha256 : List Std.U8 → Std.Array Std.U8 32#usize :=
  fun _ => Std.Array.from (List.replicate 32 (byte 0)) (by simp)

/-- **NFKC normalization** (opaque): `nfkc cs` is the Unicode Normalization Form KC (UAX #15:
compatibility decomposition, canonical ordering, canonical composition) of the character
sequence `cs`, as `unicode-normalization 0.1.26` computes it with its Unicode tables
(`src/lib.rs`, `UnicodeNormalization::nfkc`; `src/recompose.rs`, `src/decompose.rs`). Opaque
because the normalization tables are not modelled. The value given here only shows that the
type is inhabited; an `opaque` constant does not unfold to it. Compiled evaluation (the compiled
code of any definition that reaches it, run by Lean's evaluation command or an executable)
returns this placeholder, the identity, not the NFKC form, so evaluating anything that reaches
`nfkc`, or comparing it differentially with Rust, is meaningless (lead decision 2026-11-25: no
compiled replacement is attached). -/
opaque nfkc : List Char → List Char :=
  fun cs => cs

/-- **General category** (opaque): `generalCategory c` is the Unicode General_Category of `c`
as the tables of `unicode-general-category 1.1.0` give it (`src/category.rs` lines 15–23:
`PrivateUse` above `LAST_CODEPOINT`, otherwise a two-level table lookup generated by the crate's
build script). Opaque because the tables are not modelled. The value given here only shows that
the type is inhabited; an `opaque` constant does not unfold to it. Compiled evaluation (the
compiled code of any definition that reaches it, run by Lean's evaluation command or an
executable) returns this placeholder, `Unassigned` for every character, not the Unicode
category, so evaluating anything that reaches `generalCategory`, or comparing it
differentially with Rust, is meaningless (lead decision 2026-11-25: no compiled replacement is
attached). -/
opaque generalCategory : Char → unicode_general_category.tables.GeneralCategory :=
  fun _ => unicode_general_category.tables.GeneralCategory.Unassigned

/-- A prefix of a slice's elements fits in a slice. -/
theorem length_take_le_max {α : Type} (s : Slice α) (n : Nat) :
    (s.val.take n).length ≤ Usize.max := by
  have := s.property
  rw [List.length_take]
  omega

/-- A suffix of a slice's elements fits in a slice. -/
theorem length_drop_le_max {α : Type} (s : Slice α) (n : Nat) :
    (s.val.drop n).length ≤ Usize.max := by
  have := s.property
  rw [List.length_drop]
  omega

/-- The `usize` with value `n % 2^64` (on the 64-bit target; exact for `n ≤ Usize.max`). -/
def usize (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩

/-- A `Vec` of the elements `l`, or the "capacity overflow" panic when `l.length` elements of
`elemSize` bytes exceed `isize::MAX` bytes (`alloc/src/raw_vec/mod.rs` lines 935–941,
`layout_array`, through `handle_error`, lines 926–931). Collecting into a `Vec` grows its
buffer, so this is the deterministic panic of the final size; a panic caused by the capacity
history is not modelled (memory convention, module docstring). The condition `l.length ≤
Usize.max` follows from the first one for `elemSize ≥ 1` and is stated for the `Vec`
constructor. -/
def collectVec {α : Type} (elemSize : Nat) (l : List α) : Result (alloc.vec.Vec α) :=
  if h : elemSize * l.length ≤ maxStringBytes ∧ l.length ≤ Usize.max then
    ok (alloc.vec.Vec.from l h.2)
  else fail panic

/-- The `String`s with the UTF-8 encodings `parts`, in order; `fail undef` if one of them is
not UTF-8 (the `str::to_owned` model, `Str.Insts.AllocBorrowToOwnedString.to_owned`). -/
def stringsOfBytes : List (List Std.U8) → Result (List String)
  | [] => ok []
  | p :: ps =>
    match strOfBytes? p with
    | some s => do
      let rest ← stringsOfBytes ps
      ok (s :: rest)
    | none => fail undef

/-- The parts of `l` between the occurrences of the byte `sep`, in order: `str::split` with a
one-byte ASCII pattern (`core/src/str/iter.rs`, `Split`; `CharSearcher` matches the UTF-8
encoding of the char, which for an ASCII char is the byte). Always at least one part; `k`
occurrences give `k + 1` parts, empty parts included. -/
def splitBytes (sep : Std.U8) : List Std.U8 → List (List Std.U8)
  | [] => [[]]
  | b :: rest =>
    if b = sep then [] :: splitBytes sep rest
    else
      match splitBytes sep rest with
      | p :: ps => (b :: p) :: ps
      | [] => [[b]]

/-- The index just after the last occurrence of the byte `sep` in `l`, `0` if there is none:
the start of the part that `str::rsplit(sep).next()` yields. -/
def lastSegmentStart (sep : Std.U8) (l : List Std.U8) : Nat :=
  match l.reverse.findIdx? (fun b => decide (b = sep)) with
  | none => 0
  | some j => l.length - j

/-- The value of a byte as a digit in base `radix` (`2 ≤ radix ≤ 36`), `none` if it is not one:
`(c as char).to_digit(radix)` (`core/src/char/methods.rs` lines 409–431) for a byte `c`. The
decimal digits `'0'`–`'9'` have their value; for `radix > 10` the ASCII letters of either case
have the values 10–35 (`'A'`/`'a'` = 10); a value at or above `radix` is `none`, and so is
every other byte. (Rust computes the letter value with a wrapping subtraction and the mask
`!0x20`; the result is below 36 exactly for the ASCII letters.) -/
def digitValue? (radix : Nat) (c : Std.U8) : Option Nat :=
  if 48 ≤ c.val ∧ c.val ≤ 57 then
    if c.val - 48 < radix then some (c.val - 48) else none
  else if 10 < radix ∧ 65 ≤ c.val ∧ c.val ≤ 90 then
    if c.val - 55 < radix then some (c.val - 55) else none
  else if 10 < radix ∧ 97 ≤ c.val ∧ c.val ≤ 122 then
    if c.val - 87 < radix then some (c.val - 87) else none
  else none

/-- The digit loop of `u8::from_ascii_bytes_radix_impl` (`core/src/num/mod.rs` lines
1819–1869): from the accumulated value `acc`, read the digits left to right; a byte that is not
a digit is `InvalidDigit`; otherwise the next value is `acc * radix + d`, and a value above 255
is `PosOverflow`. This is the checked loop (lines 1846–1865): `checked_mul` is computed, then the
digit is checked, then the overflow of the multiplication and of `checked_add` is reported, both
as `PosOverflow` (for `acc ≤ 255` one of them overflows exactly when `acc * radix + d > 255`).
For `radix ≤ 16` and at most two digits Rust runs a loop without overflow checks instead
(`wrapping_mul` and `wrapping_add`; lines 1819–1837; `can_not_overflow`, lines 1582–1594), whose
values stay below `radix^2 ≤ 256`, so the overflow check never fires there. -/
def u8DigitLoop (radix : Nat) (acc : Nat) : List Std.U8 → Except ExtModel.IntErrorKind Nat
  | [] => .ok acc
  | c :: rest =>
    match digitValue? radix c with
    | none => .error .InvalidDigit
    | some d =>
      if acc * radix + d ≤ 255 then u8DigitLoop radix (acc * radix + d) rest
      else .error .PosOverflow

/-- `u8::from_ascii_bytes_radix_impl(src, radix)` for `2 ≤ radix ≤ 36` (`core/src/num/mod.rs`
lines 1784–1875), as a number or an error kind: empty input is `Empty`; a single `+` or `-` is
`InvalidDigit`; a leading `+` is removed (`u8` is unsigned, so a leading `-` stays and is an
`InvalidDigit` of the loop); then `ExtModel.u8DigitLoop` from `0`. -/
def u8FromAscii (radix : Nat) (src : List Std.U8) : Except ExtModel.IntErrorKind Nat :=
  match src with
  | [] => .error .Empty
  | [c] =>
    if c.val = 43 ∨ c.val = 45 then .error .InvalidDigit
    else u8DigitLoop radix 0 [c]
  | c :: rest =>
    if c.val = 43 then u8DigitLoop radix 0 rest
    else u8DigitLoop radix 0 (c :: rest)

/-- `true` for the bytes that `percent_encoding::CONTROLS` percent-encodes in
`utf8_percent_encode`: every non-ASCII byte and the controls `0x00`–`0x1F` and `0x7F`
(`should_percent_encode`, `percent-encoding-2.3.2/src/ascii_set.rs` lines 52–54: `!byte.is_ascii()
|| self.contains(byte)`; `CONTROLS`, lines 103–114). -/
def isControlOrNonAscii (b : Std.U8) : Bool :=
  decide (128 ≤ b.val ∨ b.val < 32 ∨ b.val = 127)

/-- The uppercase hexadecimal digit of `n < 16` (`0`–`9`, `A`–`F`), as in the table of
`percent_encode_byte` (`percent-encoding-2.3.2/src/lib.rs` lines 73–100). -/
def upperHexDigit (n : Nat) : Std.U8 :=
  if n < 10 then byte (48 + n) else byte (55 + n)

/-- `%XX` with the two uppercase hexadecimal digits of the byte (`percent_encode_byte`,
`percent-encoding-2.3.2/src/lib.rs` lines 73–100). -/
def percentEncodeByte (b : Std.U8) : List Std.U8 :=
  [byte 37, upperHexDigit (b.val / 16), upperHexDigit (b.val % 16)]

/-- The bytes of `utf8_percent_encode(input, CONTROLS)`, the concatenation of the chunks its
iterator yields (`percent-encoding-2.3.2/src/lib.rs` lines 147–176): every byte for which
`isControlOrNonAscii` holds becomes `%XX`, every other byte is kept. -/
def percentEncodeControls : List Std.U8 → List Std.U8
  | [] => []
  | b :: rest =>
    if isControlOrNonAscii b then percentEncodeByte b ++ percentEncodeControls rest
    else b :: percentEncodeControls rest

/-- The value of a hexadecimal digit of either case (`char::from(b).to_digit(16)`), `none` for
every other byte. -/
def hexDigitValue? (b : Std.U8) : Option Nat := digitValue? 16 b

/-- The percent-decoding of `l` after the bytes already read, `state`: `none` if no `%` is
pending, `some none` after a `%`, `some (some h)` after a `%` and a hexadecimal digit `h`. A
pending `%` and digit are decoded with the next byte if that is a hexadecimal digit too;
otherwise they are kept as they are and the next byte is read again with no `%` pending. This
is `PercentDecode::next` (`percent-encoding-2.3.2/src/lib.rs` lines 252–277) written one byte
at a time: `after_percent_sign` looks at the two bytes after a `%` and consumes them only if
both are hexadecimal digits, otherwise the `%` is yielded and the following bytes are read
normally. -/
def percentDecodeFrom : Option (Option Std.U8) → List Std.U8 → List Std.U8
  | none, [] => []
  | some none, [] => [byte 37]
  | some (some h), [] => [byte 37, h]
  | none, c :: rest =>
    if c.val = 37 then percentDecodeFrom (some none) rest
    else c :: percentDecodeFrom none rest
  | some none, c :: rest =>
    match hexDigitValue? c with
    | some _ => percentDecodeFrom (some (some c)) rest
    | none =>
      if c.val = 37 then byte 37 :: percentDecodeFrom (some none) rest
      else byte 37 :: c :: percentDecodeFrom none rest
  | some (some h), c :: rest =>
    match hexDigitValue? h, hexDigitValue? c with
    | some a, some b => byte (16 * a + b) :: percentDecodeFrom none rest
    | _, _ =>
      if c.val = 37 then byte 37 :: h :: percentDecodeFrom (some none) rest
      else byte 37 :: h :: c :: percentDecodeFrom none rest

/-- The bytes of `percent_decode(input)` (`percent-encoding-2.3.2/src/lib.rs` lines 252–277):
`%` followed by two hexadecimal digits (either case) becomes the byte they denote; every other
byte, including a `%` not followed by two hexadecimal digits, is kept
(`ExtModel.percentDecodeFrom` with no `%` pending). -/
def percentDecode (l : List Std.U8) : List Std.U8 := percentDecodeFrom none l

/-- The byte with ASCII lowercase letters mapped to uppercase (`u8::to_ascii_uppercase`,
`core/src/num/mod.rs`: `*self & !(self.is_ascii_lowercase() as u8 * 0x20)`), other bytes
unchanged. -/
def asciiUppercase (b : Std.U8) : Std.U8 :=
  if 97 ≤ b.val ∧ b.val ≤ 122 then byte (b.val - 32) else b

/-- The model of `Iterator::all` on a list of remaining elements: call the closure on each in
order and stop at the first `false`. Returns the result and the number of elements consumed
(as `ExtModel.sliceIterAny` for `any`). -/
def sliceIterAll {T F : Type} (inst : core.ops.function.FnMut F T Bool) :
    List T → F → Result (Bool × Nat)
  | [], _ => ok (true, 0)
  | x :: rest, f => do
    let (b, f) ← inst.call_mut f x
    if b then do
      let (r, n) ← sliceIterAll inst rest f
      ok (r, n + 1)
    else ok (false, 1)

/-- Whether `value` is equal to some element of the list, compared as hashbrown's
`HashMap::insert` compares (`value == element` through the `Eq` instance of `T`, which
`equivalent_key` calls; its failures propagate). Used for the element list of the `HashSet`
model. -/
def listContainsEq {T : Type} (corecmpEqInst : core.cmp.Eq T) (value : T) :
    List T → Result Bool
  | [] => ok false
  | x :: rest => do
    let b ← corecmpEqInst.partialEqInst.eq value x
    if b then ok true else listContainsEq corecmpEqInst value rest

/-- `true` if the bytes `a` are less than the bytes `b` in Rust's order of byte slices
(`Ord for [u8]`, `core/src/slice/cmp.rs`: lexicographic, compared byte by byte as unsigned
numbers, a proper prefix before the longer slice). Rust's `Ord for str` and `Ord for String`
compare the UTF-8 bytes this way (`core/src/str/traits.rs`:
`self.as_bytes().cmp(other.as_bytes())`; `String` derives `Ord` from its `Vec<u8>`). -/
def bytesLt : List Std.U8 → List Std.U8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys =>
    if a.val < b.val then true else if a.val = b.val then bytesLt xs ys else false

/-- `BTreeMap::insert` on the entries of a map with `String` keys, kept sorted by key in Rust's
`String` order (`ExtModel.bytesLt` on the UTF-8 bytes) with pairwise distinct keys: walking the
entries in order, at the first entry whose key is not less than `k`, replace its value by `v` and
return the old value if its key is `k` (the stored key is kept, as Rust's "the key is not
updated"; equal `String`s are identical), otherwise insert `(k, v)` before it and return `none`;
after the last entry, append `(k, v)` and return `none`. On sorted entries this is the `BTreeMap`
result; every list built from `[]` by `mapInsert` is sorted (`Proofs.External.Skill`). -/
def mapInsert {V : Type} (k : String) (v : V) :
    List (String × V) → Option V × List (String × V)
  | [] => (none, [(k, v)])
  | (k', v') :: rest =>
    if k' = k then (some v', (k', v) :: rest)
    else if bytesLt (utf8 k) (utf8 k') then (none, (k, v) :: (k', v') :: rest)
    else
      let r := mapInsert k v rest
      (r.1, (k', v') :: r.2)

end ExtModel

/-- [rmcp::model::skill::prim::sha256]:
    Source: 'crates/rmcp/src/model/skill.rs', lines 588:4-590:5
    Visibility: public

**Model:** `ok (sha256 bytes)`, an opaque value (`Sha256::digest(bytes).into()`:
`sha2-0.11.3`, `Digest::digest`, `digest-0.11.3/src/digest.rs`; the `Array<u8, U32>` converts to
`[u8; 32]`). Never panics within the size convention (module docstring): SHA-256 finalisation
overflows its `u64` bit length, and panics under `overflow-checks`, only for an input of at
least `2^61` bytes (`sha2-0.11.3/src/block_api.rs` line 66), as stated for `hmac_sha256`. -/
def model.skill.prim.sha256 (bytes : Slice Std.U8) : Result (Std.Array Std.U8 32#usize) :=
  ok (ExtModel.sha256 bytes.val)

/-- [rmcp::model::skill::prim::find_query_or_fragment]:
    Source: 'crates/rmcp/src/model/skill.rs', lines 592:4-594:5
    Visibility: public

**Model:** the index of the first byte `?` (63) or `#` (35), `None` if there is none
(`s.find(['?', '#'])`: `str::find` with a `[char; 2]` pattern returns the byte index of the first
char in the set, `core/src/str/mod.rs`, `find`, and `core/src/str/pattern.rs`,
`MultiCharEqSearcher`;
in UTF-8 the bytes 63 and 35 occur only as these chars). Defined on every `Str`. -/
def model.skill.prim.find_query_or_fragment (s : Str) : Result (Option Std.Usize) :=
  ok ((s.val.findIdx? (fun b => decide (b.val = 63 ∨ b.val = 35))).map ExtModel.usize)

/-- [rmcp::model::skill::prim::strip_suffix]:
    Source: 'crates/rmcp/src/model/skill.rs', lines 596:4-598:5
    Visibility: public

**Model:** `Some` of all but the last `suffix.len()` bytes if `s` ends with the bytes of
`suffix`, otherwise `None` (`s.strip_suffix(suffix)` with a `&str` pattern:
`core/src/str/pattern.rs`, `impl Pattern for &str`, `strip_suffix_of`: `is_suffix_of`, i.e.
`haystack.as_bytes().ends_with(self.as_bytes())`, then `haystack[..len - self.len()]`). The test
`s.drop (len - n) = suffix` holds exactly when `suffix` is a suffix of `s` (for `n > len` it would
say `s = suffix`, which has the wrong length). Defined on every `Str`. -/
def model.skill.prim.strip_suffix (s : Str) (suffix : Str) : Result (Option Str) :=
  if s.val.drop (s.val.length - suffix.val.length) = suffix.val then
    ok (some (Slice.from (s.val.take (s.val.length - suffix.val.length))
      (ExtModel.length_take_le_max s _)))
  else ok none

/-- [rmcp::model::skill::prim::strip_prefix]:
    Source: 'crates/rmcp/src/model/skill.rs', lines 600:4-602:5
    Visibility: public

**Model:** `Some` of the bytes after the first `prefix.len()` if `s` starts with the bytes of
`prefix`, otherwise `None` (`s.strip_prefix(prefix)` with a `&str` pattern:
`core/src/str/pattern.rs`, `impl Pattern for &str`, `strip_prefix_of`: `is_prefix_of`, i.e.
`haystack.as_bytes().starts_with(self.as_bytes())`, then `haystack[self.len()..]`). Defined on
every `Str`. -/
def model.skill.prim.strip_prefix (s : Str) («prefix» : Str) : Result (Option Str) :=
  if s.val.take «prefix».val.length = «prefix».val then
    ok (some (Slice.from (s.val.drop «prefix».val.length)
      (ExtModel.length_drop_le_max s _)))
  else ok none

/-- [rmcp::model::skill::prim::last_slash_segment]:
    Source: 'crates/rmcp/src/model/skill.rs', lines 604:4-606:5
    Visibility: public

**Model:** the bytes after the last `/` (47), all of `s` if there is none
(`s.rsplit('/').next().unwrap_or(s)`: `rsplit` always yields at least one item, the last part of
the split, `core/src/str/iter.rs`, `RSplit`; the `unwrap_or` is never taken). Defined on every
`Str`. -/
def model.skill.prim.last_slash_segment (s : Str) : Result Str :=
  ok (Slice.from (s.val.drop (ExtModel.lastSegmentStart (ExtModel.byte 47) s.val))
    (ExtModel.length_drop_le_max s _))

/-- [rmcp::model::skill::prim::split_slash]:
    Source: 'crates/rmcp/src/model/skill.rs', lines 608:4-610:5
    Visibility: public

**Model:** the parts of `s` between the `/` bytes (`ExtModel.splitBytes`), each as a `String`,
collected into a `Vec` (`s.split('/').map(str::to_owned).collect()`). `fail undef` if a part is
not UTF-8, which no part of a Rust `&str` split at an ASCII byte is (the `Str` convention,
module docstring); `fail panic` if the `Vec` of 24-byte `String`s would exceed `isize::MAX`
bytes (`ExtModel.collectVec`). The panic is patch-induced (the original call sites stream the
split or collect 16-byte `&str`s; patch 04 header, patch-induced premise 2) and unreachable on
the translated x86_64 target, where a `&str` has fewer than 2^57 bytes. -/
def model.skill.prim.split_slash (s : Str) : Result (alloc.vec.Vec String) := do
  let parts ← ExtModel.stringsOfBytes (ExtModel.splitBytes (ExtModel.byte 47) s.val)
  ExtModel.collectVec 24 parts

/-- [rmcp::model::skill::prim::join_slash]:
    Source: 'crates/rmcp/src/model/skill.rs', lines 612:4-614:5
    Visibility: public

**Model:** the segments joined with `/` (`segments.join("/")`: `alloc/src/str.rs`,
`join_generic_copy`, which reserves the exact total length and copies the separator between
consecutive segments; `""` for no segment), subject to the `String` length limit
(`ExtModel.growString`: the total length is computed with `checked_add` and the reservation
panics above `isize::MAX` bytes). -/
def model.skill.prim.join_slash (segments : alloc.vec.Vec String) : Result String :=
  ExtModel.growString (String.intercalate "/" segments.val)

/-- [rmcp::model::skill::prim::split_once_percent]:
    Source: 'crates/rmcp/src/model/skill.rs', lines 616:4-618:5
    Visibility: public

**Model:** `Some` of the bytes before and after the first `%` (37), `None` if there is none
(`s.split_once('%')`: `core/src/str/mod.rs`, `split_once`, finds the first match and returns
`(&self[..start], &self[end..])`). Defined on every `Str`. -/
def model.skill.prim.split_once_percent (s : Str) : Result (Option (Str × Str)) :=
  match s.val.findIdx? (fun b => decide (b.val = 37)) with
  | none => ok none
  | some i =>
    ok (some (Slice.from (s.val.take i) (ExtModel.length_take_le_max s _),
      Slice.from (s.val.drop (i + 1)) (ExtModel.length_drop_le_max s _)))

/-- [rmcp::model::skill::prim::split_percent]:
    Source: 'crates/rmcp/src/model/skill.rs', lines 620:4-622:5
    Visibility: public

**Model:** as `split_slash`, at the `%` bytes (37) (`s.split('%').map(str::to_owned).collect()`),
with the same `fail undef` and `fail panic` cases (the panic patch-induced and unreachable, as
for `split_slash`). -/
def model.skill.prim.split_percent (s : Str) : Result (alloc.vec.Vec String) := do
  let parts ← ExtModel.stringsOfBytes (ExtModel.splitBytes (ExtModel.byte 37) s.val)
  ExtModel.collectVec 24 parts

/-- [rmcp::model::skill::prim::percent_encode_controls]:
    Source: 'crates/rmcp/src/model/skill.rs', lines 624:4-626:5
    Visibility: public

**Model:** `Cow::Borrowed(s)` if no byte needs encoding (in particular for the empty string);
`Cow::Borrowed` of `%XX` if `s` is a single byte that needs encoding; otherwise `Cow::Owned` of the
`String` of `ExtModel.percentEncodeControls`, which is ASCII. This is
`utf8_percent_encode(value, CONTROLS).into()` (`percent-encoding-2.3.2/src/lib.rs` lines
136–138 and 194–209): the conversion takes the first two chunks of the iterator (lines
147–176: a chunk is either `%XX` for one byte that needs encoding or a maximal run of bytes that
do not) and returns `Borrowed("")` for none, `Borrowed(first)` for exactly one, and otherwise
the owned concatenation of all chunks. There is at most one chunk exactly when no byte needs
encoding (one run, or none for the empty input) or the input is one byte that needs encoding; a
byte that needs encoding next to any other byte gives two chunks. The owned string is subject to
the `String` length limit (`ExtModel.growString`). Defined on every `Str`. -/
def model.skill.prim.percent_encode_controls (value : Str) :
    Result (alloc.borrow.Cow Str String) :=
  if value.val.all (fun b => !ExtModel.isControlOrNonAscii b) then
    ok (alloc.borrow.Cow.Borrowed value)
  else
    match value.val with
    | [b] =>
      ok (alloc.borrow.Cow.Borrowed (Slice.from (ExtModel.percentEncodeByte b) (by
        simp only [ExtModel.percentEncodeByte, List.length_cons, List.length_nil]
        scalar_tac)))
    | _ => do
      let s ← ExtModel.growString (String.ofList ((ExtModel.percentEncodeControls value.val).map
        (fun b => Char.ofNat b.val)))
      ok (alloc.borrow.Cow.Owned s)

/-- [rmcp::model::skill::prim::percent_decode_utf8]:
    Source: 'crates/rmcp/src/model/skill.rs', lines 628:4-633:5
    Visibility: public

**Model:** `Some s` if the percent-decoded bytes (`ExtModel.percentDecode`) are the UTF-8
encoding of `s`, otherwise `None` (`percent_decode_str(s).decode_utf8().ok().map(Cow::into_owned)`:
`percent-encoding-2.3.2/src/lib.rs` lines 217–219 and 312–323; `decode_utf8` checks the decoded
bytes with `str::from_utf8` or `String::from_utf8`, whichever the `Cow` holds, and both decide
UTF-8 validity, see `ExtModel.strOfBytes?`). The decoded bytes are at most as many as the input
bytes, so no capacity panic is possible. Defined on every `Str`. -/
def model.skill.prim.percent_decode_utf8 (s : Str) : Result (Option String) :=
  ok (ExtModel.strOfBytes? (ExtModel.percentDecode s.val))

/-- [rmcp::model::skill::prim::nfkc]:
    Source: 'crates/rmcp/src/model/skill.rs', lines 635:4-637:5
    Visibility: public

**Model:** the characters `nfkc cs` of the NFKC form of the characters `cs` of `s`, an opaque
value, collected into a `Vec` (`s.nfkc().collect()`: `unicode-normalization-0.1.26`,
`UnicodeNormalization for str`, `src/lib.rs`, an iterator over the `chars()` of `s`).
`fail undef` if `s` is not UTF-8, which no Rust `&str` is (the `Str` convention); `fail panic` if
the `Vec` of 4-byte `char`s would exceed `isize::MAX` bytes (`ExtModel.collectVec`). -/
def model.skill.prim.nfkc (s : Str) : Result (alloc.vec.Vec Char) :=
  match ExtModel.strOfBytes? s.val with
  | some str => ExtModel.collectVec 4 (ExtModel.nfkc str.toList)
  | none => fail undef

/-- [unicode_general_category::category::get_general_category]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/unicode-general-category-1.1.0/src/category.rs', lines 15:0-15:57
    Name pattern: [unicode_general_category::category::get_general_category]
    Visibility: public

**Model:** `ok (generalCategory c)`, an opaque value (lines 15–23: a table lookup that never
panics, the indices being bounded by the generated tables). -/
@[rust_fun "unicode_general_category::category::get_general_category"]
def unicode_general_category.category.get_general_category (c : Char) :
    Result unicode_general_category.tables.GeneralCategory :=
  ok (ExtModel.generalCategory c)

/-- [core::array::iter::{impl core::iter::traits::collect::IntoIterator<T, core::array::iter::IntoIter<T, N>> for [T; N]}::into_iter]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 59:4-59:40
    Name pattern: [core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter]
    Visibility: public

**Model:** the iterator over the whole array, `alive = 0..N` (lines 59–78:
`InnerSized::new_unchecked(IndexRange::zero_to(N), data)` on the array reinterpreted as
`[MaybeUninit<T>; N]`). -/
@[rust_fun
  "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type} {N : Std.Usize}
    (self : Array T N) : Result (core.array.iter.IntoIter T N) :=
  ok { data := self, aliveStart := 0, aliveEnd := N.val, aliveStart_le := Nat.zero_le _,
       aliveEnd_le := Nat.le_refl _ }

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::next]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 245:4-245:44
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next]
    Visibility: public

**Model:** if the alive range is not empty, the element at its start, and the iterator with the
start moved one on; otherwise `None` and the iterator unchanged (lines 245–247,
`self.unsize_mut().next()`; `PolymorphicIter::next`, `array/iter/iter_inner.rs` lines 206–222:
`self.alive.next().map(|idx| data[idx].assume_init_read())`; `IndexRange::next`,
`core/src/ops/index_range.rs` lines 130–137). The index is in bounds by the invariants of the
model type. -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type} {N : Std.Usize}
    (self : core.array.iter.IntoIter T N) :
    Result (Option T × core.array.iter.IntoIter T N) :=
  if h : self.aliveStart < self.aliveEnd then
    ok (some (self.data.val[self.aliveStart]'(by
          have h1 := self.data.property
          have h2 := self.aliveEnd_le
          omega)),
      { self with aliveStart := self.aliveStart + 1, aliveStart_le := h })
  else ok (none, self)

/-- [core::bool::{bool}::then_some]:
    Source: '/rustc/library/core/src/bool.rs', lines 38:4-38:72
    Name pattern: [core::bool::{bool}::then_some]
    Visibility: public

**Model:** `Some t` if `self`, otherwise `None` (lines 38–40). -/
@[rust_fun "core::bool::{bool}::then_some"]
def core.bool.Bool.then_some {T : Type} (self : Bool) (t : T) : Result (Option T) :=
  if self then ok (some t) else ok none

/-- [core::char::convert::{impl core::convert::From<u8> for char}::from]:
    Source: '/rustc/library/core/src/char/convert.rs', lines 229:4-229:26
    Name pattern: [core::char::convert::{core::convert::From<char, u8>}::from]
    Visibility: public

**Model:** the character with the byte's value as code point, `U+0000`–`U+00FF` (`i as char`,
lines 229–231; every such value is a Unicode scalar value). -/
@[rust_fun "core::char::convert::{core::convert::From<char, u8>}::from"]
def Char.Insts.CoreConvertFromU8.from (i : Std.U8) : Result Char :=
  ok (Char.ofNat i.val)

/-- [core::cmp::impls::{impl core::cmp::PartialEq<char> for char}::eq]:
    Source: '/rustc/library/core/src/cmp.rs', lines 2163:16-2163:50
    Name pattern: [core::cmp::impls::{core::cmp::PartialEq<char, char>}::eq]
    Visibility: public

**Model:** equality of the characters (`*self == *other`, line 2163, for the primitive `char`:
equality of the code points). -/
@[rust_fun "core::cmp::impls::{core::cmp::PartialEq<char, char>}::eq"]
def Char.Insts.CoreCmpPartialEqChar.eq (self : Char) (other : Char) : Result Bool :=
  ok (decide (self = other))

/-- [core::iter::traits::iterator::Iterator::all]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 2848:4-2851:64
    Name pattern: [core::iter::traits::iterator::Iterator::all]
    Visibility: public

**Model:** calls `next` and the closure alternately until the closure returns `false` (result
`false`) or `next` returns `None` (result `true`), through the `loop` combinator of the Aeneas
library, which is `div` if this never happens. The Rust default method is
`self.try_fold((), check(f)) == ControlFlow::Continue(())` (lines 2848–2863), and the default
`try_fold` is that `next` loop. Stated exception: an iterator that overrides `try_fold` is
modelled by the loop. Declared by the Aeneas template; no generated definition calls it (the
translated code calls the `Bytes` override below). -/
@[rust_fun "core::iter::traits::iterator::Iterator::all"]
def core.iter.traits.iterator.Iterator.all.default {Self : Type} {F : Type} {Clause0_Item : Type}
    (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
    (opsfunctionFnMutFTupleClause0_ItemBoolInst :
      core.ops.function.FnMut F Clause0_Item Bool)
    (self : Self) (f : F) : Result (Bool × Self) :=
  loop (fun (st : Self × F) => do
      let (o, it) ← IteratorInst.next st.1
      match o with
      | none => ok (ControlFlow.done (true, it))
      | some x => do
        let (b, f) ← opsfunctionFnMutFTupleClause0_ItemBoolInst.call_mut st.2 x
        if b then ok (ControlFlow.cont (it, f)) else ok (ControlFlow.done (false, it)))
    (self, f)

/-- [core::num::error::{impl core::fmt::Debug for core::num::error::ParseIntError}::fmt]:
    Source: '/rustc/library/core/src/num/error.rs', lines 67:9-67:14
    Name pattern: [core::num::error::{core::fmt::Debug<core::num::error::ParseIntError>}::fmt]
    Visibility: public

**Model (total, lead decision 2026-11-25; a stated exception of the trusted base):** `Ok(())`
and the formatter unchanged; the text
written (the derived `Debug` output `ParseIntError { kind: .. }`, line 67) is not modelled, as
for the `Debug` models of the Aeneas library (`core.fmt.DebugBool.fmt`). It is reached only
through `Result::expect` in `push_normalized_part`, whose `Err` path is `fail panic` whatever the
formatter holds (`core.result.Result.expect` of the Aeneas library), and that path is never taken
(`from_str_radix` is called on two hexadecimal digits, checked before the call). An exact model
is not possible: `core::fmt::Formatter` is opaque in the Aeneas library, so the written text has
no representation. -/
@[rust_fun
  "core::num::error::{core::fmt::Debug<core::num::error::ParseIntError>}::fmt"]
def core.num.error.ParseIntError.Insts.CoreFmtDebug.fmt (_self : core.num.error.ParseIntError)
    (f : core.fmt.Formatter) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), f)

/-- [core::num::{u8}::is_ascii_alphanumeric]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 937:4-937:53
    Name pattern: [core::num::{u8}::is_ascii_alphanumeric]
    Visibility: public

**Model:** `true` exactly for `0`–`9`, `A`–`Z` and `a`–`z` (lines 937–939). -/
@[rust_fun "core::num::{u8}::is_ascii_alphanumeric"]
def core.num.U8.is_ascii_alphanumeric (self : Std.U8) : Result Bool :=
  ok (decide ((48 ≤ self.val ∧ self.val ≤ 57) ∨ (65 ≤ self.val ∧ self.val ≤ 90) ∨
    (97 ≤ self.val ∧ self.val ≤ 122)))

/-- [core::num::{u8}::is_ascii_hexdigit]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 1039:4-1039:49
    Name pattern: [core::num::{u8}::is_ascii_hexdigit]
    Visibility: public

**Model:** `true` exactly for `0`–`9`, `A`–`F` and `a`–`f` (lines 1039–1041). -/
@[rust_fun "core::num::{u8}::is_ascii_hexdigit"]
def core.num.U8.is_ascii_hexdigit (self : Std.U8) : Result Bool :=
  ok (decide ((48 ≤ self.val ∧ self.val ≤ 57) ∨ (65 ≤ self.val ∧ self.val ≤ 70) ∨
    (97 ≤ self.val ∧ self.val ≤ 102)))

/-- [core::num::{u8}::from_str_radix]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 1700:12-1700:96
    Name pattern: [core::num::{u8}::from_str_radix]
    Visibility: public

**Model:** `fail panic` if `radix` is not in `2..=36` (`from_ascii_bytes_radix_panic`, lines
1788–1790, before any other check); otherwise `Ok v` where `ExtModel.u8FromAscii` gives the
number `v` and `Err { kind }` where it gives the error kind. Rust: `from_str_radix(src, radix) =
u8::from_ascii_bytes_radix_impl(src.as_bytes(), radix)` (lines 1700–1702). Grammar: an optional
single `+`, then at least one digit of the radix and nothing else (no `-`: the type is unsigned);
error kinds `Empty`, `InvalidDigit`, `PosOverflow` (the first met from the left; a non-digit
before an overflow at the same position). The model reads only the bytes, as Rust does, so it is
defined on every `Str`. The number `v` is at most 255 (checked by the loop), so it is the value
of the `U8` built from it. -/
@[rust_fun "core::num::{u8}::from_str_radix"]
def core.num.U8.from_str_radix (src : Str) (radix : Std.U32) :
    Result (core.result.Result Std.U8 core.num.error.ParseIntError) :=
  if radix.val < 2 ∨ 36 < radix.val then fail panic
  else
    match ExtModel.u8FromAscii radix.val src.val with
    | .ok v => ok (core.result.Result.Ok (ExtModel.byte v))
    | .error kind => ok (core.result.Result.Err { kind })

/-- [core::option::{core::option::Option<T>}::as_deref]:
    Source: '/rustc/library/core/src/option.rs', lines 1388:4-1390:25
    Name pattern: [core::option::{core::option::Option<@T>}::as_deref]
    Visibility: public

**Model:** `Some t ↦ Some (t.deref())` through the `Deref` instance (its failure propagates),
`None ↦ None` (`self.as_ref().map(Deref::deref)`, lines 1388–1393). -/
@[rust_fun "core::option::{core::option::Option<@T>}::as_deref"]
def core.option.Option.as_deref {T : Type} {Clause0_Target : Type}
    (opsderefDerefInst : core.ops.deref.Deref T Clause0_Target) (self : Option T) :
    Result (Option Clause0_Target) :=
  match self with
  | some t => do
    let x ← opsderefDerefInst.deref t
    ok (some x)
  | none => ok none

/-- [core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch]:
    Source: '/rustc/library/core/src/option.rs', lines 2875:4-2875:64
    Name pattern: [core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch]
    Visibility: public

**Model:** `Some v ↦ Continue v`, `None ↦ Break None` (lines 2875–2880; the `?` operator). -/
@[rust_fun
  "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} (self : Option T) :
    Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  match self with
  | some v => ok (core.ops.control_flow.ControlFlow.Continue v)
  | none => ok (core.ops.control_flow.ControlFlow.Break none)

/-- [core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> for core::option::Option<T>}::from_residual]:
    Source: '/rustc/library/core/src/option.rs', lines 2889:4-2889:49
    Name pattern: [core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual]
    Visibility: public

**Model:** `None ↦ None` (lines 2889–2893; `Option<!>` has no other value, `Never` being
empty). -/
@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (T : Type)
    (residual : Option Never) : Result (Option T) :=
  match residual with
  | none => ok none
  | some n => nomatch n

/-- [core::str::iter::{impl core::iter::traits::iterator::Iterator<u8> for core::str::iter::Bytes<'_0>}::all]:
    Source: '/rustc/library/core/src/str/iter.rs', lines 316:4-318:37
    Name pattern: [core::str::iter::{core::iter::traits::iterator::Iterator<core::str::iter::Bytes<'0>, u8>}::all]
    Visibility: public

**Model:** calls the closure (through its `FnMut` instance, whose failures propagate) on the
remaining bytes in order, stops at the first `false`, and returns whether none was found and
the iterator advanced past every byte it consumed (`ExtModel.sliceIterAll`). The Rust function
is `self.0.all(f)` (lines 316–321) on `Copied<slice::Iter<u8>>`, the default `Iterator::all`
(`try_fold` of `Copied` forwards to the slice iterator's `try_fold` with the copied items), which
consumes the items up to and including the first one for which the closure returns `false`. -/
@[rust_fun
  "core::str::iter::{core::iter::traits::iterator::Iterator<core::str::iter::Bytes<'0>, u8>}::all"]
def core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.all {F : Type}
    (opsfunctionFnMutFTupleU8BoolInst : core.ops.function.FnMut F Std.U8 Bool)
    (self : core.str.iter.Bytes) (f : F) : Result (Bool × core.str.iter.Bytes) := do
  let (b, n) ← ExtModel.sliceIterAll opsfunctionFnMutFTupleU8BoolInst
    (self.inner.slice.val.drop self.inner.i) f
  ok (b, { inner := { self.inner with i := self.inner.i + n } })

/-- [core::str::{str}::is_empty]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 175:4-175:40
    Name pattern: [core::str::{str}::is_empty]
    Visibility: public

**Model:** `true` exactly for no bytes (`self.len() == 0`, lines 175–177), for every `Str`. -/
@[rust_fun "core::str::{str}::is_empty"]
def core.str.Str.is_empty (self : Str) : Result Bool :=
  ok self.val.isEmpty

/-- Whether byte index `i` is a char boundary of the bytes `l` (`str::is_char_boundary`,
`core/src/str/mod.rs` lines 377–400): `0` always; at or beyond the end exactly the length; inside,
when the byte at `i` is not a UTF-8 continuation byte (`(b as i8) >= -0x40`, i.e. `b < 128` or
`b ≥ 192`, `core/src/num/mod.rs` lines 1236–1239). -/
def ExtModel.isCharBoundary (l : List Std.U8) (i : Nat) : Bool :=
  if i = 0 then true
  else if l.length ≤ i then decide (i = l.length)
  else decide ((l.getD i (ExtModel.byte 0)).val < 128 ∨ 192 ≤ (l.getD i (ExtModel.byte 0)).val)

/-- [core::str::{str}::split_at_checked]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 942:4-942:76
    Name pattern: [core::str::{str}::split_at_checked]
    Visibility: public

**Model:** `Some` of the bytes before and from `mid` if `mid` is a char boundary
(`ExtModel.isCharBoundary`), otherwise `None` (lines 942–950). Defined on every `Str`. -/
@[rust_fun "core::str::{str}::split_at_checked"]
def core.str.Str.split_at_checked (self : Str) (mid : Std.Usize) : Result (Option (Str × Str)) :=
  if ExtModel.isCharBoundary self.val mid.val then
    ok (some (Slice.from (self.val.take mid.val) (ExtModel.length_take_le_max self _),
      Slice.from (self.val.drop mid.val) (ExtModel.length_drop_le_max self _)))
  else ok none

/-- [core::str::{str}::split_at]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 861:4-861:60
    Name pattern: [core::str::{str}::split_at]
    Visibility: public

**Model:** the bytes before and from `mid` if `mid` is a char boundary, otherwise `fail panic`
(lines 861–866: `split_at_checked`, and `slice_error_fail` panics on `None`). Defined on every
`Str`. -/
@[rust_fun "core::str::{str}::split_at"]
def core.str.Str.split_at (self : Str) (mid : Std.Usize) : Result (Str × Str) :=
  if ExtModel.isCharBoundary self.val mid.val then
    ok (Slice.from (self.val.take mid.val) (ExtModel.length_take_le_max self _),
      Slice.from (self.val.drop mid.val) (ExtModel.length_drop_le_max self _))
  else fail panic

/-- [core::str::{str}::bytes]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 1179:4-1179:36
    Name pattern: [core::str::{str}::bytes]
    Visibility: public

**Model:** the byte iterator at the first byte (`Bytes(self.as_bytes().iter().copied())`, lines
1179–1181; `slice::iter` of the Aeneas library starts at index 0). -/
@[rust_fun "core::str::{str}::bytes"]
def core.str.Str.bytes (self : Str) : Result core.str.iter.Bytes :=
  ok { inner := { slice := self, i := 0 } }

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, std::hash::random::RandomState, alloc::alloc::Global>}::with_capacity]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 169:4-169:68
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, std::hash::random::RandomState, alloc::alloc::Global>}::with_capacity]
    Visibility: public

**Model:** the empty set with hash builder `ExtModel.randomState` and the `Global` allocator
(`HashSet::with_capacity_and_hasher(capacity, Default::default())`, lines 169–171; hashbrown
0.17.1 `HashSet::with_capacity_and_hasher`, `src/set.rs` lines 502–506). Capacity is not part of
the value model. Stated exceptions, as for `HashMap::new`: the `RandomState` keys are random in
Rust and an unknown constant here (`ExtModel.randomState`), and the panic of the operating
system's random source is not modelled. The review rule of `ExtModel.randomState` applies to
the `hash_builder` of a set built here and to the equality of two such sets. Not modelled
either: hashbrown's "Hash table capacity overflow" panic, which needs `capacity * 8 / 7` to
overflow `usize` or a table of more than `isize::MAX` bytes. It depends on `size_of::<T>()`,
which the model does not have (a merged type), and it cannot occur in the translation within
the size convention (module docstring): `capacity` is the length of a slice of `SkillResource`
or `Skill` values (each at least 24 bytes) held in an address space of at most `2^57` bytes, so
`capacity < 2^53`, and the table of `String`s then has at most `2^54` buckets of 25 bytes (the
element and one control byte), far below `isize::MAX`. Allocation
failure is not modelled (memory convention). -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, std::hash::random::RandomState, alloc::alloc::Global>}::with_capacity"]
def std.collections.hash.set.HashSetTRandomStateGlobal.with_capacity (T : Type)
    (_capacity : Std.Usize) :
    Result (std.collections.hash.set.HashSet T std.hash.random.RandomState alloc.alloc.Global) :=
  ok { hash_builder := ExtModel.randomState, alloc := alloc.alloc.Global.mk, elements := [] }

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::insert]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 1034:4-1034:46
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::insert]
    Visibility: public

**Model:** if an element equal to `value` is present (`ExtModel.listContainsEq`), `false`
and the set unchanged; otherwise `true` and the set with `value` added. The Rust function is
`self.base.insert(value)` (lines 1034–1036), i.e. hashbrown 0.17.1 `HashSet::insert`
(`src/set.rs` lines 1074–1076: `self.map.insert(value, ()).is_none()`), and `HashMap::insert`
(`src/map.rs` lines 1806–1823) replaces the unit value of an equal key, keeping the stored key,
or inserts the new one. Hashing is not modelled, for the reason given at
`std.collections.hash.map.HashMap.get` (faithful for `Hash`/`Eq` instances that agree and do not
fail; the instances in the translation are `T = String` and, since translation patch 25,
`T = Cow<'static, str>` (`disable_route`, `with_disabled`), whose `Hash` hashes `&**self`
(`alloc/src/borrow.rs` lines 446–454) and whose equality is that of the `str`s it derefs to (lines
386–395), so they agree and do not fail; the `Cow` models of the section "`ToolRouter`
registration and visibility"). Not modelled: the growth of the table (memory convention). -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::insert"]
def std.collections.hash.set.HashSet.insert {T : Type} {S : Type} {A : Type}
    {Clause2_Hasher : Type} (corecmpEqInst : core.cmp.Eq T)
    (_corehashHashInst : core.hash.Hash T)
    (_corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher)
    (self : std.collections.hash.set.HashSet T S A) (value : T) :
    Result (Bool × (std.collections.hash.set.HashSet T S A)) := do
  let found ← ExtModel.listContainsEq corecmpEqInst value self.elements
  if found then ok (false, self)
  else ok (true, { self with elements := self.elements ++ [value] })

/-- [alloc::borrow::{alloc::borrow::Cow<'_0, B, Clause0_Owned>}::into_owned]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 332:4-332:52
    Name pattern: [alloc::borrow::{alloc::borrow::Cow<'0, @B, @Clause0_Owned>}::into_owned]
    Visibility: public

**Model:** `Borrowed b ↦ b.to_owned()` through the `ToOwned` instance (its failure propagates),
`Owned o ↦ o` (lines 332–337). -/
@[rust_fun
  "alloc::borrow::{alloc::borrow::Cow<'0, @B, @Clause0_Owned>}::into_owned"]
def alloc.borrow.Cow.into_owned {B : Type} {Clause0_Owned : Type}
    (ToOwnedInst : alloc.borrow.ToOwned B Clause0_Owned)
    (self : alloc.borrow.Cow B Clause0_Owned) : Result Clause0_Owned :=
  match self with
  | alloc.borrow.Cow.Borrowed b => ToOwnedInst.to_owned b
  | alloc.borrow.Cow.Owned o => ok o

/-- [alloc::borrow::{impl core::ops::deref::Deref<B> for alloc::borrow::Cow<'_0, B, Clause0_Owned>}::deref]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 350:4-350:25
    Name pattern: [alloc::borrow::{core::ops::deref::Deref<alloc::borrow::Cow<'0, @B, @Clause0_Owned>, @B>}::deref]
    Visibility: public

**Model:** `Borrowed b ↦ b`, `Owned o ↦ o.borrow()` through the `Borrow` instance of the
`ToOwned` instance (its failure propagates) (lines 350–355). -/
@[rust_fun
  "alloc::borrow::{core::ops::deref::Deref<alloc::borrow::Cow<'0, @B, @Clause0_Owned>, @B>}::deref"]
def alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref {B : Type _} {Clause0_Owned : Type _}
    (ToOwnedInst : alloc.borrow.ToOwned B Clause0_Owned)
    (self : alloc.borrow.Cow B Clause0_Owned) : Result B :=
  match self with
  | alloc.borrow.Cow.Borrowed b => ok b
  | alloc.borrow.Cow.Owned o => ToOwnedInst.coreborrowBorrowInst.borrow o

/-- [alloc::str::{str}::to_ascii_uppercase]:
    Source: '/rustc/library/alloc/src/str.rs', lines 872:4-872:46
    Name pattern: [alloc::str::{str}::to_ascii_uppercase]
    Visibility: public

**Model:** the `String` of the bytes with `a`–`z` mapped to `A`–`Z` (`ExtModel.asciiUppercase`;
lines 872–877: `self.as_bytes().to_ascii_uppercase()`, then `String::from_utf8_unchecked`).
`fail undef` if the bytes are not UTF-8, which no Rust `&str` is (the `Str` convention; the
mapping keeps UTF-8 validity in both directions). The copy has the length of an existing slice,
so it never hits the capacity-overflow panic. -/
@[rust_fun "alloc::str::{str}::to_ascii_uppercase"]
def alloc.str.Str.to_ascii_uppercase (self : Str) : Result String :=
  match ExtModel.strOfBytes? (self.val.map ExtModel.asciiUppercase) with
  | some s => ok s
  | none => fail undef

/-- [alloc::string::{alloc::string::String}::as_str]:
    Source: '/rustc/library/alloc/src/string.rs', lines 1081:4-1081:38
    Name pattern: [alloc::string::{alloc::string::String}::as_str]
    Visibility: public

**Model:** the UTF-8 bytes of the string (`str::from_utf8_unchecked(self.vec.as_slice())`, lines
1081–1085), defined as the model of `String::as_bytes`, which returns the same bytes:
`fail maximumSizeExceeded` only for a Lean `String` longer than `Usize.max` bytes, which no Rust
`String` is. -/
@[rust_fun "alloc::string::{alloc::string::String}::as_str"]
def alloc.string.String.as_str (self : String) : Result Str :=
  alloc.string.String.as_bytes self

/-- [alloc::vec::{alloc::vec::Vec<T>}::pop]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 2927:4-2927:38
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::pop]
    Visibility: public

**Model:** `None` and the vector unchanged if it is empty; otherwise its last element and the
vector without it (lines 2927–2938). The allocator parameter `A` is not used. -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::pop"]
def alloc.vec.Vec.pop {T : Type} (_A : Type) (self : alloc.vec.Vec T) :
    Result ((Option T) × (alloc.vec.Vec T)) :=
  if h : self.val = [] then ok (none, self)
  else
    ok (some (self.val.getLast h), alloc.vec.Vec.from self.val.dropLast (by
      have := alloc.vec.Vec.property self
      rw [List.length_dropLast]
      omega))

/-- [serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::new]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/map.rs', lines 51:4-51:24
    Name pattern: [serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::new]
    Visibility: public

**Model:** the empty map (`Map { map: MapImpl::default() }`, lines 51–55: an empty
`BTreeMap`, which does not allocate). -/
@[rust_fun
  "serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::new"]
def serde_json.map.MapStringValue.new :
    Result (serde_json.map.Map String serde_json.value.Value) :=
  ok { entries := [] }

/-- [serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::insert]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/map.rs', lines 137:4-137:66
    Name pattern: [serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::insert]
    Visibility: public

**Model:** the `BTreeMap` insertion into the entries sorted by key (`ExtModel.mapInsert`): if
an entry has key `k`, its value is replaced by `v` in place and the old value returned;
otherwise `(k, v)` is inserted at its position in the key order and `None` returned
(`self.map.insert(k, v)`, lines 137–139, `BTreeMap::insert`, `alloc/src/collections/btree/map.rs`:
"If the map did have this key present, the value is updated, and the old value is returned. The
key is not updated"). Keys are compared as Rust compares `String`s (`Ord for String`, the
lexicographic order of the UTF-8 bytes, `ExtModel.bytesLt`, whose equality is equality of the
strings). Not modelled: the node structure of the B-tree and allocation failure. -/
@[rust_fun
  "serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::insert"]
def serde_json.map.MapStringValue.insert
    (self : serde_json.map.Map String serde_json.value.Value) (k : String)
    (v : serde_json.value.Value) :
    Result ((Option serde_json.value.Value) ×
      (serde_json.map.Map String serde_json.value.Value)) :=
  let r := ExtModel.mapInsert k v self.entries
  ok (r.1, { entries := r.2 })

/-! ## `metadata_resolver.rs` address policy (N01, N03–N11, translation patch 05)

External functions reached by the targets N01 and N03–N11 of
`crates/rmcp/src/transport/auth/metadata_resolver.rs` and the helpers of translation patch 05
(human decisions 2026-11-25). Translation patch 05 adds the module `metadata_resolver::prim`,
whose five functions (`Source:` lines refer to the patched copy, patch 05 on top of patches
01–04) are opaque in the translation and modelled here, and makes the remaining code use only
standard-library functions and three functions of `url 2.5.9`, whose models follow. Every model
is a definition. The values a model cannot compute are the `opaque` constants
`ExtModel.urlParse`, `ExtModel.urlHost` and `ExtModel.urlHostStr` (the URL parser, of the
abstract type `url.Url`), `ExtModel.systemLookup` (the operating-system resolver, of the
abstract type `Lookup`) and `ExtModel.proxyEnvValues` (the proxy environment variables, an
opaque constant under the review rule of `ExtModel.nowMs`), which add no axiom. No law is stated
here: a statement that needs one, such as the agreement of `Url::host` and `Url::host_str`,
takes it as a hypothesis (human decision 2026-11-25). Every other model is exact and computable,
so it can be evaluated on small inputs (examples in `Proofs.External.MetadataResolver`).

Crates cited (pinned in `scripts/aeneas-translate.sh`, `PINNED_DEPS`): `url 2.5.9`. -/

namespace ExtModel

/-- **URL parsing** (opaque): `urlParse input` is the value of `url::Url::parse` on the string
with the UTF-8 bytes `input` (`url-2.5.9/src/lib.rs` lines 340–342: `Url::options().parse(input)`,
the WHATWG URL parser of `src/parser.rs`, with IDNA processing of domains by `idna`). Opaque
because the parser is not modelled (human decision 2026-11-25). The value given here only shows
that the type is inhabited; an `opaque` constant does not unfold to it. Compiled evaluation (the
compiled code of any definition that reaches it, run by Lean's evaluation command or an
executable) returns this placeholder, `Err(EmptyHost)` for every input, so evaluating anything
that reaches `urlParse`, or comparing it differentially with Rust, is meaningless (as for
`ExtModel.sha256`; no compiled replacement is attached). -/
opaque urlParse : List Std.U8 → core.result.Result url.Url url.parser.ParseError :=
  fun _ => core.result.Result.Err url.parser.ParseError.EmptyHost

/-- **Host of a URL** (opaque): `urlHost u` is the value of `url::Url::host` on `u`
(`url-2.5.9/src/lib.rs` lines 1200–1207: `None` for `HostInternal::None`, otherwise the domain
as the slice `host_start..host_end` of the serialization, or the parsed IPv4 or IPv6 address).
Opaque because `url.Url` is abstract. Placeholder for compiled evaluation: `None` (see
`urlParse`). Review rule (UTF-8 premise (ii)(b), translation patch 05; the full rule at
`ExtModel.IsUtf8`): a statement may assume, as a
premise, `ExtModel.IsUtf8 d.val` for the domain `d` of `urlHost u = some (url.host.Host.Domain d)`
(the Rust `&str` invariant: `Url::host` returns a `Host<&str>`); no axiom states it, and a
statement that needs it names this premise in this form. -/
opaque urlHost : url.Url → Option (url.host.Host Str) :=
  fun _ => none

/-- **Host string of a URL** (opaque): `urlHostStr u` is the value of `url::Url::host_str` on `u`
(`url-2.5.9/src/lib.rs` lines 1161–1167: the slice `host_start..host_end` of the serialization if
the URL has a host, otherwise `None`; an IPv6 host keeps its brackets). Opaque because `url.Url`
is abstract; its relation to `urlHost` is not stated (a statement that needs it takes it as a
hypothesis). Placeholder for compiled evaluation: `None` (see `urlParse`). Review rule (UTF-8
premise (ii)(b), as at `urlHost`): a statement may assume, as a premise, `ExtModel.IsUtf8 h.val` for
`urlHostStr u = some h` (`Url::host_str` returns an `Option<&str>`); no axiom states it. -/
opaque urlHostStr : url.Url → Option Str :=
  fun _ => none

/-- **The operating-system resolver** (opaque): the value `Lookup(Arc::new(SystemResolver))`
that `metadata_resolver::prim::system_lookup` returns (`SystemResolver` resolves a name with
`tokio::task::spawn_blocking(move || (host.as_str(), 0).to_socket_addrs())`, the blocking
`std::net::ToSocketAddrs` lookup on a blocking thread; `metadata_resolver.rs` lines 78–89 at
upstream `7caec76`). Opaque because `Lookup` is abstract (`Rmcp.TypesExternal`): the
translated code only stores it; the async `resolve` that calls it is not translated. Unlike
`nowMs` this is one fixed value in Rust as well (a unit struct behind a new `Arc`; the pointer
identity of the `Arc` is not modelled, as for `alloc.rcs.arc.Arc`), so no review rule applies.
Noncomputable: `Lookup` is only known to be nonempty, so there is no placeholder to compile. -/
noncomputable opaque systemLookup : transport.auth.metadata_resolver.Lookup

/-- **Proxy environment reading** (opaque): the value of
`metadata_resolver::prim::proxy_env_values`, the values of the proxy environment variables
`HTTP_PROXY`, `http_proxy`, `HTTPS_PROXY`, `https_proxy`, `ALL_PROXY`, `all_proxy` that are set
and Unicode, in this order (`PROXY_ENV_VARS.iter().filter_map(|var| std::env::var(var).ok())`,
collected). A single constant cannot model that two readings differ (the environment can change
between them), and it makes `MetadataAddressResolver::new` (N03), the only function that calls
`proxy_env_values`, pure. Review rule (human decision 2026-11-25: the rule of `nowMs` extended to
the environment; `formal/docs/TRUSTED_BASE.md`, "Review rules"): no statement has a premise or
conclusion about the value of `proxyEnvValues` or relates two readings; a statement may name
`proxyEnvValues`, `…prim.proxy_env_values` or `…MetadataAddressResolver.new` only to say that
`new` passes the values read to `with_proxy_hosts`, so that it holds for every value of the
environment, besides the model's own spec theorem `prim.proxy_env_values_spec`
(`result = proxyEnvValues`; human decision 2026-11-25). Human decision 2026-11-26: a statement
may also state a fact about `MetadataAddressResolver::new` that does not depend on the proxy
environment, such as that the fields of the result not set from the proxy values (`base_ip`,
`base_classes`, `lookup`) equal those of `with_base_url u` with the lookup `systemLookup`, proved
from the body for every value of `proxyEnvValues`; nothing is assumed about `proxyEnvValues`
itself beyond its own spec.
Human decision 2026-11-26 (spec round 1, finding P1; an extension of this rule): for `new u = ok r`,
and with no premise on the value of `ExtModel.proxyEnvValues`, a statement may also conclude (1)
that `r.unfiltered_hosts` (as bytes) equals `ExtModel.proxyEnvValues.val.filterMap (fun p =>
Defs.MetadataResolver.proxyHost (Defs.utf8Bytes p))` (`Defs.MetadataResolver.proxyHost` is defined
in `formal/proofs/Proofs/Defs/MetadataResolver.lean`), naming `proxyEnvValues` only as the values
`new` reads and passes to `with_proxy_hosts`; (2) the invariant that every unfiltered host of
`new`'s result is a normalized host; (3) production security theorems about resolvers built by `new`
(e.g. a filtered host's returned addresses are Public for a non-localhost domain base). Still no
premise on, and no other statement about, the value of `proxyEnvValues`.
Human decision 2026-11-26 (spec round 3, R1): for `new u = ok r`, statements of the form `host ∈
r.unfiltered_hosts ↔ Defs.utf8Bytes host ∈ ExtModel.proxyEnvValues.val.filterMap
(Defs.MetadataResolver.proxyHost ∘ Defs.utf8Bytes)` and premises `host ∉ r.unfiltered_hosts` in
production theorems count as restatements of items (1) and (3).
Human decision 2026-11-26 (spec sign-off, T1): premises of the form `Defs.utf8Bytes host ∈
ExtModel.proxyEnvValues.val.filterMap (Defs.MetadataResolver.proxyHost ∘ Defs.utf8Bytes)` (the host
is a configured proxy host; used by
`MetadataAddressResolver.allowed_addresses_eq_ok_some_of_new_eq_ok_of_mem_proxyHosts`) also count as
restatements of P1.
The value given here (no variable set) only shows that the type is
inhabited; an
`opaque` constant does not unfold to it, and compiled evaluation returns it, not the
environment. -/
opaque proxyEnvValues : alloc.vec.Vec String :=
  alloc.vec.Vec.new String

/-- The bytes of `l` without its trailing `.` bytes (46): `str::trim_end_matches('.')` on the
bytes (`'.'` is ASCII, and in UTF-8 the byte 46 occurs only as `'.'`). -/
def dropTrailingDots (l : List Std.U8) : List Std.U8 :=
  (l.reverse.dropWhile (fun b => decide (b.val = 46))).reverse

/-- A slice without its trailing dots fits in a slice. -/
theorem length_dropTrailingDots_le_max (s : Slice Std.U8) :
    (dropTrailingDots s.val).length ≤ Usize.max := by
  have hs := s.property
  have hd := (List.dropWhile_sublist (l := s.val.reverse) (fun b => decide (b.val = 46))).length_le
  rw [dropTrailingDots, List.length_reverse]
  rw [List.length_reverse] at hd
  omega

/-- `u8::to_ascii_lowercase`: `A`–`Z` (65–90) to `a`–`z`, every other byte unchanged
(`core/src/num/mod.rs` lines 717–720, `u8::to_ascii_lowercase`: `*self | (self.is_ascii_uppercase()
as u8 * ASCII_CASE_MASK)`, with `ASCII_CASE_MASK = 0b0010_0000`, line 591; for `A`–`Z` bit 5 is
clear, so the `|` adds 32). -/
def asciiLowercase (b : Std.U8) : Std.U8 :=
  if 65 ≤ b.val ∧ b.val ≤ 90 then byte (b.val + 32) else b

end ExtModel

/-- [core::net::ip_addr::{impl core::cmp::PartialEq<core::net::ip_addr::IpAddr> for core::net::ip_addr::IpAddr}::eq]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 29:26-29:35
    Name pattern: [core::net::ip_addr::{core::cmp::PartialEq<core::net::ip_addr::IpAddr, core::net::ip_addr::IpAddr>}::eq]
    Visibility: public

**Model:** the derived equality of `enum IpAddr { V4(Ipv4Addr), V6(Ipv6Addr) }` (`ip_addr.rs`
lines 29–37: `#[derive(PartialEq)]`): equal variants with equal addresses. `Ipv4Addr` equality is
the derived equality of its octets (lines 71–76), `Ipv6Addr` equality that of its sixteen
octets (lines 165–170), which holds exactly when the eight segments of the model are equal (the
segments are a bijective image of the octets, `Rmcp.TypesExternal`). -/
@[rust_fun
  "core::net::ip_addr::{core::cmp::PartialEq<core::net::ip_addr::IpAddr, core::net::ip_addr::IpAddr>}::eq"]
def core.net.ip_addr.IpAddr.Insts.CoreCmpPartialEqIpAddr.eq (self : core.net.ip_addr.IpAddr)
    (other : core.net.ip_addr.IpAddr) : Result Bool :=
  match self, other with
  | core.net.ip_addr.IpAddr.V4 a, core.net.ip_addr.IpAddr.V4 b =>
    ok (decide (a.addrOctets.val = b.addrOctets.val))
  | core.net.ip_addr.IpAddr.V6 a, core.net.ip_addr.IpAddr.V6 b =>
    ok (decide (a.addrSegments.val = b.addrSegments.val))
  | core.net.ip_addr.IpAddr.V4 _, core.net.ip_addr.IpAddr.V6 _ => ok false
  | core.net.ip_addr.IpAddr.V6 _, core.net.ip_addr.IpAddr.V4 _ => ok false

/-- [core::net::ip_addr::IpAddr::V4]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 33:4-33:6
    Name pattern: [core::net::ip_addr::IpAddr::V4]

**Model:** the variant constructor `IpAddr::V4` used as a function (line 33), which builds the
value and never fails. -/
@[rust_fun "core::net::ip_addr::IpAddr::V4"]
def core.net.ip_addr.IpAddr.V4.constructor (a : core.net.ip_addr.Ipv4Addr) :
    Result core.net.ip_addr.IpAddr :=
  ok (core.net.ip_addr.IpAddr.V4 a)

/-- [core::net::ip_addr::IpAddr::{impl core::ops::function::FnOnce<(core::net::ip_addr::Ipv4Addr,), core::net::ip_addr::IpAddr> for core::net::ip_addr::IpAddr::V4}::call_once]:
    Source: '/rustc/library/core/src/net/ip_addr.rs', lines 33:4-33:6
    Name pattern: [core::net::ip_addr::IpAddr::{core::ops::function::FnOnce<@, (core::net::ip_addr::Ipv4Addr), core::net::ip_addr::IpAddr>}::call_once]

**Model:** calls the function item on the argument (the compiler-provided `FnOnce` impl of a
function item; here the item is the constructor `IpAddr::V4`, passed by `Option::map_or` in
`AddressClass::of`). Signature: the template that Aeneas generates prints the first parameter
without parentheses, `Ipv4Addr → Result IpAddr → Ipv4Addr → Result IpAddr`, which does not
match the use in `Rmcp.Funs` (`FnOnce (Ipv4Addr → Result IpAddr) Ipv4Addr IpAddr`, whose
`call_once` takes the function first); the definition has the type of that use. -/
@[rust_fun
  "core::net::ip_addr::IpAddr::{core::ops::function::FnOnce<@, (core::net::ip_addr::Ipv4Addr), core::net::ip_addr::IpAddr>}::call_once"]
def P.Insts.CoreOpsFunctionFnOnceTupleIpv4AddrIpAddr.call_once
    (f : core.net.ip_addr.Ipv4Addr → Result core.net.ip_addr.IpAddr)
    (a : core.net.ip_addr.Ipv4Addr) : Result core.net.ip_addr.IpAddr :=
  f a

/-- [core::net::socket_addr::{core::net::socket_addr::SocketAddr}::ip]:
    Source: '/rustc/library/core/src/net/socket_addr.rs', lines 193:4-193:36
    Name pattern: [core::net::socket_addr::{core::net::socket_addr::SocketAddr}::ip]
    Visibility: public

**Model:** the IP address of either variant (lines 193–198: `SocketAddr::V4(ref a) =>
IpAddr::V4(*a.ip())`, `SocketAddr::V6(ref a) => IpAddr::V6(*a.ip())`; `ip()` returns the field
`ip`, lines 394–396 and 492–494). -/
@[rust_fun "core::net::socket_addr::{core::net::socket_addr::SocketAddr}::ip"]
def core.net.socket_addr.SocketAddr.ip (self : core.net.socket_addr.SocketAddr) :
    Result core.net.ip_addr.IpAddr :=
  match self with
  | core.net.socket_addr.SocketAddr.V4 a => ok (core.net.ip_addr.IpAddr.V4 a.addrIp)
  | core.net.socket_addr.SocketAddr.V6 a => ok (core.net.ip_addr.IpAddr.V6 a.addrIp)

/-- [core::option::{core::option::Option<T>}::map_or]:
    Source: '/rustc/library/core/src/option.rs', lines 1224:4-1227:28
    Name pattern: [core::option::{core::option::Option<@T>}::map_or]
    Visibility: public

**Model:** `Some(t) ↦ f(t)` through the `FnOnce` instance (its failure propagates), `None ↦
default` (lines 1224–1233). -/
@[rust_fun "core::option::{core::option::Option<@T>}::map_or"]
def core.option.Option.map_or {T : Type} {U : Type} {F : Type}
    (opsfunctionFnOnceFTupleTUInst : core.ops.function.FnOnce F T U) (self : Option T)
    (default : U) (f : F) : Result U :=
  match self with
  | some t => opsfunctionFnOnceFTupleTUInst.call_once f t
  | none => ok default

/-- [alloc::str::{str}::to_ascii_lowercase]:
    Source: '/rustc/library/alloc/src/str.rs', lines 905:4-905:46
    Name pattern: [alloc::str::{str}::to_ascii_lowercase]
    Visibility: public

**Model:** the `String` of the bytes with `A`–`Z` mapped to `a`–`z` (`ExtModel.asciiLowercase`;
lines 905–910: `self.as_bytes().to_ascii_lowercase()`, `alloc/src/slice.rs` lines 678–680, then
`String::from_utf8_unchecked`). `fail undef` if the bytes are not UTF-8, which no Rust `&str` is
(the `Str` convention; the mapping keeps UTF-8 validity in both directions). The copy has the
length of an existing slice, so it never hits the capacity-overflow panic (as
`to_ascii_uppercase`). -/
@[rust_fun "alloc::str::{str}::to_ascii_lowercase"]
def alloc.str.Str.to_ascii_lowercase (self : Str) : Result String :=
  match ExtModel.strOfBytes? (self.val.map ExtModel.asciiLowercase) with
  | some s => ok s
  | none => fail undef

/-- [alloc::string::{impl core::cmp::PartialEq<&'_0 str> for alloc::string::String}::eq]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2790:12-2790:46 (expanded at lines
    2814:0-2814:25)
    Name pattern: [alloc::string::{core::cmp::PartialEq<alloc::string::String, &'0 str>}::eq]
    Visibility: public

**Model:** byte equality of the string's UTF-8 bytes and `other`
(`PartialEq::eq(&self[..], &other[..])`, lines 2790–2792, generated by `impl_eq! { String, &str
}`, line 2814: `str` equality of the two byte sequences), for every `Str`; as the model of
`String == str` (`alloc.string.String.Insts.CoreCmpPartialEqStr.eq`). -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::string::String, &'0 str>}::eq"]
def alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq (self : String) (other : Str) :
    Result Bool :=
  ok (decide (ExtModel.utf8 self = other.val))

/-- [alloc::rcs::arc::{impl core::convert::From<alloc::vec::Vec<T>> for alloc::rcs::arc::Arc<[T]>}::from]:
    Source: '/rustc/library/alloc/src/rcs/arc.rs', lines 4211:4-4211:40
    Name pattern: [alloc::rcs::arc::{core::convert::From<alloc::rcs::arc::Arc<[@T]>, alloc::vec::Vec<@T>>}::from]
    Visibility: public

**Model:** an `Arc` holding the vector's elements as a slice (lines 4211–4225: allocate an
`ArcInner<[T]>` for `len` elements, move the elements, free the vector's buffer). The allocator
instance is not used (only `Global` occurs). Never panics within the size convention (module
docstring): `Layout::array::<T>(len)` (line 2464) succeeds for the length of an existing `Vec`,
and adding the two reference counts to the layout (`arcinner_layout_for_value_layout`, lines
410–420, "capacity overflow") overflows only for a buffer within 16 bytes of `isize::MAX`, which
is at least `2^61` bytes. Allocation failure is not modelled (memory convention). -/
@[rust_fun
  "alloc::rcs::arc::{core::convert::From<alloc::rcs::arc::Arc<[@T]>, alloc::vec::Vec<@T>>}::from"]
def alloc.rcs.arc.ArcSlice.Insts.CoreConvertFromVec.from {T : Type} {A : Type}
    (_coreallocAllocatorNightlyInst : core.alloc.AllocatorNightly A) (v : alloc.vec.Vec T) :
    Result (alloc.rcs.arc.Arc (Slice T)) :=
  ok { data := alloc.vec.Vec.deref v }

/-- [url::{url::Url}::parse]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/url-2.5.9/src/lib.rs', lines 340:4-340:64
    Name pattern: [url::{url::Url}::parse]
    Visibility: public

**Model:** `ok (urlParse input)`, an opaque value (`Self::options().parse(input)`, lines
340–342; human decision 2026-11-25: `url::Url` is opaque and the parser is not modelled, no
axiom). Stated assumption (part of the trusted base, not established): `Url::parse` returns
(`Ok` or `Err`) and does not panic; the crate documents no panic. -/
@[rust_fun "url::{url::Url}::parse"]
def url.Url.parse (input : Str) :
    Result (core.result.Result url.Url url.parser.ParseError) :=
  ok (ExtModel.urlParse input.val)

/-- [url::{url::Url}::host_str]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/url-2.5.9/src/lib.rs', lines 1161:4-1161:42

**Model:** `ok (urlHostStr self)`, an opaque value (lines 1161–1167: a slice of the
serialization or `None`; the slice is in bounds for every `Url` the parser builds, so the
function does not panic). -/
@[rust_fun "url::{url::Url}::host_str"]
def url.Url.host_str (self : url.Url) : Result (Option Str) :=
  ok (ExtModel.urlHostStr self)

/-- [url::{url::Url}::host]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/url-2.5.9/src/lib.rs', lines 1200:4-1200:44

**Model:** `ok (urlHost self)`, an opaque value (lines 1200–1207: `None`, the domain slice of the
serialization, or the parsed IPv4 or IPv6 address; no panic, as for `host_str`). -/
@[rust_fun "url::{url::Url}::host"]
def url.Url.host (self : url.Url) : Result (Option (url.host.Host Str)) :=
  ok (ExtModel.urlHost self)

/-- [rmcp::transport::auth::metadata_resolver::prim::proxy_env_values]:
    Source: 'crates/rmcp/src/transport/auth/metadata_resolver.rs', lines 280:4-285:5

**Model:** `ok proxyEnvValues`, an opaque constant (`PROXY_ENV_VARS.iter().filter_map(|var|
std::env::var(var).ok()).collect()`: `std::env::var` returns `Err` for an unset or non-Unicode
variable and does not panic for these six fixed names, `std/src/env.rs` lines 230–238; collecting
at most six `String`s cannot overflow). Review rule at `ExtModel.proxyEnvValues` (human decisions
2026-11-25 and 2026-11-26: facts about `MetadataAddressResolver::new` that do not depend on the
proxy environment may be stated, proved from its body; 2026-11-26, spec round 1, finding P1: also
`new`'s unfiltered hosts as `filterMap` of `proxyHost` over the values read, their
normalization, and security theorems about resolvers built by `new`, with no premise on the
value of `proxyEnvValues`). -/
def transport.auth.metadata_resolver.prim.proxy_env_values : Result (alloc.vec.Vec String) :=
  ok ExtModel.proxyEnvValues

/-- [rmcp::transport::auth::metadata_resolver::prim::system_lookup]:
    Source: 'crates/rmcp/src/transport/auth/metadata_resolver.rs', lines 275:4-277:5

**Model:** `ok systemLookup`, an opaque value (`super::Lookup(std::sync::Arc::new(
super::SystemResolver))`; allocation failure is not modelled). -/
noncomputable def transport.auth.metadata_resolver.prim.system_lookup :
    Result transport.auth.metadata_resolver.Lookup :=
  ok ExtModel.systemLookup

/-- [rmcp::transport::auth::metadata_resolver::prim::contains]:
    Source: 'crates/rmcp/src/transport/auth/metadata_resolver.rs', lines 270:4-272:5

**Model:** whether the bytes of `pat` occur contiguously in the bytes of `s` (`s.contains(pat)`
with a `&str` pattern: `core/src/str/mod.rs` lines 1402–1404, `pat.is_contained_in(self)`, and
`core/src/str/pattern.rs` lines 1034–1062, `impl Pattern for &str`: `true` for an empty pattern,
otherwise a byte search, `memchr`, `simd_contains` or `StrSearcher`, or byte equality if the
pattern is not shorter than the haystack). Defined on every `Str`. -/
def transport.auth.metadata_resolver.prim.contains (s : Str) (pat : Str) : Result Bool :=
  ok (decide (pat.val <:+: s.val))

/-- [rmcp::transport::auth::metadata_resolver::prim::trim_end_dots]:
    Source: 'crates/rmcp/src/transport/auth/metadata_resolver.rs', lines 262:4-264:5

**Model:** the bytes of `s` without its trailing `.` bytes (`ExtModel.dropTrailingDots`;
`s.trim_end_matches('.')`: `core/src/str/mod.rs` lines 2659–2670, the prefix up to the end of
the last char that the `CharSearcher` for `'.'` rejects from the back, `core/src/str/pattern.rs`
lines 377–385; `'.'` is the single byte 46, which in UTF-8 occurs only as that char). Defined on
every `Str`. -/
def transport.auth.metadata_resolver.prim.trim_end_dots (s : Str) : Result Str :=
  ok (Slice.from (ExtModel.dropTrailingDots s.val) (ExtModel.length_dropTrailingDots_le_max s))

/-- [rmcp::transport::auth::metadata_resolver::prim::ends_with]:
    Source: 'crates/rmcp/src/transport/auth/metadata_resolver.rs', lines 266:4-268:5

**Model:** whether the bytes of `suffix` are a suffix of the bytes of `s` (`s.ends_with(suffix)`
with a `&str` pattern: `core/src/str/mod.rs` lines 1465–1470, `pat.is_suffix_of(self)`, and
`core/src/str/pattern.rs` lines 1077–1082: `haystack.as_bytes().ends_with(self.as_bytes())`).
Defined on every `Str`. -/
def transport.auth.metadata_resolver.prim.ends_with (s : Str) (suffix : Str) : Result Bool :=
  ok (decide (suffix.val <:+ s.val))

/-! ## `auth.rs` OAuth metadata URL and issuer checks (A04–A10, translation patch 06)

External functions reached by the targets A04 `is_http_url`, A05 `is_disallowed_metadata_host`,
A06 `is_allowed_metadata_url`, A07 `resolve_resource_metadata_url`, A08
`check_authorization_response_issuer`, A09 `check_authorization_metadata_issuer` and A10
`check_resource_metadata_resource` of `crates/rmcp/src/transport/auth.rs` and their helpers
(human decisions 2026-11-26 and 2026-11-27, AD1–AD8). Translation patch 06 adds the private
module `auth::prim`, whose ten functions (`Source:` lines refer to the patched copy, patch 06 on top of patches
01–05) are opaque in the translation and modelled here: five `str` wrappers, the `url` rewriting
of an issuer and four `tracing` events. The remaining code calls `Option::zip`,
`str::eq_ignore_ascii_case` and seven functions of the opaque type `url::Url` of `url 2.5.9`.
Human decision AD4 (2026-11-26) fixes which values are opaque: the URL components
`ExtModel.urlScheme`, `ExtModel.urlPath`, `ExtModel.urlFragment`, `ExtModel.urlPort` and
`ExtModel.urlSerialization`, the URL resolution `ExtModel.urlJoin` and the rewritten issuer
`ExtModel.issuerUrl`; they add no axiom. Every other model is an exact definition:
`Url::port_or_known_default` over `urlPort` and `urlScheme` with the default-port table of the
`url` crate (`ExtModel.defaultPort`), `Url` equality over `urlSerialization`, `Url::clone` the
identity, `prim::trim` over the Unicode `White_Space` code points (`ExtModel.trimWhitespace`), and
the other `str` wrappers on the bytes. No law relating the opaque values (for example that
`urlScheme` and `urlSerialization` agree, or that `urlPort` is never the default port of the
scheme) is stated; a statement that needs one takes it as a hypothesis (as for patch 05, human
decision 2026-11-25).
Stated exceptions (the same three in the header of patch 06, the section docstring of
FunsExternal.lean and the module docstring of Proofs.External.Auth): (1) AD7: the `issuer_url`
setters can panic for a discovery URL longer than `u32::MAX` bytes; the model returns `ok`. (2) AD8:
the `debug_assert!` of `Url::join` (url-2.5.9 `src/parser.rs` line 1304) can panic for a `file:`
base whose last path segment is a normalized Windows drive letter; the model returns `ok`. (3)
The `tracing` side effect of the four log functions is not modelled; they return `()`. Details in the
docstrings of `transport.auth.prim.issuer_url` and `url.Url.join`, and in
`formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external models".

Crates cited (pinned in `scripts/aeneas-translate.sh`, `PINNED_DEPS`): `url 2.5.9`. -/

namespace ExtModel

/-- **Scheme of a URL** (opaque, human decision AD4 2026-11-26): `urlScheme u` is the value of
`url::Url::scheme` on `u` (`url-2.5.9/src/lib.rs` lines 902–904: `self.slice(..self.scheme_end)`,
the serialization before the first `:`, lowercase ASCII for every URL the parser builds). Opaque
because `url.Url` is abstract. Placeholder for compiled evaluation: the empty string (see
`urlParse`). -/
opaque urlScheme : url.Url → Str :=
  fun _ => Slice.new Std.U8

/-- **Path of a URL** (opaque, human decision AD4 2026-11-26): `urlPath u` is the value of
`url::Url::path` on `u` (`url-2.5.9/src/lib.rs` lines 1390–1397: the serialization from
`path_start` up to the query or fragment, or to the end). Opaque because `url.Url` is abstract.
Placeholder for compiled evaluation: the empty string (see `urlParse`). -/
opaque urlPath : url.Url → Str :=
  fun _ => Slice.new Std.U8

/-- **Fragment of a URL** (opaque, human decision AD4 2026-11-26): `urlFragment u` is the value of
`url::Url::fragment` on `u` (`url-2.5.9/src/lib.rs` lines 1544–1549: `None` without a fragment,
otherwise the serialization after the `#`; the `debug_assert!` of line 1546 holds for every URL
the parser builds). Opaque because `url.Url` is abstract. Placeholder for compiled evaluation:
`None` (see `urlParse`). -/
opaque urlFragment : url.Url → Option Str :=
  fun _ => none

/-- **Explicit port of a URL** (opaque, human decision AD4 2026-11-26): `urlPort u` is the field
`port` of `u`, the value of `url::Url::port` (`url-2.5.9/src/lib.rs` lines 1268–1270:
`self.port`; the field, line 245, is `None` when the URL has no port or the port is the default
port of a special scheme, which the parser drops). Opaque because `url.Url` is abstract.
Placeholder for compiled evaluation: `None` (see `urlParse`). -/
opaque urlPort : url.Url → Option Std.U16 :=
  fun _ => none

/-- **Serialization of a URL** (opaque, human decision AD4 2026-11-26): `urlSerialization u` is
the field `serialization : String` of `u` (`url-2.5.9/src/lib.rs` line 237), which `Url::as_str`
(lines 652–654) and `Display` (lines 2794–2799) return and on which `PartialEq` compares (lines
2830–2836). Opaque because `url.Url` is abstract; its relation to `urlScheme`, `urlPath`,
`urlFragment`, `urlPort`, `urlHost` and `urlHostStr` (all slices or parts of it) is not stated.
Placeholder for compiled evaluation: the empty string (see `urlParse`). -/
opaque urlSerialization : url.Url → String :=
  fun _ => ""

/-- **URL resolution** (opaque, human decision AD4 2026-11-26): `urlJoin base input` is the value
of `url::Url::join` on the base URL `base` and the string with the UTF-8 bytes `input`
(`url-2.5.9/src/lib.rs` lines 470–472: `Self::options().base_url(Some(self)).parse(input)`, the
WHATWG parser of `src/parser.rs` relative to `base`). Opaque because the parser is not modelled
(as `urlParse`). Placeholder for compiled evaluation: `Err(EmptyHost)` for every input (see
`urlParse`). -/
opaque urlJoin : url.Url → List Std.U8 → core.result.Result url.Url url.parser.ParseError :=
  fun _ _ => core.result.Result.Err url.parser.ParseError.EmptyHost

/-- **Issuer of a discovery URL** (opaque, human decision AD4 2026-11-26): `issuerUrl u path` is
the value of `auth::prim::issuer_url` on the URL `u` and the string with the UTF-8 bytes `path`
(`crates/rmcp/src/transport/auth.rs` lines 4567–4577 of the patched copy: a clone of `u` with
`set_query(None)`, `set_fragment(None)` and `set_path("")` if `path` is empty, otherwise
`set_path(&format!("/{path}"))`, then `to_string()`, the new serialization; `url-2.5.9/src/lib.rs`
`set_query`, `set_fragment`, `set_path`, which re-serialize through the parser). Opaque because
the `url` setters are not modelled. Placeholder for compiled evaluation: the empty string (see
`urlParse`). -/
opaque issuerUrl : url.Url → List Std.U8 → String :=
  fun _ _ => ""

/-- The default port of a URL scheme known to the `url` crate, `None` for any other scheme
(`url-2.5.9/src/parser.rs` lines 185–192, `default_port`: `"http" | "ws" => Some(80)`,
`"https" | "wss" => Some(443)`, `"ftp" => Some(21)`, `_ => None`; a `match` on `&str` compares
the bytes). -/
def defaultPort (scheme : List Std.U8) : Option Std.U16 :=
  if scheme = utf8 "http" ∨ scheme = utf8 "ws" then some 80#u16
  else if scheme = utf8 "https" ∨ scheme = utf8 "wss" then some 443#u16
  else if scheme = utf8 "ftp" then some 21#u16
  else none

/-- The Unicode code points with the property `White_Space` (Unicode 18.0.0, the version of the
pinned `core`, `core/src/unicode/unicode_data.rs` line 150), the chars for which
`char::is_whitespace` is `true` (`core/src/char/methods.rs` lines 1086–1092: `' '` and
`'\x09'..='\x0d'`, `false` for the rest of `'\0'..='\u{84}'`, otherwise
`unicode::White_Space(c)`, which is `core/src/unicode/unicode_data.rs` lines 923–946: the bits of
`WHITESPACE_MAP` give U+0085 and U+00A0 in page 0 and U+2000–U+200A, U+2028, U+2029, U+202F,
U+205F in page 0x20, plus U+1680 and U+3000): U+0009–U+000D, U+0020, U+0085, U+00A0, U+1680,
U+2000–U+200A, U+2028, U+2029, U+202F, U+205F, U+3000 (25 code points). -/
def whitespaceCodePoints : List Nat :=
  [0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x20, 0x85, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004,
    0x2005, 0x2006, 0x2007, 0x2008, 0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000]

/-- The UTF-8 encodings of `whitespaceCodePoints`, in the same order (one byte below U+0080, two
bytes `0xC2 x` below U+0800, three bytes `0xE1`/`0xE2`/`0xE3 x y` for the rest;
`Proofs.External.Auth.whitespaceUtf8_eq` proves that each is `utf8` of the one-char string). -/
def whitespaceUtf8 : List (List Std.U8) :=
  [[0x09#u8], [0x0A#u8], [0x0B#u8], [0x0C#u8], [0x0D#u8], [0x20#u8],
    [0xC2#u8, 0x85#u8], [0xC2#u8, 0xA0#u8], [0xE1#u8, 0x9A#u8, 0x80#u8],
    [0xE2#u8, 0x80#u8, 0x80#u8], [0xE2#u8, 0x80#u8, 0x81#u8], [0xE2#u8, 0x80#u8, 0x82#u8],
    [0xE2#u8, 0x80#u8, 0x83#u8], [0xE2#u8, 0x80#u8, 0x84#u8], [0xE2#u8, 0x80#u8, 0x85#u8],
    [0xE2#u8, 0x80#u8, 0x86#u8], [0xE2#u8, 0x80#u8, 0x87#u8], [0xE2#u8, 0x80#u8, 0x88#u8],
    [0xE2#u8, 0x80#u8, 0x89#u8], [0xE2#u8, 0x80#u8, 0x8A#u8], [0xE2#u8, 0x80#u8, 0xA8#u8],
    [0xE2#u8, 0x80#u8, 0xA9#u8], [0xE2#u8, 0x80#u8, 0xAF#u8], [0xE2#u8, 0x81#u8, 0x9F#u8],
    [0xE3#u8, 0x80#u8, 0x80#u8]]

/-- The length of the first of the byte strings `encs` that is a prefix of `l`, `0` if none
is. -/
def matchedPrefixLength (encs : List (List Std.U8)) (l : List Std.U8) : Nat :=
  match encs.find? (fun w => w.isPrefixOf l) with
  | some w => w.length
  | none => 0

/-- `l` without the longest run of leading byte strings of `encs` (taken greedily, the first
match of `encs` each time), with at most `n` steps. Each step drops at least one byte or stops,
so `n = l.length` steps remove the whole run. -/
def dropEncodedPrefixes (encs : List (List Std.U8)) : Nat → List Std.U8 → List Std.U8
  | 0, l => l
  | n + 1, l =>
    match matchedPrefixLength encs l with
    | 0 => l
    | k + 1 => dropEncodedPrefixes encs n (l.drop (k + 1))

/-- `str::trim` on the bytes `l`: `l` without its leading and its trailing UTF-8-encoded
`White_Space` chars (`whitespaceUtf8`). The leading run is dropped from the front, then the
trailing run of the rest from the back (the reversed encodings matched against the reversed
bytes). On a valid UTF-8 `l` (every Rust `&str`) this is exactly the char-level trim: at a char
boundary the bytes of `l` begin with the encoding of a char `c` exactly when the char there is
`c` (UTF-8 is prefix-free), and they end with it exactly when the last char is `c` (the encoding
begins with a lead byte and continues with continuation bytes only). -/
def trimWhitespace (l : List Std.U8) : List Std.U8 :=
  let front := dropEncodedPrefixes whitespaceUtf8 l.length l
  (dropEncodedPrefixes (whitespaceUtf8.map List.reverse) front.length front.reverse).reverse

/-- `dropEncodedPrefixes` returns a list no longer than its input. -/
theorem length_dropEncodedPrefixes_le (encs : List (List Std.U8)) :
    ∀ (n : Nat) (l : List Std.U8), (dropEncodedPrefixes encs n l).length ≤ l.length
  | 0, l => le_refl _
  | n + 1, l => by
    unfold dropEncodedPrefixes
    split
    · exact le_refl _
    · exact le_trans (length_dropEncodedPrefixes_le encs n _) (by rw [List.length_drop]; omega)

/-- `trimWhitespace` returns a list no longer than its input. -/
theorem length_trimWhitespace_le (l : List Std.U8) : (trimWhitespace l).length ≤ l.length := by
  unfold trimWhitespace
  simp only [List.length_reverse]
  refine le_trans (length_dropEncodedPrefixes_le _ _ _) ?_
  rw [List.length_reverse]
  exact length_dropEncodedPrefixes_le _ _ _

/-- A trimmed slice fits in a slice. -/
theorem length_trimWhitespace_le_max (s : Slice Std.U8) :
    (trimWhitespace s.val).length ≤ Usize.max :=
  le_trans (length_trimWhitespace_le s.val) s.property

/-- A slice without its leading `/` bytes fits in a slice. -/
theorem length_dropWhile_le_max (s : Slice Std.U8) (p : Std.U8 → Bool) :
    (s.val.dropWhile p).length ≤ Usize.max :=
  le_trans (List.dropWhile_sublist p).length_le s.property

end ExtModel

/-- [core::option::{core::option::Option<T>}::zip]:
    Source: '/rustc/library/core/src/option.rs', lines 1983:4-1986:28
    Name pattern: [core::option::{core::option::Option<@T>}::zip]
    Visibility: public

**Model:** `Some((a, b))` if both are `Some`, otherwise `None` (lines 1983–1992:
`match (self, other) { (Some(a), Some(b)) => Some((a, b)), _ => None }`). -/
@[rust_fun "core::option::{core::option::Option<@T>}::zip"]
def core.option.Option.zip {T : Type} {U : Type} (self : Option T) (other : Option U) :
    Result (Option (T × U)) :=
  match self, other with
  | some a, some b => ok (some (a, b))
  | _, _ => ok none

/-- [core::str::{str}::eq_ignore_ascii_case]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 2875:4-2875:65
    Name pattern: [core::str::{str}::eq_ignore_ascii_case]
    Visibility: public

**Model:** whether the bytes are equal after mapping `A`–`Z` to `a`–`z`
(`ExtModel.asciiLowercase`; lines 2875–2877:
`self.as_bytes().eq_ignore_ascii_case(other.as_bytes())`, `core/src/slice/ascii.rs` lines
66–87: `false` for different lengths; otherwise, on `x86_64` with `sse2` and on `aarch64` with
`neon` (the `cfg` of lines 71–74; the translated target `x86_64-unknown-linux-gnu` has `sse2`
in its baseline, and an `aarch64` test host has `neon`) and for at least 16 bytes, the chunked
path `eq_ignore_ascii_case_chunks::<16>`, lines 125–171, and in every other case the simple loop
`eq_ignore_ascii_case_simple`, lines 92–109; both compare pairs with `u8::eq_ignore_ascii_case`,
`core/src/num/mod.rs` lines 744–746: `self.to_ascii_lowercase() == other.to_ascii_lowercase()`). The
model covers both paths: the simple loop returns `true` exactly when every pair of bytes at the same
index is equal after lowercasing; the chunked path compares every full 16-byte chunk pairwise (lines
145–152) and then, if bytes remain, the last 16 bytes of both slices (lines 162–168:
`last_chunk::<16>` is `Some`, both lengths being at least 16, the same condition as its
`debug_assert!` at line 158), so it too compares every index of the equal-length slices (some twice)
with the same per-byte test and returns `true` exactly when all of them are equal. Equal mapped
lists have equal lengths, so the length test is part of the list equality. Defined on every `Str`.
-/
@[rust_fun "core::str::{str}::eq_ignore_ascii_case"]
def core.str.Str.eq_ignore_ascii_case (self : Str) (other : Str) : Result Bool :=
  ok (decide (self.val.map ExtModel.asciiLowercase = other.val.map ExtModel.asciiLowercase))

/-- [url::{impl core::clone::Clone for url::Url}::clone]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/url-2.5.9/src/lib.rs', lines 226:9-226:14
    Name pattern: [url::{core::clone::Clone<url::Url>}::clone]
    Visibility: public

**Model:** `ok self` (line 226: `#[derive(Clone)]` on `struct Url`, lines 227–249: clones the
`serialization` string and copies the other fields, so the clone equals the original in every
component; `url.Url` is abstract, so the model value is the same value). Allocation failure is
not modelled (memory convention). -/
@[rust_fun "url::{core::clone::Clone<url::Url>}::clone"]
def url.Url.Insts.CoreCloneClone.clone (self : url.Url) : Result url.Url :=
  ok self

/-- [url::{url::Url}::join]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/url-2.5.9/src/lib.rs', lines 470:4-470:70
    Name pattern: [url::{url::Url}::join]
    Visibility: public

**Model:** `ok (urlJoin self input.val)`, an opaque value (lines 470–472; human decision AD4
2026-11-26). Stated assumption (part of the trusted base, not established; as for `Url::parse`):
`Url::join` returns (`Ok` or `Err`) and does not panic. What the source shows: the parser
converts every offset it stores with `to_u32(..)?` (`src/parser.rs` lines 1752–1758, used at
lines 427, 476, 522, 837, 844, 885, 896, 909, 926, 942, 1515, 1528 and 1630), so a component
that starts beyond `u32::MAX` bytes gives `Err(ParseError::Overflow)`, not a panic (the total
length is not checked: the last component may end beyond `u32::MAX`). Its explicit panic sites
in `src/parser.rs` are internal invariants that the assumption covers: `unwrap` at lines 554,
905, 941, 1053 and 1405, `assert!` at lines 1465 and 1485, `panic!` at line 1525, and the
`debug_assert!`s at lines 404, 445, 509, 710, 754, 1620 and 1626, active in the translated
configuration; slicing and indexing, and the callees in `src/host.rs` and the `idna` crate, are
covered by the same general assumption.

**Stated exception (human decision AD8, 2026-11-27):** the `debug_assert!` at `src/parser.rs`
line 1304 (`self.serialization.as_bytes()[segment_start - 1] == b'/'`, in the double-dot arm of
`parse_path`), active in the translated configuration, is not an invariant: for a `file:` base
whose last path segment is a normalized Windows drive letter (`pop_path`, lines 1403–1415, does
not pop it), joined with an input whose first segment is `..` or a percent-encoded form of it
(`%2e%2e`, `.%2e`, ...), `Url::join` can panic there; for example
`Url::parse("file://h/x/C:").unwrap().join("..")` and `.join("%2e%2e")` panic (reproduced
2026-11-27 with url 2.5.9 in a debug build; a release build, without debug assertions, returns
`Ok(file://h/x/C:)`). The condition is a superset description, not an exact one: for example
`Url::parse("file:///C:").unwrap().join("..")` does not panic (it returns `Ok(file:///C:/)`). A reviewer's fuzzing found 595 such panics, all with a `file:` base, all at
line 1304, none for another scheme. Rust panics and the model returns `ok`; statements about A07
assume that the base URL's scheme is `http` or `https` (AD8). -/
@[rust_fun "url::{url::Url}::join"]
def url.Url.join (self : url.Url) (input : Str) :
    Result (core.result.Result url.Url url.parser.ParseError) :=
  ok (ExtModel.urlJoin self input.val)

/-- [url::{url::Url}::scheme]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/url-2.5.9/src/lib.rs', lines 902:4-902:32
    Name pattern: [url::{url::Url}::scheme]
    Visibility: public

**Model:** `ok (urlScheme self)`, an opaque value (lines 902–904: a slice of the serialization,
in bounds for every `Url` the parser builds, so the function does not panic). -/
@[rust_fun "url::{url::Url}::scheme"]
def url.Url.scheme (self : url.Url) : Result Str :=
  ok (ExtModel.urlScheme self)

/-- [url::{url::Url}::port_or_known_default]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/url-2.5.9/src/lib.rs', lines 1300:4-1300:54
    Name pattern: [url::{url::Url}::port_or_known_default]
    Visibility: public

**Model:** the explicit port `urlPort self` if there is one, otherwise the default port of the
scheme `urlScheme self` (`ExtModel.defaultPort`) (lines 1300–1302:
`self.port.or_else(|| parser::default_port(self.scheme()))`; `parser::default_port`,
`src/parser.rs` lines 185–192). Exact over the opaque values `urlPort` and `urlScheme` (human
decision AD4 2026-11-26); never panics. -/
@[rust_fun "url::{url::Url}::port_or_known_default"]
def url.Url.port_or_known_default (self : url.Url) : Result (Option Std.U16) :=
  match ExtModel.urlPort self with
  | some p => ok (some p)
  | none => ok (ExtModel.defaultPort (ExtModel.urlScheme self).val)

/-- [url::{url::Url}::path]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/url-2.5.9/src/lib.rs', lines 1390:4-1390:30
    Name pattern: [url::{url::Url}::path]
    Visibility: public

**Model:** `ok (urlPath self)`, an opaque value (lines 1390–1397: a slice of the serialization,
in bounds for every `Url` the parser builds, so the function does not panic). -/
@[rust_fun "url::{url::Url}::path"]
def url.Url.path (self : url.Url) : Result Str :=
  ok (ExtModel.urlPath self)

/-- [url::{url::Url}::fragment]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/url-2.5.9/src/lib.rs', lines 1544:4-1544:42
    Name pattern: [url::{url::Url}::fragment]
    Visibility: public

**Model:** `ok (urlFragment self)`, an opaque value (lines 1544–1549: `None` or the slice of the
serialization after `#`; the `debug_assert!` at line 1546, active in the translated
configuration, holds for every `Url` the parser builds, so the function does not panic). -/
@[rust_fun "url::{url::Url}::fragment"]
def url.Url.fragment (self : url.Url) : Result (Option Str) :=
  ok (ExtModel.urlFragment self)

/-- [url::{impl core::cmp::PartialEq<url::Url> for url::Url}::eq]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/url-2.5.9/src/lib.rs', lines 2833:4-2833:38
    Name pattern: [url::{core::cmp::PartialEq<url::Url, url::Url>}::eq]
    Visibility: public

**Model:** equality of the serializations `urlSerialization` (lines 2830–2836: "URLs compare like
their serialization", `self.serialization == other.serialization`, `String` equality, i.e. equality
of the bytes). Exact over the opaque value `urlSerialization` (human decision AD4 2026-11-26). -/
@[rust_fun "url::{core::cmp::PartialEq<url::Url, url::Url>}::eq"]
def url.Url.Insts.CoreCmpPartialEqUrl.eq (self : url.Url) (other : url.Url) : Result Bool :=
  ok (decide (ExtModel.urlSerialization self = ExtModel.urlSerialization other))

/-- [rmcp::transport::auth::prim::trim]:
    Source: 'crates/rmcp/src/transport/auth.rs', lines 4545:4-4547:5

**Model:** the bytes of `s` without leading and trailing `White_Space` chars
(`ExtModel.trimWhitespace`; `s.trim()`: `core/src/str/mod.rs` lines 2206–2208,
`self.trim_matches(char::is_whitespace)`, lines 2397–2414: the slice from the start of the first
char the searcher rejects (`next_reject`, `core/src/str/pattern.rs` lines 295–303) to the end of
the last one (`next_reject_back`, lines 377–385), empty if every char matches; the searcher of a
`char` predicate, lines 949–980 and 990–995, forwards (`searcher_methods!`, lines 822–855) to
`MultiCharEqSearcher`, lines 731–768, which decodes the chars; `char::is_whitespace`,
`core/src/char/methods.rs` lines 1086–1092, and the code points at
`ExtModel.whitespaceCodePoints`). Defined on every `Str`; it equals the char-level trim on valid
UTF-8 (every Rust `&str`; see `ExtModel.trimWhitespace`). -/
def transport.auth.prim.trim (s : Str) : Result Str :=
  ok (Slice.from (ExtModel.trimWhitespace s.val) (ExtModel.length_trimWhitespace_le_max s))

/-- [rmcp::transport::auth::prim::starts_with]:
    Source: 'crates/rmcp/src/transport/auth.rs', lines 4549:4-4551:5

**Model:** whether the bytes of `pre` are a prefix of the bytes of `s` (`s.starts_with(prefix)`
with a `&str` pattern: `core/src/str/mod.rs` lines 1440–1442, `pat.is_prefix_of(self)`, and
`core/src/str/pattern.rs` lines 1030–1032: `haystack.as_bytes().starts_with(self.as_bytes())`).
Defined on every `Str`. -/
def transport.auth.prim.starts_with (s : Str) (pre : Str) : Result Bool :=
  ok (decide (pre.val <+: s.val))

/-- [rmcp::transport::auth::prim::strip_suffix]:
    Source: 'crates/rmcp/src/transport/auth.rs', lines 4553:4-4555:5

**Model:** `Some` of all but the last `suffix.len()` bytes if the bytes of `suffix` are a suffix
of the bytes of `s`, otherwise `None` (`s.strip_suffix(suffix)` with a `&str` pattern:
`core/src/str/mod.rs` lines 2506–2511, `suffix.strip_suffix_of(self)`, and
`core/src/str/pattern.rs` lines 1077–1097: `is_suffix_of`, i.e.
`haystack.as_bytes().ends_with(self.as_bytes())`, then `haystack[..haystack.len() - self.len()]`).
Defined on every `Str`. -/
def transport.auth.prim.strip_suffix (s : Str) (suffix : Str) : Result (Option Str) :=
  if suffix.val <:+ s.val then
    ok (some (Slice.from (s.val.take (s.val.length - suffix.val.length))
      (ExtModel.length_take_le_max s _)))
  else ok none

/-- [rmcp::transport::auth::prim::strip_dir_prefix]:
    Source: 'crates/rmcp/src/transport/auth.rs', lines 4558:4-4560:5

**Model:** `Some` of the bytes after the first `pre.len() + 1` if `s` starts with the bytes of
`pre` followed by `/` (47), otherwise `None` (`path.strip_prefix(&format!("{prefix}/"))`:
`format!` builds the `String` of the bytes of `prefix` and `/` (`str`'s `Display` writes the
bytes); `strip_prefix` with the pattern `&String`, `core/src/str/mod.rs` lines 2478–2480,
`prefix.strip_prefix_of(self)`, which the `Pattern` impl for `&String`,
`alloc/src/string.rs` lines 2741–2761, forwards to the `&str` pattern (`self[..]`, lines
2759–2761), `core/src/str/pattern.rs` lines 1066–1073 and 1030–1032: `is_prefix_of`, i.e.
`haystack.as_bytes().starts_with(self.as_bytes())`, then `haystack[self.len()..]`).
The `String` of `pre.len() + 1` bytes exceeds `isize::MAX` only for a prefix of `isize::MAX`
bytes, outside the size convention (module docstring). Defined on every `Str`. -/
def transport.auth.prim.strip_dir_prefix (path : Str) (pre : Str) : Result (Option Str) :=
  if pre.val ++ [47#u8] <+: path.val then
    ok (some (Slice.from (path.val.drop (pre.val.length + 1))
      (ExtModel.length_drop_le_max path _)))
  else ok none

/-- [rmcp::transport::auth::prim::trim_start_slashes]:
    Source: 'crates/rmcp/src/transport/auth.rs', lines 4562:4-4564:5

**Model:** the bytes of `s` without its leading `/` bytes (47) (`s.trim_start_matches('/')`:
`core/src/str/mod.rs` lines 2444–2451, the suffix from the start of the first char that the
`CharSearcher` for `'/'` rejects, `core/src/str/pattern.rs` lines 295–303 and 448–524, the whole
`s` consumed if there is none; `'/'` is the single byte 47, which in UTF-8 occurs only as that
char). Defined on every `Str`. -/
def transport.auth.prim.trim_start_slashes (s : Str) : Result Str :=
  ok (Slice.from (s.val.dropWhile (fun b => decide (b.val = 47)))
    (ExtModel.length_dropWhile_le_max s _))

/-- [rmcp::transport::auth::prim::issuer_url]:
    Source: 'crates/rmcp/src/transport/auth.rs', lines 4567:4-4577:5

**Model:** `ok (issuerUrl discovery_url issuer_path.val)`, an opaque value (human decision AD4
2026-11-26; the body at `ExtModel.issuerUrl`).

Panics (`url-2.5.9/src/lib.rs`). The setters store lengths with
`to_u32(self.serialization.len()).unwrap()` (`to_u32`, `src/parser.rs` lines 1752–1758), which
panics above `u32::MAX` bytes. With `None`, `set_query` (lines 1636–1666) and `set_fragment`
(lines 1581–1596) only truncate: their unwraps at lines 1646 and 1589 are on the `Some`
branches, and the one at line 1610 (`restore_already_parsed_fragment`, lines 1607–1614, which
puts back the fragment `set_query` took off) converts the length truncated at the old query or
fragment start, a `u32`. `set_path` (lines 1766–1789) converts at line 1768 the length `L` of
the URL without query and fragment, and `restore_after_path` (lines 1803–1816) at line 1804 the
length with the new path. Line 1804 cannot panic when line 1768 did not: in each branch of
`expected_issuer_for_authorization_metadata_url` the new path is `""` or `/` followed by a
substring of the old path `discovery_url.path()` that lacks the well-known segment
(`/.well-known/oauth-authorization-server/`, 40 bytes, or `/.well-known/openid-configuration`,
33 bytes, with or without the `/` after it); the setter's parser writes the bytes of a serialized
path back unchanged (they are already percent-encoded, and `%` is not encoded again), only
removes dot segments, and adds at most two bytes (`%2F` for the leading `/` of an opaque path,
line 1775, or the `/` of an empty special path), so the new length is below `L`. Line 1768
panics exactly when `L > u32::MAX`. With a query or a fragment, `L` is at most its start offset,
a `u32`. Without them, `L` is the whole length (minus the trailing spaces of an opaque path,
lines 386–410, which a URL parsed without query and fragment does not have), and `Url::parse`
and `Url::join` accept such URLs longer than `u32::MAX` bytes, since they check only the start
offsets of the components (see `url.Url.join`). For such a discovery URL `issuer_url` panics at
line 1768.

**Stated exception (human decision AD7):** for a discovery URL with neither query nor fragment
whose serialization is longer than `u32::MAX` bytes (4 GiB, inside the size convention), Rust
panics and the model returns `ok`; a statement that A09 does not fail holds in Rust only for
discovery URLs of at most `u32::MAX` bytes or with a query or fragment, and A09 statements take a
premise bounding the URL (AD7). The other panic sites cannot fire: the
`debug_assert!`s at lines 1584, 1600 and 1641 (active in the translated configuration;
`byte_at`, lines 2770–2772, reads `#` at the stored fragment start and `?` at the stored query
start) and the `assert!` at line 1609 (`take_fragment`, lines 1598–1605, has just cleared the
fragment start) hold for every `Url` the parser and the setters build; the `adjust` closure of
`restore_after_path` is not called (query and fragment starts are both `None` by then); the
path parser that `set_path` runs is covered by the stated assumption of `url.Url.join` (its AD8
exception at `src/parser.rs` line 1304 is not known to be reachable here: the new path is `/`
followed by a substring of a serialized path; a scratch fuzz run on 2026-11-27, url 2.5.9 debug
build, of this setter sequence on `file:` URLs built from drive letters and dot segments, about
2.9 million paths, found no panic).
`to_string` writes the serialization (`Display`, lines 2794–2799). Allocation failure is not
modelled (memory convention). -/
def transport.auth.prim.issuer_url (discovery_url : url.Url) (issuer_path : Str) :
    Result String :=
  ok (ExtModel.issuerUrl discovery_url issuer_path.val)

/-- [rmcp::transport::auth::prim::debug_empty_resource_metadata]:
    Source: 'crates/rmcp/src/transport/auth.rs', lines 4579:4-4581:5

**Model:** `ok ()`. Stated exception: the side effect, a `tracing` event at level `DEBUG` with
target `rmcp::transport::auth` (`debug!(target: …, …)`; it reaches the subscriber only if the
level and target are enabled), is not modelled; the function returns `()` and the event does not
change any value of the translated code. A subscriber that panics or blocks is not modelled. -/
def transport.auth.prim.debug_empty_resource_metadata : Result Unit :=
  ok ()

/-- [rmcp::transport::auth::prim::debug_unparsable_resource_metadata]:
    Source: 'crates/rmcp/src/transport/auth.rs', lines 4583:4-4588:5

**Model:** `ok ()`. Stated exception: the side effect, a `tracing` event at level `DEBUG` with
target `rmcp::transport::auth` whose message formats `value` and `error` (`ParseError`'s
`Display`), is not modelled, as at `debug_empty_resource_metadata`. -/
def transport.auth.prim.debug_unparsable_resource_metadata (_value : Str)
    (_error : url.parser.ParseError) : Result Unit :=
  ok ()

/-- [rmcp::transport::auth::prim::warn_downgraded_resource_metadata]:
    Source: 'crates/rmcp/src/transport/auth.rs', lines 4590:4-4595:5

**Model:** `ok ()`. Stated exception: the side effect, a `tracing` event at level `WARN` with
target `rmcp::transport::auth` whose message formats both URLs (`Url`'s `Display`, the
serialization), is not modelled, as at `debug_empty_resource_metadata`. -/
def transport.auth.prim.warn_downgraded_resource_metadata (_url : url.Url) (_base_url : url.Url) :
    Result Unit :=
  ok ()

/-- [rmcp::transport::auth::prim::warn_disallowed_resource_metadata]:
    Source: 'crates/rmcp/src/transport/auth.rs', lines 4597:4-4602:5

**Model:** `ok ()`. Stated exception: the side effect, a `tracing` event at level `WARN` with
target `rmcp::transport::auth` whose message formats both URLs, is not modelled, as at
`debug_empty_resource_metadata`. -/
def transport.auth.prim.warn_disallowed_resource_metadata (_url : url.Url) (_base_url : url.Url) :
    Result Unit :=
  ok ()

/-! ## `mcp_headers.rs` header-value encoding (G01–G04, translation patch 07)

External functions reached by the targets G01 `requires_base64`, G02 `is_tchar`, G03
`encode_header_value` and G04 `decode_header_value` of
`crates/rmcp/src/transport/common/mcp_headers.rs` (SEP-2243 header values; human decisions GD1
and GD2, 2026-11-27). Translation patch 07 adds the private module `mcp_headers::prim`, whose
eight functions (`Source:` lines refer to the patched copy, patch 07 on top of patches 01–06) are
opaque in the translation and modelled here, each the original expression: the control/non-ASCII
test, four `str` pattern wrappers, the `format!` of the sentinel and the `base64` engine
`BASE64_STANDARD` (encode and decode). The remaining code calls `char::is_ascii_alphanumeric`,
`<[u8]>::last` and `Option<&u8>::copied` (models below), and functions modelled in earlier
sections (`str::is_empty`, `str::as_bytes`, `<[T]>::first`, `char::from(u8)`, `str::to_owned`,
`String::deref`, `String::from_utf8`, `Option`'s `?`).
Every model is an exact definition; there is no new `opaque` constant and no axiom (GD2).
Standard padded Base64 is modelled by renaming the alphabet of the reviewed URL-safe models
`ExtModel.b64` and `ExtModel.b64Decode` (which are unchanged): `ExtModel.b64StdPad` and
`ExtModel.b64StdPadDecode`; their laws (round trip, the decoder accepts exactly the padded
encodings, every encoded byte is visible ASCII) are theorems in `Proofs.External.Base64Std`.
The control/non-ASCII test is modelled on the bytes of every `Str`
(`ExtModel.isControlOrNonAsciiByte`); on valid UTF-8 (every Rust `&str`) it equals Rust's
char-level test (theorem `Proofs.External.Base64Std.any_isControlOrNonAsciiByte_utf8`).
Stated exceptions: none (beyond the conventions above: memory, `Str`, size).

Crates cited (pinned in `scripts/aeneas-translate.sh`, `PINNED_DEPS`): `base64 0.23.1`. -/

namespace ExtModel

/-- A byte below `0x20` or above `0x7E`: on the bytes of a `&str`, the test of
`mcp_headers::prim::has_control_or_non_ascii`. A char `c` with `(c as u32) < 0x20` is the one byte
`c as u8 < 0x20`; a char with `(c as u32) > 0x7E` is either `U+007F` (the byte `0x7F`) or a
non-ASCII char, all of whose UTF-8 bytes are at least `0x80`; and every byte of valid UTF-8 below
`0x20` or above `0x7E` belongs to such a char. -/
def isControlOrNonAsciiByte (b : Std.U8) : Bool := decide (b.val < 0x20 ∨ 0x7E < b.val)

/-- The standard-alphabet symbol for a URL-safe symbol: `-` (45) ↦ `+` (43), `_` (95) ↦ `/`
(47), every other byte unchanged (`base64-0.23.1` `src/alphabet.rs` lines 251–262: `STANDARD`
and `URL_SAFE` list the same 62 symbols for the values 0–61 and differ only in the symbols for 62
and 63). -/
def urlToStd (c : Std.U8) : Std.U8 :=
  if c.val = 45 then byte 43 else if c.val = 95 then byte 47 else c

/-- The inverse renaming, `+` (43) ↦ `-` (45), `/` (47) ↦ `_` (95), every other byte unchanged. -/
def stdToUrl (c : Std.U8) : Std.U8 :=
  if c.val = 43 then byte 45 else if c.val = 47 then byte 95 else c

/-- **Padded standard Base64** (RFC 4648 Section 4): the output of `base64-0.23.1`
`BASE64_STANDARD.encode` (`src/prelude.rs` line 19: `BASE64_STANDARD` is
`general_purpose::STANDARD`; `src/engine/general_purpose/mod.rs` line 436:
`STANDARD = GeneralPurpose::new(&alphabet::STANDARD, PAD)`; line 487 and lines 337–343:
`PAD = GeneralPurposeConfig::new()`, `encode_padding = true`). `Engine::encode`
(`src/engine/mod.rs` lines 148–164) writes the unpadded symbols with `encode_with_padding`
(`src/encode.rs`) and then `=` (61) up to a multiple of 4 (`add_padding`, `src/encode.rs` lines
136–146: `(4 - unpadded_len % 4) % 4` bytes). The unpadded symbols are those of the reviewed
URL-safe model `b64` (the same engine code with the alphabet `URL_SAFE`, `NO_PAD`), renamed to
the standard alphabet by `urlToStd`. -/
def b64StdPad (x : List Std.U8) : List Std.U8 :=
  (b64 x).map urlToStd ++ List.replicate ((4 - (b64 x).length % 4) % 4) (byte 61)

/-- The symbols before the padding: `s` without a final `==`, or else without a final `=`, or
else `s`. -/
def padBody (s : List Std.U8) : List Std.U8 :=
  if s.drop (s.length - 2) = [byte 61, byte 61] then s.take (s.length - 2)
  else if s.drop (s.length - 1) = [byte 61] then s.take (s.length - 1) else s

/-- **Strict padded standard Base64 decoding**, as `base64-0.23.1` `BASE64_STANDARD.decode`
(`Engine::decode`, `src/engine/mod.rs` lines 277–301; `decode_helper` and `complete_quads_len`,
`src/engine/general_purpose/decode.rs` lines 37–90 and 184–217; `decode_suffix`,
`src/engine/general_purpose/decode_suffix.rs` lines 13–170), with the error collapsed to `none`
(`.ok()`). `PAD` has `decode_padding_mode = RequireCanonical` and
`decode_allow_trailing_bits = false` (`src/engine/general_purpose/mod.rs` lines 341–342). The
decoder decodes every quad but the last as four symbols (`=` there is `InvalidByte`), and the
last 1–4 bytes in `decode_suffix`: `=` at index 0 or 1 of that group is `InvalidByte` (line 50),
a symbol after `=` is `InvalidByte` (line 73), fewer than 2 symbols is `InvalidLength` (line 97),
`(padding + symbols) % 4 ≠ 0` is `InvalidPadding` (`RequireCanonical`, line 105), and non-zero
unused low bits of the last symbol are `InvalidLastSymbol` (line 141). So the input must have a
length divisible by 4, end in no padding, `=` or `==` after at least two symbols of the last
quad, and otherwise contain only symbols of the standard alphabet with zero trailing bits. The
model: length divisible by 4; drop the padding (`padBody`); reject the URL-safe symbols `-` and
`_` (which `stdToUrl` would otherwise accept); rename to the URL-safe alphabet and decode with the
reviewed strict model `b64Decode` (which rejects any remaining `=`, any other foreign byte, a body
length `≡ 1 (mod 4)` and non-zero trailing bits). The theorem
`Proofs.External.Base64Std.b64StdPadDecode_eq_some_iff` shows that it accepts exactly the outputs
of `b64StdPad`. -/
def b64StdPadDecode (s : List Std.U8) : Option (List Std.U8) :=
  if s.length % 4 ≠ 0 then none
  else if (padBody s).any (fun c => c.val = 45 || c.val = 95) then none
  else b64Decode ((padBody s).map stdToUrl)

/-- `padBody` only removes bytes. -/
theorem length_padBody_le (s : List Std.U8) : (padBody s).length ≤ s.length := by
  unfold padBody; split_ifs <;> simp

/-- Decoding never produces more bytes than it reads (so the result fits in a `Vec`). -/
theorem b64StdPadDecode_length_le (s l : List Std.U8) (h : b64StdPadDecode s = some l) :
    l.length ≤ s.length := by
  unfold b64StdPadDecode at h
  split_ifs at h
  have := b64Decode_length_le _ _ h
  simp only [List.length_map] at this
  exact this.trans (length_padBody_le s)

/-- The buffer that `BASE64_STANDARD.decode` allocates for an input of `n` bytes: the
conservative estimate `(n / 4 + (n % 4 > 0)) * 3` (`GeneralPurposeEstimate::new`,
`base64-0.23.1/src/engine/general_purpose/decode.rs` lines 15–21). -/
def b64StdDecodedLenEstimate (n : Nat) : Nat := (n / 4 + (if n % 4 > 0 then 1 else 0)) * 3

end ExtModel

/-- [core::char::methods::{char}::is_ascii_alphanumeric]:
    Source: '/rustc/library/core/src/char/methods.rs', lines 2265:4-2265:53
    Name pattern: [core::char::methods::{char}::is_ascii_alphanumeric]
    Visibility: public

**Model:** whether the code point is in `'0'..='9'` (48–57), `'A'..='Z'` (65–90) or
`'a'..='z'` (97–122) (`matches!(*self, '0'..='9') | matches!(*self, 'A'..='Z') |
matches!(*self, 'a'..='z')`, lines 2265–2267). -/
@[rust_fun "core::char::methods::{char}::is_ascii_alphanumeric"]
def core.char.methods.Char.is_ascii_alphanumeric (self : Char) : Result Bool :=
  ok (decide ((48 ≤ self.toNat ∧ self.toNat ≤ 57) ∨ (65 ≤ self.toNat ∧ self.toNat ≤ 90) ∨
    (97 ≤ self.toNat ∧ self.toNat ≤ 122)))

/-- [core::slice::{[T]}::last]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 303:4-303:42
    Name pattern: [core::slice::{[@T]}::last]
    Visibility: public

**Model:** the last element, `None` for the empty slice
(`if let [.., last] = self { Some(last) } else { None }`, lines 303–305). -/
@[rust_fun "core::slice::{[@T]}::last"]
def core.slice.Slice.last {T : Type} (self : Slice T) : Result (Option T) :=
  ok self.val.getLast?

/-- [core::option::{core::option::Option<&'_0 T>}::copied]:
    Source: '/rustc/library/core/src/option.rs', lines 2135:4-2137:16
    Name pattern: [core::option::{core::option::Option<&'0 @T>}::copied]
    Visibility: public

**Model:** the same option (`match self { Some(&v) => Some(v), None => None }`, lines
2135–2145). A shared borrow `&T` is its value in the translation, so `Option<&T>` and
`Option<T>` are both `Option T` here; the model is the identity on it. Its Lean type thus merges
`Option<&T>` and `Option<T>`; the `formal/CONTRIBUTING.md` rule "No models on merged types"
targets models whose value depends on which Rust type is meant (such as `size_of`), and `copied`
is the identity on the value, so the merge is harmless (lead decision, review round 1). -/
@[rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
def core.option.OptionShared0T.copied {T : Type} (_markerCopyInst : core.marker.Copy T)
    (self : Option T) : Result (Option T) :=
  ok self

/-- [rmcp::transport::common::mcp_headers::prim::has_control_or_non_ascii]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 415:4-419:5

**Model:** whether some byte of `value` is below `0x20` or above `0x7E`
(`ExtModel.isControlOrNonAsciiByte`). Rust: `value.chars().any(|c| (c as u32) < 0x20 ||
(c as u32) > 0x7E)` (`str::chars`, `core/src/str/mod.rs` lines 1099–1101; `Chars::next`,
`core/src/str/iter.rs` lines 35–43, decodes one UTF-8 char; `Iterator::any`,
`core/src/iter/traits/iterator.rs` lines 2906–2919, stops at the first `true`; `c as u32` is the
code point). Defined on every `Str` (GD2); on valid UTF-8 (every Rust `&str`) it equals the
char-level test (`Proofs.External.Base64Std.any_isControlOrNonAsciiByte_utf8`). -/
def transport.common.mcp_headers.prim.has_control_or_non_ascii (value : Str) : Result Bool :=
  ok (value.val.any ExtModel.isControlOrNonAsciiByte)

/-- [rmcp::transport::common::mcp_headers::prim::starts_with]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 421:4-423:5

**Model:** whether the bytes of `pre` are a prefix of the bytes of `s` (`s.starts_with(prefix)`
with a `&str` pattern: `core/src/str/mod.rs` lines 1440–1442, `pat.is_prefix_of(self)`, and
`core/src/str/pattern.rs` lines 1030–1032: `haystack.as_bytes().starts_with(self.as_bytes())`).
Defined on every `Str`. -/
def transport.common.mcp_headers.prim.starts_with (s : Str) (pre : Str) : Result Bool :=
  ok (decide (pre.val <+: s.val))

/-- [rmcp::transport::common::mcp_headers::prim::ends_with]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 425:4-427:5

**Model:** whether the bytes of `suffix` are a suffix of the bytes of `s` (`s.ends_with(suffix)`
with a `&str` pattern: `core/src/str/mod.rs` lines 1465–1470, `pat.is_suffix_of(self)`, and
`core/src/str/pattern.rs` lines 1077–1082: `haystack.as_bytes().ends_with(self.as_bytes())`).
Defined on every `Str`. -/
def transport.common.mcp_headers.prim.ends_with (s : Str) (suffix : Str) : Result Bool :=
  ok (decide (suffix.val <:+ s.val))

/-- [rmcp::transport::common::mcp_headers::prim::strip_prefix]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 429:4-431:5

**Model:** `Some` of the bytes after `prefix` if the bytes of `prefix` are a prefix of the bytes
of `s`, otherwise `None` (`s.strip_prefix(prefix)` with a `&str` pattern: `core/src/str/mod.rs`
lines 2478–2480, `prefix.strip_prefix_of(self)`, and `core/src/str/pattern.rs` lines 1066–1073:
`is_prefix_of`, then `haystack[self.len()..]`). Defined on every `Str`. -/
def transport.common.mcp_headers.prim.strip_prefix (s : Str) (pre : Str) : Result (Option Str) :=
  if pre.val <+: s.val then
    ok (some (Slice.from (s.val.drop pre.val.length) (ExtModel.length_drop_le_max s _)))
  else ok none

/-- [rmcp::transport::common::mcp_headers::prim::strip_suffix]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 433:4-435:5

**Model:** `Some` of all but the last `suffix.len()` bytes if the bytes of `suffix` are a suffix
of the bytes of `s`, otherwise `None` (`s.strip_suffix(suffix)` with a `&str` pattern:
`core/src/str/mod.rs` lines 2506–2511, `suffix.strip_suffix_of(self)`, and
`core/src/str/pattern.rs` lines 1077–1097: `is_suffix_of`, then
`haystack[..haystack.len() - self.len()]`). Defined on every `Str`. -/
def transport.common.mcp_headers.prim.strip_suffix (s : Str) (suffix : Str) :
    Result (Option Str) :=
  if suffix.val <:+ s.val then
    ok (some (Slice.from (s.val.take (s.val.length - suffix.val.length))
      (ExtModel.length_take_le_max s _)))
  else ok none

/-- [rmcp::transport::common::mcp_headers::prim::wrap_sentinel]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 437:4-439:5

**Model:** the string `"=?base64?" ++ t ++ "?="` for the string `t` with the bytes of `encoded`
(`format!("{BASE64_HEADER_PREFIX}{encoded}{BASE64_HEADER_SUFFIX}")`; the constants are
`"=?base64?"` and `"?="`, `crates/rmcp/src/transport/common/http_header.rs` lines 13–14;
`format!`, `alloc/src/macros.rs` lines 113–119, is `alloc::fmt::format`, `alloc/src/fmt.rs`
lines 652–663, which writes the three `&str` pieces in order into a new `String` with
`write_str`, i.e. `push_str`). Subject to the `String` length limit (`ExtModel.growString`).
`fail undef` if `encoded` is not UTF-8, which no Rust `&str` is (convention `Str` above). -/
def transport.common.mcp_headers.prim.wrap_sentinel (encoded : Str) : Result String :=
  match ExtModel.strOfBytes? encoded.val with
  | some t => ExtModel.growString ("=?base64?" ++ t ++ "?=")
  | none => fail undef

/-- [rmcp::transport::common::mcp_headers::prim::base64_encode]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 441:4-443:5

**Model:** the padded standard Base64 symbols `ExtModel.b64StdPad` of the bytes of `value`
(ASCII, one `Char` per byte), as `BASE64_STANDARD.encode(value)` (`Engine::encode`,
`base64-0.23.1/src/engine/mod.rs` lines 148–164: a buffer of `encoded_len(len, true)` bytes,
`src/encode.rs` lines 101–129, filled by `encode_with_padding`, then
`String::from_utf8(buf).expect(..)`, which cannot fail on ASCII). `fail panic` if the result is
longer than `isize::MAX` bytes (`ExtModel.growString`): Rust then panics, either in the
`expect` of `encoded_len` (which is `None` only beyond `usize::MAX`) or in `vec![0; encoded_size]`
("capacity overflow", convention Memory above). Defined on every `Str` (it reads only the
bytes). -/
def transport.common.mcp_headers.prim.base64_encode (value : Str) : Result String :=
  ExtModel.growString
    (String.ofList ((ExtModel.b64StdPad value.val).map (fun b => Char.ofNat b.val)))

/-- [rmcp::transport::common::mcp_headers::prim::base64_decode]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 445:4-447:5

**Model:** `ExtModel.b64StdPadDecode` of the bytes of `value`, as
`BASE64_STANDARD.decode(value).ok()` (`Engine::decode`, `base64-0.23.1/src/engine/mod.rs` lines
277–301; the `unreachable!` on `OutputSliceTooSmall` cannot be reached, the buffer being the
conservative estimate). `fail panic` if that buffer, `ExtModel.b64StdDecodedLenEstimate` bytes
(`vec![0; estimate.decoded_len_estimate()]`, line 283, allocated before any byte is read), is
longer than `isize::MAX` bytes ("capacity overflow", convention Memory above): human decision
GD2 keeps this guard. Defined on every `Str` (it reads only the bytes). -/
def transport.common.mcp_headers.prim.base64_decode (value : Str) :
    Result (Option (alloc.vec.Vec Std.U8)) :=
  if ExtModel.maxStringBytes < ExtModel.b64StdDecodedLenEstimate value.val.length then fail panic
  else
    match h : ExtModel.b64StdPadDecode value.val with
    | none => ok none
    | some l => ok (some (alloc.vec.Vec.from l
        ((ExtModel.b64StdPadDecode_length_le _ _ h).trans value.property)))

/-! ## Elicitation schema builders (X01–X75, translation patch 08)

External functions reached by the targets X01–X75 of `crates/rmcp/src/model/elicitation_schema.rs`
(human decision XD1, 2026-11-28): the two `elicitation_schema::prim` wrappers of translation
patch 08 (opaque in the translation) and seven functions of `core` and `alloc` (`BTreeMap`'s
`default` and `insert`, `Ord`/`PartialOrd` of `String`, `Vec`'s `default`, `Debug for str`,
`slice::Iter::all`). No `opaque` constant, no axiom. Stated exceptions: `BTreeMap::insert`
assumes sorted entries with distinct keys and a total, consistent, non-failing `Ord` (true of
`Ord for String`, the only instance used); `<str as Debug>::fmt` is total, not exact. Laws and
spec theorems: `Proofs.External.ElicitationSchema`. -/

namespace ExtModel

/-- `BTreeMap::insert` on the entries of a map kept ascending by key: walking the entries in
order, compare `k` with each key through the `Ord` instance (`k.cmp(key)`, the orientation of
`find_key_index`, `alloc/src/collections/btree/search.rs` lines 225–242; failures propagate):
`Greater` continues, `Equal` replaces the value in place and returns the old one (the stored key
is kept: "the key is not updated"), `Less` inserts `(k, v)` before the entry and returns `none`;
after the last entry, append `(k, v)` and return `none`. On sorted entries and for a lawful `Ord`
this is the `BTreeMap` result; the B-tree compares `k` with fewer keys (one path through the
nodes), which gives the same result when `cmp` is a total order and does not fail. -/
def btreeInsert {K V : Type _} (ord : core.cmp.Ord K) (k : K) (v : V) :
    List (K × V) → Result (Option V × List (K × V))
  | [] => ok (none, [(k, v)])
  | (k', v') :: rest => do
    let c ← ord.cmp k k'
    match c with
    | .lt => ok (none, (k, v) :: (k', v') :: rest)
    | .eq => ok (some v', (k', v) :: rest)
    | .gt => do
      let (o, r) ← btreeInsert ord k v rest
      ok (o, (k', v') :: r)

/-- Rust's `Ord` of byte sequences (`Ord for [u8]`: lexicographic on unsigned bytes, a proper
prefix first), through `ExtModel.bytesLt`. -/
def bytesCmp (a b : List Std.U8) : Ordering :=
  if bytesLt a b then .lt else if a = b then .eq else .gt

end ExtModel

/-- [alloc::collections::btree::map::{impl core::default::Default for alloc::collections::btree::map::BTreeMap<K, V, alloc::alloc::Global>}::default]:
    Source: '/rustc/library/alloc/src/collections/btree/map.rs', lines 2620:4-2620:34
    Name pattern: [alloc::collections::btree::map::{core::default::Default<alloc::collections::btree::map::BTreeMap<@K, @V, alloc::alloc::Global>>}::default]
    Visibility: public

**Model:** the empty map (`BTreeMap::new()`, lines 2620–2622: no root, length 0, no
allocation). -/
@[rust_fun
  "alloc::collections::btree::map::{core::default::Default<alloc::collections::btree::map::BTreeMap<@K, @V, alloc::alloc::Global>>}::default"]
def alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default
    (K : Type _) (V : Type _) :
    Result (alloc.collections.btree.map.BTreeMap K V alloc.alloc.Global) :=
  ok { entries := [] }

/-- [alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<K, V, A>}::insert]:
    Source: '/rustc/library/alloc/src/collections/btree/map.rs', lines 1059:4-1061:15
    Name pattern: [alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::insert]
    Visibility: public

**Model:** `ExtModel.btreeInsert` with the map's `Ord` instance (lines 1059–1070: `entry(key)`,
then `Occupied` replaces the value and returns the old one, `Vacant` inserts and returns
`None`). Stated exceptions: the entries are assumed sorted with distinct keys (every map built by
these models from `default` is, for a lawful `Ord`), and `Ord::cmp` is assumed total,
consistent and non-failing (true of `Ord for String`, the only instance used); the allocator
clone instance and allocation failure are not modelled. -/
@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::insert"]
def alloc.collections.btree.map.BTreeMap.insert {K : Type _} {V : Type _} {A : Type _}
    (_coreallocAllocatorCloneInst : core.alloc.AllocatorClone A)
    (corecmpOrdInst : core.cmp.Ord K) (self : alloc.collections.btree.map.BTreeMap K V A)
    (k : K) (v : V) :
    Result ((Option V) × (alloc.collections.btree.map.BTreeMap K V A)) := do
  let (o, entries) ← ExtModel.btreeInsert corecmpOrdInst k v self.entries
  ok (o, { entries })

/-- [alloc::string::{impl core::cmp::Ord for alloc::string::String}::cmp]:
    Source: '/rustc/library/alloc/src/string.rs', lines 354:36-354:39
    Name pattern: [alloc::string::{core::cmp::Ord<alloc::string::String>}::cmp]
    Visibility: public

**Model:** the order of the UTF-8 bytes (`ExtModel.bytesCmp`): `#[derive(Ord)]` on
`String { vec: Vec<u8> }` (line 354) compares the byte vectors lexicographically. Never fails. -/
@[rust_fun "alloc::string::{core::cmp::Ord<alloc::string::String>}::cmp"]
def alloc.string.String.Insts.CoreCmpOrd.cmp (self : String) (other : String) :
    Result Ordering :=
  ok (ExtModel.bytesCmp (ExtModel.utf8 self) (ExtModel.utf8 other))

/-- [alloc::string::{impl core::cmp::PartialOrd<alloc::string::String> for alloc::string::String}::partial_cmp]:
    Source: '/rustc/library/alloc/src/string.rs', lines 354:20-354:30
    Name pattern: [alloc::string::{core::cmp::PartialOrd<alloc::string::String, alloc::string::String>}::partial_cmp]
    Visibility: public

**Model:** `Some` of the `Ord` result: `#[derive(PartialOrd)]` (line 354) compares the `Vec<u8>`
fields, and `PartialOrd for [u8]` is `Some(Ord::cmp)` (`u8` is totally ordered). -/
@[rust_fun
  "alloc::string::{core::cmp::PartialOrd<alloc::string::String, alloc::string::String>}::partial_cmp"]
def alloc.string.String.Insts.CoreCmpPartialOrdString.partial_cmp (self : String)
    (other : String) : Result (Option Ordering) :=
  ok (some (ExtModel.bytesCmp (ExtModel.utf8 self) (ExtModel.utf8 other)))

/-- [alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}::default]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4616:4-4616:26
    Name pattern: [alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default]
    Visibility: public

**Model:** the empty vector (`Vec::new()`, lines 4616–4618; no allocation). -/
@[rust_fun "alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default"]
def alloc.vec.Vec.Insts.CoreDefaultDefault.default (T : Type _) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)

/-- [core::fmt::{impl core::fmt::Debug for str}::fmt]:
    Source: '/rustc/library/core/src/fmt/mod.rs', lines 2918:4-2918:50
    Name pattern: [core::fmt::{core::fmt::Debug<str>}::fmt]
    Visibility: public

**Model (total, not exact; a stated exception, as `ParseIntError`'s `Debug`):** `Ok(())` and the
formatter unchanged; the quoted, escaped text written (lines 2918 ff.) is not modelled.
`core::fmt::Formatter` is opaque in the Aeneas library, so no exact model exists. It is reached
only through `Result::expect` in `ElicitationSchemaBuilder::build_unchecked` (X75), whose `Err`
path is `fail panic` whatever the formatter holds (`core.result.Result.expect` of the Aeneas
library): the panic message is not modelled. -/
@[rust_fun "core::fmt::{core::fmt::Debug<str>}::fmt"]
def Str.Insts.CoreFmtDebug.fmt (_self : Str) (f : core.fmt.Formatter) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), f)

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::all]:
    Source: '/rustc/library/core/src/slice/iter/macros.rs', lines 304:12-307:45
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::all]
    Visibility: public

**Model:** calls the closure (through its `FnMut` instance, whose failures propagate) on the
remaining elements in order, stops at the first `false`, and returns whether none was found and
the iterator advanced past every element it consumed (`ExtModel.sliceIterAll`). The Rust
function is the slice override of `Iterator::all` (lines 304–313, instantiated for `Iter` by
`iterator!`, `core/src/slice/iter.rs` lines 140–148): `while let Some(x) = self.next() { if
!f(x) { return false; } } true`. As the `any` model above. -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::all"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all {T : Type} {F : Type}
    (opsfunctionFnMutFTupleSharedATBoolInst : core.ops.function.FnMut F T Bool)
    (self : core.slice.iter.Iter T) (f : F) : Result (Bool × (core.slice.iter.Iter T)) := do
  let (b, n) ← ExtModel.sliceIterAll opsfunctionFnMutFTupleSharedATBoolInst
    (self.slice.val.drop self.i) f
  ok (b, { self with i := self.i + n })

/-- [rmcp::model::elicitation_schema::prim::titles_mismatch_message]:
    Source: 'crates/rmcp/src/model/elicitation_schema.rs', lines 1814:4-1819:5

**Model:** the `format!` of the original `EnumSchemaBuilder::enum_titles`: the literal text with
`expected` and `got` in decimal (`Display for usize`: the digits, no sign, no padding), which is
Lean's `toString` of a `Nat`. The result is shorter than 200 bytes, so no capacity panic. -/
def model.elicitation_schema.prim.titles_mismatch_message (expected : Std.Usize)
    (got : Std.Usize) : Result String :=
  ok ("Provided number of titles do not match number of values: expected " ++
    toString expected.val ++ ", but got " ++ toString got.val)

/-- [rmcp::model::elicitation_schema::prim::sorted_keys]:
    Source: 'crates/rmcp/src/model/elicitation_schema.rs', lines 1821:4-1825:5

**Model:** the keys of the entries, in the map's (ascending) order, collected into a `Vec`
(`properties.keys().cloned().collect()`: `Keys` iterates in key order, `Cloned` clones each
`String`, same bytes, and `Vec::from_iter` of this `TrustedLen` iterator reserves the exact
length: `Keys` is `TrustedLen`, `alloc/src/collections/btree/map.rs` line 2062, and so is
`Cloned` of it, `core/src/iter/adapters/cloned.rs` line 143); `fail panic` when `24 * len` bytes
exceed `isize::MAX` (`ExtModel.collectVec 24`; unreachable for a map that exists). Patch 08 (E7)
calls this before the validation of X74 `ElicitationSchemaBuilder::build`, so the translated X74
returns its validation `Err` only when `24 * properties.entries.length ≤ isize::MAX`
(`ExtModel.maxStringBytes`); a spec of that `Err` path states this premise. -/
def model.elicitation_schema.prim.sorted_keys
    (properties : alloc.collections.btree.map.BTreeMap String
      model.elicitation_schema.PrimitiveSchemaDefinition alloc.alloc.Global) :
    Result (alloc.vec.Vec String) :=
  ExtModel.collectVec 24 (properties.entries.map Prod.fst)

/-! ## `_meta` helpers (Y01–Y27 of `meta.rs`, translation patch 09, human decision YD1)

External functions reached by the `MetaObject`, `RequestMetaObject` and `NotificationMetaObject`
helpers of `crates/rmcp/src/model/meta.rs` (patched copy). `serde_json::Value` and
`serde_json::Number` are the enum mirrors of `Rmcp.TypesExternal`; `serde_json::Map` is the
sorted-entries model of patch 04. `Map::extend` is reached only through the wrapper
`prim::extend_map` (the generated `Iterator` instance of `serde_json::map::IntoIter` has fields
`all`/`any` that the Aeneas structure lacks). The serde (de)serializers of the six reserved
`_meta` values are one-line wrappers in the opaque module `meta::prim` (patch 09): exact models for
`ProgressToken`/`RequestId` (both `NumberOrString`), `ProtocolVersion` (decoding; encoding is
`as_str` in the patched code) and `LoggingLevel`; `ok` of an `opaque` outcome for the derived
(de)serializers of `Implementation` and `ClientCapabilities` (four constants), and one more
`opaque` constant for the integer of an integral float (`F64` is opaque, decision XD3).

Exceptions (also in `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external models"): a
stack overflow of a recursive traversal of a deeply nested array or object is not modelled (it
aborts the process): in
`NumberOrString::deserialize`, which first deserializes the whole `Value` it is given, and in the
derived (de)serializers of `ClientCapabilities`, whose `experimental` and `extensions` maps and
sampling `tools`/`context` objects hold arbitrary `JsonObject`s (`model/capabilities.rs` at
`7caec76`), i.e. in the opaque outcomes `decodeClientCapabilities` and
`encodeClientCapabilities` (`Implementation` holds strings and icons only); nor is a stack
overflow modelled when a deeply nested `Value` is dropped (`serde_json 1.0.157` has no iterative
`Drop` for `Value`): a value replaced by `Map::insert` or `prim::extend_map` in the setters and
the `extend` targets, or the copy that `NumberOrString::deserialize` consumes; likewise dropping
any value one of the listed traversals has just visited, e.g. the decoded `ClientCapabilities` in
`missing_required_keys` or the argument consumed by its encoder; the encoders of
`Implementation` and `ClientCapabilities` return `ok`, i.e. `serde_json::to_value` never fails on
these types (every map key is a `String`) and the `expect` never panics. What the four opaque
outcomes satisfy (e.g. the round trip `decode (encode x) = some x`) enters a statement only as an
explicit premise (review rule "serde outcomes"). Crates cited: `serde_json 1.0.157`,
`serde_core 1.0.230` (pinned); `rmcp` sources at `7caec76`. -/

namespace ExtModel

/-- **The integer of an integral float** (opaque, float rule XD3): `f64IntegralToI64 f` is
`integral_f64_to_i64(f)` of `crates/rmcp/src/model.rs` (lines 394–397): `Some(f as i64)` if
`f.fract() == 0.0 && f.abs() < 2^53`, else `None`. Opaque because `F64` is an opaque carrier; no
statement may say what it returns (the float rule). -/
opaque f64IntegralToI64 : F64 → Option Std.I64

/-- **Decoded `Implementation`** (opaque): `Implementation::deserialize(v).ok()` for the
`&Value` deserializer (`crates/rmcp/src/model.rs`, the derived `Deserialize` of `Implementation`,
`#[serde(rename_all = "camelCase")]`, with `Icon` and `IconTheme`; `serde_json` `value/de.rs`).
Opaque: the derived visitor code is neither translated (Aeneas errors, patch 09 header) nor
modelled. -/
opaque decodeImplementation : serde_json.value.Value → Option model.Implementation

/-- **Decoded `ClientCapabilities`** (opaque): `ClientCapabilities::deserialize(v).ok()` for the
`&Value` deserializer (`crates/rmcp/src/model/capabilities.rs`, the derived `Deserialize` of
`ClientCapabilities` and its capability structs). Opaque as `decodeImplementation`. Stated
exception: it recurses through the arbitrary `JsonObject`s of `experimental`, `extensions` and
sampling `tools`/`context`; a stack overflow on a deeply nested value is not modelled. -/
opaque decodeClientCapabilities :
    serde_json.value.Value → Option model.capabilities.ClientCapabilities

/-- **Encoded `Implementation`** (opaque): the `Ok` value of `serde_json::to_value(value)`
(`value/mod.rs` lines 1022–1027, the derived `Serialize` into the value `Serializer`). It always is
`Ok` for this type (string keys only, no fallible `Serialize`). The function after `:=` only
shows that the type is inhabited; `opaque` hides it from proofs, and compiled evaluation returns
`Value::Null`, so evaluating anything that reaches this constant is meaningless. -/
opaque encodeImplementation : model.Implementation → serde_json.value.Value :=
  fun _ => serde_json.value.Value.Null

/-- **Encoded `ClientCapabilities`** (opaque), as `encodeImplementation` (`ExperimentalCapabilities`
and `ExtensionCapabilities` are `BTreeMap<String, JsonObject>`: string keys only). Stated
exception: the serializer recurses through those `JsonObject`s and the sampling `tools`/`context`
objects; a stack overflow on a deeply nested value is not modelled. -/
opaque encodeClientCapabilities :
    model.capabilities.ClientCapabilities → serde_json.value.Value :=
  fun _ => serde_json.value.Value.Null

/-- `serde_json::Number::from(i: i64)` (`number.rs` lines 768–797, `impl_from_signed!`, without
`arbitrary_precision`): `N::NegInt(i)` for `i < 0`, otherwise `N::PosInt(i as u64)` (the same
bits). -/
def numberOfI64 (i : Std.I64) : serde_json.number.Number :=
  if i.val < 0 then .negInt i else .posInt ⟨i.bv⟩

/-- `NumberOrString::deserialize` on the `&Value` deserializer (`crates/rmcp/src/model.rs` lines
361–390). It first deserializes a `Value`, which for a `&Value` is a copy of it (`deserialize_any`,
`value/de.rs` lines 820–832, and the `ValueVisitor`, lines 36–90: `PosInt` by `visit_u64`,
`NegInt` by `visit_i64`, a float by `visit_f64`, a string by `visit_str`), then: for a number,
`as_i64` (`number.rs` lines 132–147: `PosInt(u)` with `u ≤ i64::MAX`, or `NegInt(i)`), else
`as_u64` (a `PosInt` above `i64::MAX`: error "Number too large for i64"), else
`as_f64().and_then(integral_f64_to_i64)` (only `Float` reaches it); for `String(s)`,
`NumberOrString::String(s.into())`; for any other value, an error. `.ok()` maps the errors to
`None`. -/
def decodeNumberOrString (v : serde_json.value.Value) : Result (Option model.NumberOrString) :=
  match v with
  | .Number (.posInt u) =>
    if u.val ≤ 9223372036854775807 then ok (some (.Number ⟨u.bv⟩)) else ok none
  | .Number (.negInt i) => ok (some (.Number i))
  | .Number (.float f) => ok ((f64IntegralToI64 f).map model.NumberOrString.Number)
  | .String s => do
    let t ← alloc.string.String.as_str s
    ok (some (.String { data := t }))
  | _ => ok none

/-- `serde_json::to_value` of a `NumberOrString` (`crates/rmcp/src/model.rs` lines 349–359;
`value/ser.rs`): `Number(n)` serializes with `serialize_i64` (line 92: `Value::Number(n.into())`,
`numberOfI64`), `String(s)` (an `Arc<str>`) with `serialize_str` (line 168:
`Value::String(s.to_owned())`). Never an error. -/
def encodeNumberOrString (n : model.NumberOrString) : Result serde_json.value.Value :=
  match n with
  | .Number i => ok (.Number (numberOfI64 i))
  | .String s => do
    let t ← Str.Insts.AllocBorrowToOwnedString.to_owned s.data
    ok (.String t)

/-- The `LoggingLevel` variant named `s`, with the derived names of
`#[serde(rename_all = "lowercase")]` (`crates/rmcp/src/model.rs` lines 2730–2748), or `None`
(the derived variant identifier's `visit_str` rejects any other name, exact and case-sensitive). -/
def loggingLevelOfName (s : String) : Option model.LoggingLevel :=
  if s = "debug" then some .Debug else if s = "info" then some .Info
  else if s = "notice" then some .Notice else if s = "warning" then some .Warning
  else if s = "error" then some .Error else if s = "critical" then some .Critical
  else if s = "alert" then some .Alert else if s = "emergency" then some .Emergency
  else none

/-- The derived name of a `LoggingLevel` variant (`#[serde(rename_all = "lowercase")]`). -/
def loggingLevelName : model.LoggingLevel → String
  | .Debug => "debug" | .Info => "info" | .Notice => "notice" | .Warning => "warning"
  | .Error => "error" | .Critical => "critical" | .Alert => "alert" | .Emergency => "emergency"

end ExtModel

/-- [core::str::traits::{impl core::cmp::Ord for str}::cmp]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 21:4-21:42

**Model:** the byte order (`self.as_bytes().cmp(other.as_bytes())`, lines 19–24;
`ExtModel.bytesCmp`, the order of the reviewed `Ord for String` model of patch 08). Never
fails. -/
@[rust_fun "core::str::traits::{core::cmp::Ord<str>}::cmp"]
def Str.Insts.CoreCmpOrd.cmp (self : Str) (other : Str) : Result Ordering :=
  ok (ExtModel.bytesCmp self.val other.val)

/-- [core::str::traits::{impl core::cmp::PartialOrd<str> for str}::partial_cmp]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 50:4-50:58

**Model:** `Some` of the `Ord` result (`Some(self.cmp(other))`, lines 48–53). Never fails. -/
@[rust_fun "core::str::traits::{core::cmp::PartialOrd<str, str>}::partial_cmp"]
def Str.Insts.CoreCmpPartialOrdStr.partial_cmp (self : Str) (other : Str) :
    Result (Option Ordering) :=
  ok (some (ExtModel.bytesCmp self.val other.val))

/-- [core::option::{core::option::Option<T>}::and_then]:
    Source: '/rustc/library/core/src/option.rs', lines 1539:4-1541:61

**Model:** the body (lines 1539–1547): `None` for `None`, `f(x)` for `Some(x)`; it fails exactly
when `f` fails. -/
@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then {T : Type} {U : Type} {F : Type}
    (opsfunctionFnOnceFTupleTOptionInst : core.ops.function.FnOnce F T (Option U))
    (self : Option T) (f : F) : Result (Option U) :=
  match self with
  | none => ok none
  | some x => opsfunctionFnOnceFTupleTOptionInst.call_once f x

/-- [serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::get]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/map.rs', lines 83:4-86:36

**Model:** the value of the first entry whose key `k` satisfies `key == k.borrow()`
(`ExtModel.HashMap.find`, the reviewed lookup of patch 03). The Rust function is
`self.map.get(key)` (lines 83–89), a `BTreeMap` search by `Ord::cmp`; for sorted entries with
distinct keys and an `Ord` that agrees with `Eq` (`Q = str`, the only instance: byte order and
byte equality) it returns the same entry. Never fails for `Q = str` and keys of at most
`Usize.max` bytes; the Lean-only `Borrow<str>` failure is described at
`std.collections.hash.map.HashMap.get`. -/
@[rust_fun
  "serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::get"]
def serde_json.map.MapStringValue.get {Q : Type}
    (coreborrowBorrowStringQInst : core.borrow.Borrow String Q)
    (_corecmpOrdInst : core.cmp.Ord Q) (corecmpEqInst : core.cmp.Eq Q)
    (_corehashHashInst : core.hash.Hash Q)
    (self : serde_json.map.Map String serde_json.value.Value) (key : Q) :
    Result (Option serde_json.value.Value) :=
  ExtModel.HashMap.find coreborrowBorrowStringQInst corecmpEqInst key self.entries

/-- [serde_json::map::{impl core::default::Default for serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::default]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/map.rs', lines 398:4-398:24

**Model:** the empty map (`Map::new()`, lines 396–401; `Map { map: MapImpl::default() }`,
lines 51–55). -/
@[rust_fun
  "serde_json::map::{core::default::Default<serde_json::map::Map<alloc::string::String, serde_json::value::Value>>}::default"]
def serde_json.map.MapStringValue.Insts.CoreDefaultDefault.default :
    Result (serde_json.map.Map String serde_json.value.Value) :=
  ok { entries := [] }

/-- [serde_json::value::{serde_json::value::Value}::as_str]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/value/mod.rs', lines 519:4-519:40

**Model:** the body (lines 519–524): the string of `Value::String`, `None` for every other
variant. -/
@[rust_fun "serde_json::value::{serde_json::value::Value}::as_str"]
def serde_json.value.Value.as_str (self : serde_json.value.Value) : Result (Option Str) :=
  match self with
  | .String s => do
    let t ← alloc.string.String.as_str s
    ok (some t)
  | _ => ok none

/-- [rmcp::model::meta::prim::string_value] (patch 09: `Value::String(value)`).

**Model:** the constructor. -/
def model.meta.prim.string_value (value : String) : Result serde_json.value.Value :=
  ok (.String value)

/-- [rmcp::model::meta::prim::extend_map] (patch 09: `map.extend(other)`).

**Model:** every entry of `other`, in its (ascending) order, inserted with the reviewed `insert`
model `ExtModel.mapInsert` of patch 04. `Map::extend` is `self.map.extend(iter)` (`serde_json`
`map.rs` lines 568–575), and `BTreeMap::extend` (`rust-src`
`alloc/src/collections/btree/map.rs` lines 2580–2586) inserts each pair of `other.into_iter()`
(ascending by key) in turn with `BTreeMap::insert`, so a key of `other` replaces the value
stored under it in `map`. Never fails. -/
def model.meta.prim.extend_map (map : serde_json.map.Map String serde_json.value.Value)
    (other : serde_json.map.Map String serde_json.value.Value) :
    Result (serde_json.map.Map String serde_json.value.Value) :=
  ok { entries :=
    other.entries.foldl (fun acc e => (ExtModel.mapInsert e.1 e.2 acc).2) map.entries }

/-- [rmcp::model::meta::prim::decode_progress_token] (patch 09:
`ProgressToken::deserialize(value).ok()`).

**Model:** `ExtModel.decodeNumberOrString` (`ProgressToken` is `#[serde(transparent)]` over
`NumberOrString`, `crates/rmcp/src/model.rs` lines 428–432; the Lean type is the same). -/
def model.meta.prim.decode_progress_token (value : serde_json.value.Value) :
    Result (Option model.ProgressToken) :=
  ExtModel.decodeNumberOrString value

/-- [rmcp::model::meta::prim::decode_request_id] (patch 09: `RequestId::deserialize(value).ok()`).

**Model:** `ExtModel.decodeNumberOrString` (`RequestId` is a type alias of `NumberOrString`). -/
def model.meta.prim.decode_request_id (value : serde_json.value.Value) :
    Result (Option model.NumberOrString) :=
  ExtModel.decodeNumberOrString value

/-- [rmcp::model::meta::prim::decode_protocol_version] (patch 09:
`ProtocolVersion::deserialize(value).ok()`).

**Model:** `ProtocolVersion::deserialize` (`crates/rmcp/src/model.rs` lines 281–298) first
deserializes a `String`, which for a `&Value` accepts only `Value::String` (`deserialize_string`
and `deserialize_str`, `value/de.rs` lines 918–933; the `String` visitor copies the text); one of
the five known versions becomes its constant (`Cow::Borrowed` of the literal), any other string
`ProtocolVersion(Cow::Owned(s))`. Every other variant is an error, i.e. `None`. -/
def model.meta.prim.decode_protocol_version (value : serde_json.value.Value) :
    Result (Option model.ProtocolVersion) :=
  match value with
  | .String s =>
    if s = "2024-11-05" then ok (some (.Borrowed (toStr "2024-11-05")))
    else if s = "2025-03-26" then ok (some (.Borrowed (toStr "2025-03-26")))
    else if s = "2025-06-18" then ok (some (.Borrowed (toStr "2025-06-18")))
    else if s = "2025-11-25" then ok (some (.Borrowed (toStr "2025-11-25")))
    else if s = "2026-07-28" then ok (some (.Borrowed (toStr "2026-07-28")))
    else ok (some (.Owned s))
  | _ => ok none

/-- [rmcp::model::meta::prim::decode_implementation] (patch 09:
`Implementation::deserialize(value).ok()`).

**Model:** `ok (ExtModel.decodeImplementation value)` (an opaque outcome; never fails). -/
def model.meta.prim.decode_implementation (value : serde_json.value.Value) :
    Result (Option model.Implementation) :=
  ok (ExtModel.decodeImplementation value)

/-- [rmcp::model::meta::prim::decode_client_capabilities] (patch 09:
`ClientCapabilities::deserialize(value).ok()`).

**Model:** `ok (ExtModel.decodeClientCapabilities value)` (an opaque outcome; never fails). -/
def model.meta.prim.decode_client_capabilities (value : serde_json.value.Value) :
    Result (Option model.capabilities.ClientCapabilities) :=
  ok (ExtModel.decodeClientCapabilities value)

/-- [rmcp::model::meta::prim::decode_logging_level] (patch 09:
`LoggingLevel::deserialize(value).ok()`).

**Model:** the derived enum `Deserialize` on the `&Value` deserializer: `deserialize_enum`
(`value/de.rs` lines 857–877) takes the variant name from `Value::String(name)` with no payload,
or from an object with exactly one entry `(name, payload)` (`&Map` `deserialize_enum`, lines
770–800; zero or two or more entries are an error); the name must be one of
`ExtModel.loggingLevelOfName`; a unit variant then accepts no payload or the payload `null` only
(`unit_variant`, lines 1066–1071, deserializes `()`, which `deserialize_unit`, lines 953–960,
accepts from `Value::Null` only). Any other value is an error, i.e. `None`. -/
def model.meta.prim.decode_logging_level (value : serde_json.value.Value) :
    Result (Option model.LoggingLevel) :=
  match value with
  | .String s => ok (ExtModel.loggingLevelOfName s)
  | .Object m =>
    match m.entries with
    | [(k, .Null)] => ok (ExtModel.loggingLevelOfName k)
    | _ => ok none
  | _ => ok none

/-- [rmcp::model::meta::prim::encode_progress_token] (patch 09:
`serde_json::to_value(value).expect(..)`).

**Model:** `ExtModel.encodeNumberOrString` (transparent); `to_value` returns `Ok`, so `expect`
never panics. -/
def model.meta.prim.encode_progress_token (value : model.ProgressToken) :
    Result serde_json.value.Value :=
  ExtModel.encodeNumberOrString value

/-- [rmcp::model::meta::prim::encode_request_id] (patch 09:
`serde_json::to_value(value).expect(..)`).

**Model:** `ExtModel.encodeNumberOrString`; `expect` never panics. -/
def model.meta.prim.encode_request_id (value : model.NumberOrString) :
    Result serde_json.value.Value :=
  ExtModel.encodeNumberOrString value

/-- [rmcp::model::meta::prim::encode_logging_level] (patch 09:
`serde_json::to_value(value).expect(..)`).

**Model:** `Value::String` of the derived variant name: the derived `Serialize` of a unit variant
calls `serialize_unit_variant` (`value/ser.rs` lines 188–195), which is `serialize_str(variant)`.
`expect` never panics. -/
def model.meta.prim.encode_logging_level (value : model.LoggingLevel) :
    Result serde_json.value.Value :=
  ok (.String (ExtModel.loggingLevelName value))

/-- [rmcp::model::meta::prim::encode_implementation] (patch 09:
`serde_json::to_value(value).expect(..)`).

**Model:** `ok (ExtModel.encodeImplementation value)` (an opaque outcome; `to_value` returns `Ok`
for this type, so `expect` never panics). -/
def model.meta.prim.encode_implementation (value : model.Implementation) :
    Result serde_json.value.Value :=
  ok (ExtModel.encodeImplementation value)

/-- [rmcp::model::meta::prim::encode_client_capabilities] (patch 09:
`serde_json::to_value(value).expect(..)`).

**Model:** `ok (ExtModel.encodeClientCapabilities value)` (an opaque outcome; never panics). -/
def model.meta.prim.encode_client_capabilities
    (value : model.capabilities.ClientCapabilities) : Result serde_json.value.Value :=
  ok (ExtModel.encodeClientCapabilities value)

/-! ## `task.rs` Tasks API (Q01–Q16, translation patch 10, human decision QD2)

External functions reached by the targets Q01–Q16 of `crates/rmcp/src/model/task.rs` and
`ResultType::{is_complete, is_task}` of `model.rs` (patched copy): `Option::ok_or_else` and `?`
of Q09 `TryFrom<DetailedTaskWire> for DetailedTask` (the `Try` instances of `Result` are in the
Aeneas library), `PartialEq<&str>` of `Cow<str>` (Q15, Q16), and the three `task::prim` message
functions of patch 10, opaque in the translation because Aeneas prints a `"` of a string
literal unescaped into Lean. Exact models, no `opaque` constant, no axiom. -/

/-- [core::option::{core::option::Option<T>}::ok_or_else]:
    Source: '/rustc/library/core/src/option.rs', lines 1361:4-1363:52
    Name pattern: [core::option::{core::option::Option<@T>}::ok_or_else]
    Visibility: public

**Model:** `Some v ↦ Ok v` (the closure is not called); `None ↦ Err e` with `e` the result of
the closure, called through its `FnOnce` instance, whose failure propagates (lines 1361–1369:
`match self { Some(v) => Ok(v), None => Err(err()) }`). -/
@[rust_fun "core::option::{core::option::Option<@T>}::ok_or_else"]
def core.option.Option.ok_or_else {T : Type} {E : Type} {F : Type}
    (opsfunctionFnOnceFTupleEInst : core.ops.function.FnOnce F Unit E)
    (self : Option T) (err : F) : Result (core.result.Result T E) :=
  match self with
  | some v => ok (core.result.Result.Ok v)
  | none => do
    let e ← opsfunctionFnOnceFTupleEInst.call_once err ()
    ok (core.result.Result.Err e)

/-- [alloc::string::{impl core::cmp::PartialEq<&'_0 str> for alloc::borrow::Cow<'_1, str, alloc::string::String>}::eq]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2790:12-2790:46 (expanded at line
    2818:0-2818:34)
    Name pattern: [alloc::string::{core::cmp::PartialEq<alloc::borrow::Cow<'1, str, alloc::string::String>, &'0 str>}::eq]
    Visibility: public

**Model:** byte equality of the `str` the `Cow` dereferences to and `other`
(`PartialEq::eq(&self[..], &other[..])`, lines 2790–2792, generated by `impl_eq! { Cow<'_,
str>, &'_ str }`, line 2818; `Deref for Cow` gives the borrowed `str` or the owned `String`'s
`str`, `alloc/src/borrow.rs` lines 344–356, `String::as_str` its UTF-8 bytes, `string.rs`
lines 1081–1085; `str` equality compares the bytes, `core/src/str/traits.rs` lines 28–33), for
every `Str`; as `String == &str` (`alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq`).
Never fails. -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::borrow::Cow<'1, str, alloc::string::String>, &'0 str>}::eq"]
def alloc.borrow.Cow1StrString.Insts.CoreCmpPartialEqShared0Str.eq
    (self : alloc.borrow.Cow Str String) (other : Str) : Result Bool :=
  match self with
  | alloc.borrow.Cow.Borrowed s => ok (decide (s.val = other.val))
  | alloc.borrow.Cow.Owned s => ok (decide (ExtModel.utf8 s = other.val))

/-- [rmcp::model::task::prim::missing_input_requests] (patch 10: the original closure body
`"task with status \"input_required\" is missing `inputRequests`".to_owned()` of Q09).

**Model:** `ok` of the literal, the same 60 bytes (`str::to_owned` of a UTF-8 literal: never
panics). -/
def model.task.prim.missing_input_requests : Result String :=
  ok "task with status \"input_required\" is missing `inputRequests`"

/-- [rmcp::model::task::prim::missing_result] (patch 10: the original closure body
`"task with status \"completed\" is missing `result`".to_owned()` of Q09).

**Model:** `ok` of the literal, the same 48 bytes (never panics). -/
def model.task.prim.missing_result : Result String :=
  ok "task with status \"completed\" is missing `result`"

/-- [rmcp::model::task::prim::missing_error] (patch 10: the original closure body
`"task with status \"failed\" is missing `error`".to_owned()` of Q09).

**Model:** `ok` of the literal, the same 44 bytes (never panics). -/
def model.task.prim.missing_error : Result String :=
  ok "task with status \"failed\" is missing `error`"

/-! ## `tool.rs` Tool builders (L01–L18, translation patch 11)

External functions reached by the targets L01–L18 of `crates/rmcp/src/model/tool.rs` (patched
copy): `AsRef` of `Arc` and `Clone` of `serde_json::Map<String, Value>` (L18
`Tool::schema_as_json_value`), and the `tool::prim` wrapper of patch 11, opaque in the
translation because Aeneas cannot build a variant of the external enum `serde_json::Value`. The
other targets reach only `Option::unwrap_or`, `Default for Option` and the caller's `Into`
instances, which the Aeneas library provides or the caller supplies. Exact models, no `opaque`
constant, no axiom.

Exceptions (for `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external models", at
cycle close): a stack overflow on a deeply nested value is not modelled (it aborts the process),
as for the `_meta` helpers and Q11 (the patch-10 section): (1) cloning a map clones every value with the
derived `Clone` of `Value`, which recurses through nested arrays and objects (L18); (2) Rust drop
glue is not modelled (the translation treats a drop as a no-op), and `serde_json 1.0.157` has no
iterative `Drop` for `Value` or `Map`, so dropping a deeply nested value recurses: in L13
`with_raw_output_schema` when the previous `output_schema` (an `Option<Arc<JsonObject>>`) is
replaced and that `Arc` was the last one to its map (`tool.rs` line 211), and in L16 `with_meta`
when the previous `meta` (an `Option<MetaObject>` map) is replaced (line 229). No other target
drops a `Value`: L12 drops only the previous title (`String`), L14 and L17 the previous
`ToolAnnotations` (strings and booleans), L15 the previous `Vec<Icon>` (strings and `IconTheme`),
L03 the default's `None` title, L04–L07 an `Option<bool>`; L01, L02, L10, L11 build new values
and L08, L09, L18 only borrow `self` (L18 moves the clone into the result). Conversions inside
the caller's `Into` instances (L03, L10–L12) are the caller's code, not modelled here. Crates
cited: `serde_json 1.0.157` (pinned); `rmcp` sources at `7caec76`. -/

/-- [alloc::rcs::arc::{impl core::convert::AsRef<T> for alloc::rcs::arc::Arc<T>}::as_ref]:
    Source: '/rustc/library/alloc/src/rcs/arc.rs', lines 4382:4-4382:26
    Name pattern: [alloc::rcs::arc::{core::convert::AsRef<alloc::rcs::arc::Arc<@T>, @T>}::as_ref]
    Visibility: public

**Model:** the shared value, a projection, as `Deref` (`fn as_ref(&self) -> &T { self }`, lines
4380–4385: the deref coercion of `&Arc<T, A>` to `&T` calls `Deref::deref`, `&self.inner().data`,
lines 2563–2565). The allocator parameter `A` is not used. Never fails. -/
@[rust_fun
  "alloc::rcs::arc::{core::convert::AsRef<alloc::rcs::arc::Arc<@T>, @T>}::as_ref"]
def alloc.rcs.arc.Arc.Insts.CoreConvertAsRef.as_ref {T : Type} (_A : Type)
    (self : alloc.rcs.arc.Arc T) : Result T :=
  ok self.data

/-- [serde_json::map::{impl core::clone::Clone for serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::clone]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/map.rs', lines 405:4-405:27
    Name pattern: [serde_json::map::{core::clone::Clone<serde_json::map::Map<alloc::string::String, serde_json::value::Value>>}::clone]
    Visibility: public

**Model:** the same entries (`Map { map: self.map.clone() }`, lines 403–409; `BTreeMap::clone`,
`rust-src` `alloc/src/collections/btree/map.rs` lines 233–316, copies every key and value in
order with their `Clone` impls, `String::clone` and the derived `Clone` of `Value`,
`value/mod.rs` line 115, which copy the value). A clone is a new map with equal keys and values
in the same order, so in the value model it is the map itself. Never fails. Stated exception
(section docstring): a stack overflow on a deeply nested value is not modelled. -/
@[rust_fun
  "serde_json::map::{core::clone::Clone<serde_json::map::Map<alloc::string::String, serde_json::value::Value>>}::clone"]
def serde_json.map.MapStringValue.Insts.CoreCloneClone.clone
    (self : serde_json.map.Map String serde_json.value.Value) :
    Result (serde_json.map.Map String serde_json.value.Value) :=
  ok self

/-- [rmcp::model::tool::prim::object_value] (patch 11: `Value::Object(map)`, the original
constructor of `Tool::schema_as_json_value`).

**Model:** the constructor (as `model.meta.prim.string_value` of patch 09). Never fails. -/
def model.tool.prim.object_value (map : serde_json.map.Map String serde_json.value.Value) :
    Result serde_json.value.Value :=
  ok (.Object map)

/-! ## `resource.rs` builders (U01–U19, no translation patch)

External functions reached by the targets U01–U19 of `crates/rmcp/src/model/resource.rs`
(unmodified upstream source; every target `ORIGINAL`): `From<&str>` of `String`, through the
literal `"text/plain".into()` of U16 `ResourceContents::text` (Aeneas reaches it through the
library's blanket `Into` instance `core.convert.IntoFrom`). The other targets reach only the
caller's `Into<String>` instances, which the caller supplies. Exact model, no `opaque` constant,
no axiom.

Exceptions (for `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external models", at
cycle close): a stack overflow on a deeply nested value is not modelled (it aborts the process),
as for the tool builders (the patch-11 section): Rust drop glue is not modelled (the translation
treats a drop as a no-op), and `serde_json 1.0.157` has no iterative `Drop` for `Value` or `Map`,
so dropping a deeply nested value recurses: in U07 `Resource::with_meta` (`resource.rs` line
81), U14 `ResourceTemplate::with_meta` (line 156) and U19 `ResourceContents::with_meta` (lines
221–222), when the previous `meta` (an `Option<MetaObject>` map) is replaced. No other target
drops a `Value` on its success path: the other setters drop only a previous `Option<String>`,
`Option<u64>`, `Option<Vec<Icon>>` (strings and `IconTheme`) or `Option<Annotations>` (roles, an
`f32` and a string); U01, U09, U16, U17 build new values. A panic in the caller's `into` unwinds
and drops `self` (in the setters with an `Into` argument, possibly with its `_meta`), where the
Lean result is already `fail`. Conversions inside the caller's `Into` instances are the caller's
code, not modelled here. Crates cited: `serde_json 1.0.157` (pinned); `rmcp`
sources at `7caec76`. -/

/-- [alloc::string::{impl core::convert::From<&'_0 str> for alloc::string::String}::from]:
    Source: '/rustc/library/alloc/src/string.rs', lines 3355:4-3355:30
    Name pattern: [alloc::string::{core::convert::From<alloc::string::String, &'0 str>}::from]
    Visibility: public

**Model:** the `String` with the same UTF-8 bytes, as the `str::to_owned` model
(`Str.Insts.AllocBorrowToOwnedString.to_owned`): `fn from(s: &str) -> String { s.to_owned() }`
(lines 3350–3358), and `to_owned` is `String::from_utf8_unchecked(self.as_bytes().to_owned())`
(`alloc/src/str.rs` lines 260–263). `fail undef` if the bytes are not UTF-8, which no Rust `&str`
is (the `Str` convention above). A Rust `&str` has at most `isize::MAX` bytes, so the copy never
hits the capacity-overflow panic (memory convention above). -/
@[rust_fun
  "alloc::string::{core::convert::From<alloc::string::String, &'0 str>}::from"]
def alloc.string.String.Insts.CoreConvertFromShared0Str.from (s : Str) : Result String :=
  match ExtModel.strOfBytes? s.val with
  | some t => ok t
  | none => fail undef

/-! ## `content.rs` content blocks (B01–B30, translation patch 12)

External functions reached by the targets B01–B30 of `crates/rmcp/src/model/content.rs` (B21
`ContentBlock::embedded_text` through hunk C1 of translation patch 12, every other target
`ORIGINAL`): `String::new`, through the blob branch of B11 `EmbeddedResource::get_text`. The
other functions they reach have models already or come from the Aeneas library: `Clone` of
`String` (the text branch of B11), `ToOwned` of `str` (the MIME type of B21 after hunk C1, which
replaces `to_string`: `ToString` goes through `Display` of `str` and the opaque
`core::fmt::Formatter`, so it has no exact model; `formal/trusted/issues/aeneas-content.md`,
Issue 1), `alloc.slice.Slice.into_vec` and `Std.Array.to_slice` (the `vec![x]` of B28, B29) and
`alloc.vec.Vec.new` (the `vec![]` of B30) of the Aeneas library, and the caller's `Into<String>`
instances, which the caller supplies. Exact model, no `opaque` constant, no axiom.

Stated exception (for `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external models", at
cycle close; human decision BD2, 2026-11-30): a stack overflow on a deeply nested value is not
modelled (it aborts the process). Rust drop glue is not modelled (the translation treats a drop as a
no-op), and `serde_json 1.0.157` has no iterative `Drop` for `Value` or `Map`, so dropping a deeply
nested value recurses. This happens in B02, B05, B08 and B12 (`with_meta` of `TextContent`,
`ImageContent`, `AudioContent` and `EmbeddedResource`, `content.rs` lines 46–49, 85–88, 124–127 and
167–170) when the previous `_meta` (an `Option<MetaObject>` map) is replaced, as in U07, U14 and U19
of `resource.rs`. No other target drops a `Value` on its success path: the `with_annotations`
setters drop only a previous `Option<Annotations>` (roles, an `f32` and a string); B11 and the
accessors B23–B27 only borrow; the other targets build new values from moved arguments. A panic in
the caller's `into` unwinds and drops the values already converted and the arguments not yet
converted (in B14 the `input` map, which holds `Value`s; in B15 and B16 the blocks; in B21 the URI
and the MIME type, which are `String`s), where the Lean result is already `fail`. What the caller's
`Into` instances do is the caller's code, not modelled here.
Crates cited: `serde_json 1.0.157` (pinned); `rmcp` sources at `7caec76`. -/

/-- [alloc::string::{alloc::string::String}::new]:
    Source: '/rustc/library/alloc/src/string.rs', lines 450:4-450:32
    Name pattern: [alloc::string::{alloc::string::String}::new]
    Visibility: public

**Model:** the empty string (`String { vec: Vec::new() }`, lines 450–452; `Vec::new` is
`Vec { buf: RawVec::new(), len: 0 }`, `alloc/src/vec/mod.rs` lines 473–475, and `RawVec::new`
does not allocate, `alloc/src/raw_vec/mod.rs` lines 113–115, so it never panics). Capacity is
not part of the value model. -/
@[rust_fun "alloc::string::{alloc::string::String}::new"]
def alloc.string.String.new : Result String :=
  ok ""

/-! ## `capabilities.rs` capability builders (J01–J47, translation patch 14)

External functions reached by the targets J01–J47 of `crates/rmcp/src/model/capabilities.rs` (J30
and J44, `enable_tasks`, through hunks C1 and C2 of translation patch 14, every other target
`ORIGINAL`): `Default` of `PhantomData` (the derived `Default` of the builders, reached by J09 and
J31 `builder`), `Option::as_ref` (J07, J08 `supports_tasks`), `Option::as_mut` (J26–J29, J45–J47),
`Option::get_or_insert_with`, `BTreeMap::new` (the closure of hunk C1 in J30, J44) and
`BTreeMap::contains_key` (J07, J08). The other functions they reach have models already or come
from the Aeneas library: `Default` of `BTreeMap` and of `serde_json::Map` (the `enable_*`
methods), `BTreeMap::insert`, `serde_json::Map::new`, `str::to_owned` (J30, J44 after hunk C2,
which replaces `to_string`, as hunk C1 of patch 12), and `Option::is_some_and` (Aeneas library).
Exact models, no `opaque` constant, no axiom. Stated exception: as for `BTreeMap::insert`
(elicitation section), `contains_key` assumes sorted entries with distinct keys, a total,
consistent, non-failing `Ord` (true of `Ord for str`, the only instance used, `Q = str`) and a
non-failing `Borrow` (true of `Borrow<str>` for `String` within the size convention). Crates
cited: `rust-src` of `nightly-2026-11-25`. -/

namespace ExtModel

/-- `BTreeMap` lookup on the entries of a map kept ascending by key: walking the entries in order,
compare `q` with each key borrowed as `Q` (`q.cmp(k.borrow())`, the orientation of
`find_key_index`, `alloc/src/collections/btree/search.rs` lines 225–242; failures propagate):
`Greater` continues, `Equal` is found, `Less` stops (not found); after the last entry, not found.
On sorted entries and for a lawful `Ord` this is the `BTreeMap` result; the B-tree compares `q`
with fewer keys (one path through the nodes, `search_tree`, lines 49–66), which gives the same
result when `cmp` is a total order, agrees with the order of `K` through `borrow`, and does not
fail. -/
def btreeContains {K V Q : Type _} (borrowInst : core.borrow.Borrow K Q) (ordQ : core.cmp.Ord Q)
    (q : Q) : List (K × V) → Result Bool
  | [] => ok false
  | (k, _) :: rest => do
    let kb ← borrowInst.borrow k
    let c ← ordQ.cmp q kb
    match c with
    | .lt => ok false
    | .eq => ok true
    | .gt => btreeContains borrowInst ordQ q rest

end ExtModel

/-- [core::marker::{impl core::default::Default for core::marker::PhantomData<T>}::default]:
    Source: '/rustc/library/core/src/marker.rs', lines 861:4-861:24
    Name pattern: [core::marker::{core::default::Default<core::marker::PhantomData<@T>>}::default]
    Visibility: public

**Model:** the unit value (`fn default() -> Self { Self }`, lines 860–864; `PhantomData<T>` is
`Unit` in the translation). -/
@[rust_fun
  "core::marker::{core::default::Default<core::marker::PhantomData<@T>>}::default"]
def core.marker.PhantomData.Insts.CoreDefaultDefault.default
    (T : Type _) : Result (core.marker.PhantomData T) :=
  ok ()

/-- [core::option::{core::option::Option<T>}::as_ref]:
    Source: '/rustc/library/core/src/option.rs', lines 743:4-743:44
    Name pattern: [core::option::{core::option::Option<@T>}::as_ref]
    Visibility: public

**Model:** the same option (`match *self { Some(ref x) => Some(x), None => None }`, lines
743–748; a shared borrow is its value in the translation). The Lean type merges `Option<&T>` and
`Option<T>`; the value does not depend on which is meant (the exception of the `Option::copied`
model, lead decision of patch 07). -/
@[rust_fun "core::option::{core::option::Option<@T>}::as_ref"]
def core.option.Option.as_ref {T : Type _} (self : Option T) : Result (Option T) :=
  ok self

/-- [core::option::{core::option::Option<T>}::as_mut]:
    Source: '/rustc/library/core/src/option.rs', lines 766:4-766:52
    Name pattern: [core::option::{core::option::Option<@T>}::as_mut]
    Visibility: public

**Model:** the same option, and the backward function that keeps the shape of the original
option (human decision JD5): `match *self { Some(ref mut x) => Some(x), None => None }`, lines
766–771, so on `Some` the result holds a mutable borrow of the payload, whose final value is the
new payload, and on `None` it borrows nothing. Through the returned `Option<&mut T>` a caller can
change only the payload, never `Some` into `None` or back; so the write-back stores `some x` only
when the original was `some` and the final value is `some x`, and otherwise leaves the option
unchanged. No premise on the caller. -/
@[rust_fun "core::option::{core::option::Option<@T>}::as_mut"]
def core.option.Option.as_mut {T : Type _} (self : Option T) :
    Result ((Option T) × (Option T → Option T)) :=
  ok (self, fun o => match self, o with
    | some _, some x => some x
    | _, _ => self)

/-- [core::option::{core::option::Option<T>}::get_or_insert_with]:
    Source: '/rustc/library/core/src/option.rs', lines 1807:4-1809:52
    Name pattern: [core::option::{core::option::Option<@T>}::get_or_insert_with]
    Visibility: public

**Model:** on `some x`, the payload `x`, without calling `f`; on `none`, the value of `f()`
(`call_once`, failures propagate); in both cases the backward function stores the final value of
the returned mutable borrow as `some` (lines 1807–1834: `if let None = self { mem::forget(
self.replace(f())) }`, then `self.as_mut().unwrap_unchecked()`). -/
@[rust_fun "core::option::{core::option::Option<@T>}::get_or_insert_with"]
def core.option.Option.get_or_insert_with {T : Type _} {F : Type _}
    (opsfunctionFnOnceFTupleTInst : core.ops.function.FnOnce F Unit T)
    (self : Option T) (f : F) : Result (T × (T → Option T)) :=
  match self with
  | some x => ok (x, fun x' => some x')
  | none => do
    let x ← opsfunctionFnOnceFTupleTInst.call_once f ()
    ok (x, fun x' => some x')

/-- [alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<K, V, alloc::alloc::Global>}::new]:
    Source: '/rustc/library/alloc/src/collections/btree/map.rs', lines 659:4-659:40
    Name pattern: [alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, alloc::alloc::Global>}::new]
    Visibility: public

**Model:** the empty map (lines 659–661: no root, length 0, no allocation), as the `Default`
model. -/
@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, alloc::alloc::Global>}::new"]
def alloc.collections.btree.map.BTreeMapKVGlobal.new (K : Type _) (V : Type _) :
    Result (alloc.collections.btree.map.BTreeMap K V alloc.alloc.Global) :=
  ok { entries := [] }

/-- [alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<K, V, A>}::contains_key]:
    Source: '/rustc/library/alloc/src/collections/btree/map.rs', lines 993:4-996:15
    Name pattern: [alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::contains_key]
    Visibility: public

**Model:** `ExtModel.btreeContains` with the `Borrow` instance and the `Ord` instance of `Q`
(lines 993–999: `self.get(key).is_some()`; `get`, lines 731–741, is `search_tree`, which compares
`key.cmp(k.borrow())`). Stated exceptions: the entries are assumed sorted with distinct keys,
`Ord::cmp` of `Q` total, consistent with the order of `K` and non-failing (true of `Q = str`, the
only instance used, with `K = String`), and `Borrow::borrow` of `K` non-failing (the model of
`Borrow<str>` for `String` fails only for a string longer than `Usize.max` bytes, outside the size
convention, module docstring); the allocator and the `Ord` instance of `K` are not used by the
search. -/
@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::contains_key"]
def alloc.collections.btree.map.BTreeMap.contains_key
    {K : Type _} {V : Type _} {A : Type _} {Q : Type _}
    (_coreallocAllocatorCloneInst : core.alloc.AllocatorClone A)
    (coreborrowBorrowInst : core.borrow.Borrow K Q) (_corecmpOrdInst : core.cmp.Ord K)
    (corecmpOrdInst1 : core.cmp.Ord Q)
    (self : alloc.collections.btree.map.BTreeMap K V A) (key : Q) : Result Bool :=
  ExtModel.btreeContains coreborrowBorrowInst corecmpOrdInst1 key self.entries

/-! ## `model.rs` completion API (F01–F21, translation patch 15)

External functions reached by the targets F01–F21 of the section "COMPLETION AND AUTOCOMPLETE" of
`crates/rmcp/src/model.rs` (F07–F09 and F12, `CompletionInfo::{new, with_all_values,
with_pagination, validate}`, through hunk F1 of translation patch 15, every other target
`ORIGINAL`): only the `model::prim` wrapper of patch 15, opaque in the translation because the
Aeneas library models `core::fmt::Arguments` as `Unit`, so the text of a `format!` has no exact
model. The other functions they reach have models already or come from the Aeneas library:
`HashMap::get` with the `Borrow<str>` of `String` (F03; the instance `Q = str`, covered by the
docstring of `std.collections.hash.map.HashMap.get`), `Option`'s `Try::branch` and
`FromResidual::from_residual` (the `?` of F03), `HashMap::is_empty`, `Option::as_ref` and
`Option::is_some_and` (F04), the `Default` of `Option` and `Vec` (F01, F13), `Vec::len`, the `as
u32` cast and `Option::unwrap_or` (F08, F10), `Result`'s `Try::branch` and
`FromResidual::from_residual` with `core.convert.FromSame` (the `?` of F08, F09; Aeneas library),
and the caller's `Into<String>` instances (F15, F16, F18–F21). Exact model, no `opaque` constant,
no axiom. -/

/-- [rmcp::model::prim::too_many_values_message] (patch 15: the original `format!("Too many
completion values: {} (max: {})", len, max)` of `CompletionInfo::new` (F07) and
`CompletionInfo::validate` (F12)).
    Source: 'crates/rmcp/src/model.rs', lines 3758:4-3760:5

**Model:** the literal text with `len` and `max` in decimal (`Display for usize`, generated by
`impl_Display!` of `core/src/fmt/num.rs`, lines 121–151 and 622 in `rust-src` of
`nightly-2026-11-25`: `f.pad_integral(true, "", digits)`, the decimal digits with no sign, and
no padding since the `{}` placeholders give no width or precision), which is Lean's `toString` of
a `Nat`, as `model.elicitation_schema.prim.titles_mismatch_message`
(patch 08). The result has at most 76 bytes (two `usize` values of at most 20 digits), so no
capacity panic. -/
def model.prim.too_many_values_message (len : Std.Usize) (max : Std.Usize) : Result String :=
  ok ("Too many completion values: " ++ toString len.val ++ " (max: " ++ toString max.val ++ ")")

/-! ## `model.rs` subscription filter API (Z01–Z13, translation patch 16)

External functions reached by the targets Z01–Z13 of the section "SUBSCRIPTIONS" of
`crates/rmcp/src/model.rs` (Z03 `SubscriptionFilter::intersection` with its new private helper
`accepted_uris`, Z04 `SubscriptionFilter::is_subset_of` and Z09
`SubscriptionFilterBuilder::resource_subscriptions` through hunks S1–S3 of translation patch 16,
every other target `ORIGINAL`): five functions of `Option`, `filter` (Z03), `is_none_or` (Z04),
`flatten` and `Clone` (Z05) and `get_or_insert_default` (Z10). The other functions they reach
have models already or come from the Aeneas library: `bool::then_some` (Z03, Z05), `bool::then`
(Z05; library), `Option::is_some_and` (Z04, Z05; library), `Option::as_ref`, `Option::and_then`,
`Option::map` (library) and `Option` equality (Z03–Z05), `IntoIterator` of `&[T]` (Z03), the
array-to-slice coercion and `<[T]>::iter` (Z04; library), `Iterator::next` of `slice::Iter` (Z03,
in `accepted_uris`; library), `Iterator::all` of `slice::Iter` (Z04), `<[T]>::contains` (Z03, Z04;
library) and `Vec::is_empty` (library), `Clone` of `String` and of `Vec` (Z03, Z05), `Vec::new`,
`Vec::push` and `Default` of `Vec` (Z03, Z09, Z10), the `Default` of `Option` (Z01, Z02), and the
caller's `Into<String>` and `IntoIterator` instances (Z09, Z10; the loop of hunk S3 calls their
`into_iter`, `next` and `into`). Exact models, no `opaque` constant, no axiom. -/

/-- [core::option::{core::option::Option<T>}::filter]:
    Source: '/rustc/library/core/src/option.rs', lines 1576:4-1579:28
    Name pattern: [core::option::{core::option::Option<@T>}::filter]
    Visibility: public

**Model:** `some x ↦ some x` if the predicate (`call_once` on `&x`) returns `true`, `none` if it
returns `false`; `none ↦ none` without calling it (lines 1576–1587). The predicate's failure
propagates. -/
@[rust_fun "core::option::{core::option::Option<@T>}::filter"]
def core.option.Option.filter {T : Type} {P : Type}
    (opsfunctionFnOncePTupleSharedTBoolInst : core.ops.function.FnOnce P T Bool)
    (self : Option T) (predicate : P) : Result (Option T) :=
  match self with
  | none => ok none
  | some x => do
    let b ← opsfunctionFnOncePTupleSharedTBoolInst.call_once predicate x
    if b then ok (some x) else ok none

/-- [core::option::{core::option::Option<T>}::is_none_or]:
    Source: '/rustc/library/core/src/option.rs', lines 708:4-708:95
    Name pattern: [core::option::{core::option::Option<@T>}::is_none_or]
    Visibility: public

**Model:** `none ↦ true` without calling `f`; `some x ↦ f x` (`call_once`, its failure
propagates) (lines 708–713). -/
@[rust_fun "core::option::{core::option::Option<@T>}::is_none_or"]
def core.option.Option.is_none_or {T : Type} {T1 : Type}
    (opsfunctionFnOnceT1TupleTBoolInst : core.ops.function.FnOnce T1 T Bool)
    (self : Option T) (f : T1) : Result Bool :=
  match self with
  | none => ok true
  | some x => opsfunctionFnOnceT1TupleTBoolInst.call_once f x

/-- [core::option::{core::option::Option<core::option::Option<T>>}::flatten]:
    Source: '/rustc/library/core/src/option.rs', lines 2941:4-2941:43
    Name pattern: [core::option::{core::option::Option<core::option::Option<@T>>}::flatten]
    Visibility: public

**Model:** `some inner ↦ inner`, `none ↦ none` (lines 2941–2947). -/
@[rust_fun
  "core::option::{core::option::Option<core::option::Option<@T>>}::flatten"]
def core.option.OptionOption.flatten {T : Type} (self : Option (Option T)) :
    Result (Option T) :=
  match self with
  | some inner => ok inner
  | none => ok none

/-- [core::option::{impl core::clone::Clone for core::option::Option<T>}::clone]:
    Source: '/rustc/library/core/src/option.rs', lines 2278:4-2278:27
    Name pattern: [core::option::{core::clone::Clone<core::option::Option<@T>>}::clone]
    Visibility: public

**Model:** `some x ↦ some (x.clone())` through the `Clone` instance of `T` (its failure
propagates), `none ↦ none` (lines 2278–2283). -/
@[rust_fun
  "core::option::{core::clone::Clone<core::option::Option<@T>>}::clone"]
def core.option.Option.Insts.CoreCloneClone.clone {T : Type}
    (cloneCloneInst : core.clone.Clone T) (self : Option T) : Result (Option T) :=
  match self with
  | some x => do
    let y ← cloneCloneInst.clone x
    ok (some y)
  | none => ok none

/-- [core::option::{core::option::Option<T>}::get_or_insert_default]:
    Source: '/rustc/library/core/src/option.rs', lines 1780:4-1782:27
    Name pattern: [core::option::{core::option::Option<@T>}::get_or_insert_default]
    Visibility: public

**Model:** as the `get_or_insert_with` model with `T::default` for the closure
(`self.get_or_insert_with(T::default)`, lines 1780–1785, and `get_or_insert_with`, lines
1807–1834): on `some x`, the payload `x`, without calling `default`; on `none`, the value of
`T::default()` (its failure propagates); in both cases the backward function stores the final
value of the returned mutable borrow as `some`. -/
@[rust_fun "core::option::{core::option::Option<@T>}::get_or_insert_default"]
def core.option.Option.get_or_insert_default {T : Type}
    (defaultDefaultInst : core.default.Default T) (self : Option T) :
    Result (T × (T → Option T)) :=
  match self with
  | some x => ok (x, fun x' => some x')
  | none => do
    let x ← defaultDefaultInst.default
    ok (x, fun x' => some x')

/-! ## `model.rs` initialization and discovery API (I01–I35, translation patch 17)

External functions reached by the targets I01–I35 of `crates/rmcp/src/model.rs`
(`ProtocolVersion`, `InitializeRequestParams`, `InitializeResult`, `ServerPeerInfo`,
`DiscoverResult`, `Icon`, `Implementation`; I04 `ProtocolVersion::known_up_to` through hunk K1,
I16–I19 `DiscoverResult::{server_info, set_server_info, with_server_info, from_server_info}` and
I22 `ServerPeerInfo::from_discover_result` through hunks D1 and D2 of translation patch 17, every
other target `ORIGINAL`): the two `model::prim` wrappers that patch 17 adds, opaque in the
translation because the derived serde impls of `Implementation`, `Icon` and `IconTheme` do not
translate (Aeneas internal errors and a fatal exception on the visitor code). The other functions
the targets reach have models already or come from the Aeneas library: `Cow`'s `Deref` with the
`ToOwned` of `str` (I02), the `PartialOrd` of `&str` (`lt`, `le`; I03, I04, through the reviewed
`str` instances), `Slice.len`, `Slice.index_usize` and the `RangeTo` index of a slice (I04;
library), `str::to_owned` (I17, I31), the `Deref`/`DerefMut` of `MetaObject` (translated),
`Map::get` with `Q = str` and `Map::insert` of `serde_json::Map<String, Value>` (I16, I17),
`Option::as_ref`, `Option`'s `Try::branch` and `FromResidual::from_residual` (the `?` of I16),
`Option::and_then` (I16), `Option::get_or_insert_default` with the derived `Default` of
`MetaObject` (I17), the `Default` of `ClientCapabilities` and `ServerCapabilities` (translated),
and the caller's `Into<String>` instances (I08, I13, I25, I26, I30, I32, I33, I35). Two models:
`model.prim.implementation_from_value` is `ok` of a new `opaque` constant (its value cannot be
computed: the derived visitor code is neither translated nor modelled), and
`model.prim.implementation_to_value` is `ok` of the reviewed opaque `encodeImplementation` of patch
09 (the same Rust expression `serde_json::to_value(value)` on the same type). No axiom.

Stated exception (for `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external models", to
be recorded there at the cycle's records stage; review finding IT4): `serde_json::Value` has a
derived, recursive `Clone` and no iterative `Drop` (`serde_json 1.0.157`, `value/mod.rs` line
115), and the owned-`Value` deserializer drops ignored values (`value/de.rs` lines 505–511); a
stack overflow on a deeply nested value under the server information key, in the clone that
`implementation_from_value` makes, in the decoding of that clone, or when it or a replaced value is
dropped, is not modelled (it aborts the process). What the opaque outcomes satisfy (e.g. the
round trip `decodeImplementationOwned (encodeImplementation x) = some x`) enters a statement only
as an explicit premise (review rule "serde outcomes"). -/

namespace ExtModel

/-- **Decoded `Implementation` from an owned value** (opaque):
`serde_json::from_value::<Implementation>(v.clone()).ok()`, i.e. the derived `Deserialize` of
`Implementation` with those of `Icon` and `IconTheme` (`crates/rmcp/src/model.rs` at `7caec76`:
`IconTheme` lines 1616–1625, derive at 1616, `#[serde(rename_all = "lowercase")]`; `Icon` lines
1636–1653, derive at 1636, `camelCase`; `Implementation` lines 1685–1700, derive at 1685,
`camelCase`) run on the owned-`Value` deserializer (`serde_json 1.0.157`, `value/mod.rs` lines
1064–1069, `T::deserialize(value)`; `value/de.rs` line 282 onward, `impl Deserializer for Value`),
errors mapped to `none`. A separate constant from `decodeImplementation` (the `&Value`
deserializer, `value/de.rs` line 817 onward, patch 09; human decision ID3, 2026-12-02): the two
deserializers are different code (e.g. `deserialize_ignored_any`, lines 505–511 and 1032–1037),
and their agreement is tested, not assumed. Opaque: the derived visitor code is neither translated
nor modelled. -/
opaque decodeImplementationOwned : serde_json.value.Value → Option model.Implementation

end ExtModel

/-- [rmcp::model::prim::implementation_from_value] (patch 17, hunk D1: the original
`serde_json::from_value(value.clone()).ok()` of the closure of `server_info_from_meta`, reached by
`DiscoverResult::server_info` (I16) and `ServerPeerInfo::from_discover_result` (I22)).
    Source: 'crates/rmcp/src/model.rs', lines 3762:4-3764:5

**Model:** `ok (ExtModel.decodeImplementationOwned value)` (an opaque outcome; it never fails:
`from_value` returns a `Result` that `ok()` maps to an `Option`, and the clone does not fail
except by the stack overflow of the stated exception). -/
def model.prim.implementation_from_value (value : serde_json.value.Value) :
    Result (Option model.Implementation) :=
  ok (ExtModel.decodeImplementationOwned value)

/-- [rmcp::model::prim::implementation_to_value] (patch 17, hunk D2: the original
`serde_json::to_value(server_info).expect("Implementation serialization cannot fail")` of
`set_server_info_on_meta`, reached by `DiscoverResult::set_server_info` (I17) and through it by
I18 and I19).
    Source: 'crates/rmcp/src/model.rs', lines 3766:4-3768:5

**Model:** `ok (ExtModel.encodeImplementation server_info)`, the opaque outcome of
`model.meta.prim.encode_implementation` (patch 09), which is the same expression
`serde_json::to_value(value)` on the same type with another `expect` message: `to_value` returns
`Ok` for `Implementation` (string keys only, no fallible `Serialize`; `value/mod.rs` lines
1022–1027), so the `expect` never panics and its message is never shown. -/
def model.prim.implementation_to_value (server_info : model.Implementation) :
    Result serde_json.value.Value :=
  ok (ExtModel.encodeImplementation server_info)

/-! ## `model.rs` sampling API (O01–O45, translation patch 18)

External functions reached by the targets O01–O45 of the section "SAMPLING (LLM INTERACTION)" of
`crates/rmcp/src/model.rs` and of `CreateMessageResult` (O05 `SamplingContent::iter` through hunk
E1, O34 `CreateMessageRequestParams::validate` through hunks V1 and V2, O42–O45
`CreateMessageResult::{new, with_stop_reason, with_model, validate}` through hunks R1–R3 of
translation patch 18, human decision OD1, 2026-12-03; every other target `ORIGINAL`): `Vec::retain` (reached by the private
helper `take_tool_result_ids` of V2) and the two `model::prim` wrappers that patch 18 adds, opaque
in the translation because the Aeneas library models `core::fmt::Arguments` as `Unit`, so the text
of a `format!` has no exact model. The other functions the targets reach have models already or
come from the Aeneas library: `Vec::new`, `Vec::push`, `Vec::is_empty`, `Vec`'s `IntoIterator`
and `vec::IntoIter::next` (O05, and the loops of V1, V2 over `SamplingContent::iter`; library),
`slice::iter` and `Iterator::collect` into a `Vec` (O05, the `Multiple` branch; library), the
`IntoIterator` of `&[T]` and `slice::Iter::next` (the loops over the messages; library),
`Iterator::any` (the reviewed default-method model `core.iter.traits.iterator.Iterator.any.default`,
here on `vec::IntoIter`; its docstring records why it is exact there),
`slice::contains` with the `PartialEq` of `String` (V2; library over the reviewed `String`
equality), `String`'s `Clone` (V2), `Into<String>` of `&str` (the error literals),
`Result`'s `Try::branch` and `FromResidual::from_residual` with `core.convert.FromSame` (the `?`;
library), the translated derived `PartialEq` of `Role`, and the caller's `Into<String>` and
`Into<SamplingMessageContentBlock>` instances. Two exact models and one model over an `opaque`
predicate (`ExtModel.nonAsciiDebugEscaped`: the Unicode classes of `char::escape_debug_ext`, whose
tables are not transcribed); no axiom. -/

namespace ExtModel

/-- The decisions of the closure of `Vec::retain` on `l`, in order: the closure is called once
on each element, from the first to the last, through its `FnMut` instance (whose failures
propagate), its state threaded from one call to the next. -/
def retainDecisions {T F : Type} (inst : core.ops.function.FnMut F T Bool) :
    List T → F → Result (List Bool)
  | [], _ => ok []
  | x :: rest, f => do
    let (keep, f) ← inst.call_mut f x
    let keeps ← ExtModel.retainDecisions inst rest f
    ok (keep :: keeps)

/-- The elements of `l` whose decision in `keeps` is `true`, in order. -/
def keptElements {T : Type} (l : List T) (keeps : List Bool) : List T :=
  ((l.zip keeps).filter (·.2)).map (·.1)

theorem keptElements_length_le {T : Type} (l : List T) (keeps : List Bool) :
    (keptElements l keeps).length ≤ l.length := by
  unfold keptElements
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _)
    (by rw [List.length_zip]; exact Nat.min_le_left _ _)

/-- **Non-ASCII characters that `<str as Debug>::fmt` writes as a `\u{…}` escape** (opaque):
whether `char::escape_debug_ext` escapes a character above `U+007F`. In the pinned
`nightly-2026-11-25` (`core/src/char/methods.rs` lines 479–509) it escapes a character outside
`'\x20'..='\x7E'`, `U+FF9E` and `U+FF9F` that is a control, private-use, white-space, grapheme
extender, default-ignorable or format-control character, or unassigned (lines 494–505), by the
Unicode 18.0.0 tables of `core::unicode`; Rust 1.96, which upstream `7caec76` pins
(`rust-toolchain.toml`), decides with other tables and escapes `U+FF9E` and `U+FF9F`. This
constant stands for that test on every code point above `U+007F`, `U+FF9E` and `U+FF9F` included
(human decision OD2a, 2026-12-03, spec review finding R1a-1); every ASCII character is decided
exactly by `ExtModel.strDebugChar`, identically on both toolchains. Opaque: the tables are not
transcribed. -/
opaque nonAsciiDebugEscaped : Char → Bool

/-- The text `<str as Debug>::fmt` writes for the character `c` of a string
(`core/src/fmt/mod.rs` lines 2917–2962: runs of characters that need no escape verbatim, every
other character through `c.escape_debug_ext` with `escape_single_quote: false` and
`escape_double_quote: true`, written verbatim when the escape has length 1): `\"`, `\\`, `\n`,
`\t`, `\r`, `\0` for the special characters (`char/methods.rs` lines 482–488; `'` is not
escaped), the character itself for `'\x20'..='\x7E'` (line 494), `\u{h}` with
`h` the lower-case hexadecimal digits of the code point without leading zeros
(`EscapeDebug::unicode`, `core/src/char/mod.rs` line 324, which is `EscapeIterInner::unicode`,
`core/src/escape.rs` line 224, over `escape_unicode`, `escape.rs` lines 137–159, `HEX_DIGITS`
line 9) for the other
ASCII characters (all controls) and for a non-ASCII character with `nonAsciiDebugEscaped`, and
the character itself otherwise. Every code point above `U+007F` is decided by
`nonAsciiDebugEscaped` (human decision OD2a, 2026-12-03): the special case of `U+FF9E` and `U+FF9F`
at line 494 of the pinned nightly is not in Rust 1.96, which upstream pins, so it is not modelled;
the ASCII cases are the same on both toolchains. -/
def strDebugChar (c : Char) : String :=
  if c = '"' then "\\\""
  else if c = '\\' then "\\\\"
  else if c = '\n' then "\\n"
  else if c = '\t' then "\\t"
  else if c = '\r' then "\\r"
  else if c.val = 0 then "\\0"
  else if 0x20 ≤ c.val ∧ c.val ≤ 0x7E then c.toString
  else if c.val < 0x80 ∨ nonAsciiDebugEscaped c then
    "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}"
  else c.toString

/-- `<str as Debug>::fmt` of `s`: `"`, the text of each character (`strDebugChar`), `"`
(`core/src/fmt/mod.rs` lines 2919 and 2960). `<String as Debug>` is the same
(`alloc/src/string.rs` lines 2841–2846). -/
def strDebug (s : String) : String :=
  "\"" ++ String.join (s.toList.map strDebugChar) ++ "\""

/-- `<Vec<String> as Debug>::fmt` with `{:?}` (no `#`): `[`, the entries separated by `, `, `]`
(`Vec`'s `Debug` is the slice's, `alloc/src/vec/mod.rs` lines 4622–4626; `[T]`'s is
`f.debug_list().entries(self.iter()).finish()`, `core/src/fmt/mod.rs` lines 3127–3131;
`debug_list_new` writes `[`, `DebugInner::entry` writes `, ` before every entry but the first in
the non-alternate form and `finish` writes `]`, `core/src/fmt/builders.rs` lines 530–550,
808–811 and 985). -/
def stringsDebug (l : List String) : String :=
  "[" ++ ", ".intercalate (l.map strDebug) ++ "]"

end ExtModel

/-- [alloc::vec::{alloc::vec::Vec<T>}::retain]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 2411:4-2413:29
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::retain]
    Visibility: public

**Model:** calls the closure once on each element, in order (`ExtModel.retainDecisions`, failures
propagate), and keeps, in order, the elements on which it returned `true`
(`ExtModel.keptElements`). The Rust function is `self.retain_mut(|elem| f(elem))` (lines
2411–2416); `retain_mut` (lines 2437 ff.) visits the elements from the first to the last in two
loops, calls the predicate once on each and moves the kept ones down in order: the first loop
(lines 2500–2512) runs while every element is kept, the second (lines 2520–2538) moves each later
kept element down to the write index, and the length is set (line 2543) before the guard is
forgotten (line 2544); the SVE path
(lines 2448–2462) is compiled only for `aarch64` with `sve` and only for elements of 1, 2, 4 or 8
bytes, neither of which holds for the translated target `x86_64-unknown-linux-gnu` and `String`.
No allocation; the final closure state is dropped. Stated exception: the drop of a removed element
is not modelled (as every drop in the translation). -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::retain"]
def alloc.vec.Vec.retain {T : Type} (_A : Type) {F : Type}
    (coreopsfunctionFnMutFTupleShared0TBoolInst : core.ops.function.FnMut F T Bool)
    (self : alloc.vec.Vec T) (f : F) : Result (alloc.vec.Vec T) := do
  let keeps ← ExtModel.retainDecisions coreopsfunctionFnMutFTupleShared0TBoolInst self.val f
  ok (alloc.vec.Vec.from (ExtModel.keptElements self.val keeps)
    (le_trans (ExtModel.keptElements_length_le _ _) (alloc.vec.Vec.property self)))

/-- [rmcp::model::prim::unmatched_tool_result_message] (patch 18, hunk V2: the original
`format!("ToolResult with toolUseId '{}' has no matching ToolUse", tr.tool_use_id)` of
`validate_tool_use_result_balance`, reached by `CreateMessageRequestParams::validate` (O34)
through the private helper `take_tool_result_ids`; the argument is the `&str` of the same
`String`, and `Display for String` is `Display for str`, `alloc/src/string.rs`).
    Source: 'crates/rmcp/src/model.rs', lines 3770:4-3775:5

**Model:** the literal text with the bytes of `tool_use_id` inserted verbatim (`Display for
str` is `f.pad(self)`, `core/src/fmt/mod.rs` lines 2965–2969, and `Formatter::pad` writes the
string itself when the placeholder `{}` gives no width or precision, its fast path at lines
1977–1981; `Display for String` is `Display for str`, `alloc/src/string.rs` lines 2833–2838);
`fail undef` if the bytes are not UTF-8 (the `Str`
convention); `ExtModel.growString` for the capacity-overflow panic of a result longer than
`isize::MAX` bytes (size convention). -/
def model.prim.unmatched_tool_result_message (tool_use_id : Str) : Result String :=
  match ExtModel.strOfBytes? tool_use_id.val with
  | some id =>
    ExtModel.growString ("ToolResult with toolUseId '" ++ id ++ "' has no matching ToolUse")
  | none => fail undef

/-- [rmcp::model::prim::unbalanced_tool_use_message] (patch 18, hunk V2: the original
`format!("ToolUse with id(s) {:?} not balanced with ToolResult", pending_tool_use_ids)` of
`validate_tool_use_result_balance`, reached by `CreateMessageRequestParams::validate` (O34); the
vector is moved into the wrapper, which is called only on the returning path).
    Source: 'crates/rmcp/src/model.rs', lines 3777:4-3782:5

**Model:** the literal text with `ExtModel.stringsDebug` of the ids (the `Debug` of
`Vec<String>`: brackets, `, `, each id quoted and escaped as `<str as Debug>` does, exact for ASCII
and over the opaque `ExtModel.nonAsciiDebugEscaped` for other characters);
`ExtModel.growString` for the capacity-overflow panic (size convention). -/
def model.prim.unbalanced_tool_use_message (pending_tool_use_ids : alloc.vec.Vec String) :
    Result String :=
  ExtModel.growString ("ToolUse with id(s) " ++ ExtModel.stringsDebug pending_tool_use_ids.val ++
    " not balanced with ToolResult")

/-! ## `model.rs` tool-call API (D01–D11, translation patch 19)

External functions reached by the targets D01–D11 of `crates/rmcp/src/model.rs` (`CallToolResult`,
`CallToolRequestParams`; D04 `CallToolResult::structured` and D05
`CallToolResult::structured_error` through hunk H1, D07 `CallToolResult::into_typed` through hunk
T1 of translation patch 19, every other target `ORIGINAL`): the two `model::prim` wrappers that
patch 19 adds (`value_to_string`, the original `value.to_string()`, whose `Display` of the
external `serde_json::Value` goes through the opaque `core::fmt::Formatter`; `null_value`, the
original `serde_json::Value::Null`, a variant of an external enum that Aeneas cannot build), and
the two generic `serde_json` decoders of D07, `serde_json::from_value` and `serde_json::from_str`.
The other functions the targets reach have models already or come from the Aeneas library:
`Vec::new` (D01), `alloc.slice.Slice.into_vec` and `Std.Array.to_slice` (the `vec![x]` of D04,
D05; library), the translated `ContentBlock::text` (B17) with `core.convert.IntoFrom` and
`core.convert.FromSame` of `String` (library), `Vec`'s `Deref` and `<[T]>::first` (D07), the
translated `ContentBlock::as_text` (B23), `String`'s `Deref` to `str` (D07), and the caller's
`Into<Cow<'static, str>>` (D08) and `Into<String>` (D11) instances. Two exact models
(`model.prim.null_value`; `model.prim.value_to_string` over one new `opaque` constant for the text
of a float, `ExtModel.f64JsonText`, as `F64` is abstract, decision XD3, whose type carries the bound
`ExtModel.f64JsonTextMaxBytes = 24` on its UTF-8 length, human decision DD2a) and two models that
are `ok` of a new `opaque` outcome (`ExtModel.serdeJsonFromValue`, `ExtModel.serdeJsonFromStr`: the
caller's `Deserialize` impl and the `serde_json` parser are neither translated nor modelled, as
`ExtModel.serdeJsonFromSlice`); no axiom.

Stated exceptions (for `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external models",
at the cycle's records stage): the serializer behind `value_to_string` and the decoders recurse
on nested arrays and objects, and a stack overflow on a deeply nested value is not modelled (it
aborts the process); `serde_json::Value` has no iterative `Drop`, and dropping a deeply nested
value (the `structured_content` of D07 after its decoding, a replaced `_meta` in D06, replaced
`arguments` in D09) recurses likewise. Review rule (as for `ExtModel.serdeJsonFromSlice`): no
statement relates two calls of the decoders, for example by equating their outcomes, or relates
them to `ExtModel.decodeImplementation`, `ExtModel.decodeImplementationOwned` or
`ExtModel.serdeJsonFromSlice`. Crates cited: `serde_json 1.0.157` and `serde_core 1.0.230`
(pinned); `rust-src` of `nightly-2026-11-25`; `rmcp` sources at `7caec76`. -/

namespace ExtModel

/-- The largest byte length of the JSON text of an `f64` that `serde_json 1.0.157` writes: 24
(human decision DD2a, 2026-12-04). Derivation: `Formatter::write_f64` (`ser.rs` lines 1716–1723)
writes `zmij::Buffer::format_finite` (`zmij 1.0.23`, the version the translated configuration
resolves, `src/lib.rs` lines 1764–1771), a slice of the 24-byte buffer `BUFFER_SIZE` (line 125).
The algorithm (`write`, lines 1509–1702) bounds it exactly: an optional `-` (lines 1519–1521), at
most 17 significant digits (`length = has_extra_digit + (if has_last_digit then 16 + 1 else
num_digits) - 1`, lines 1572 and 1614–1620, the `- 1` at line 1620, with `num_digits ≤ 16`: so at
most 1 + 17 - 1 = 17), then either the fixed form for a decimal exponent in `-5..=15`
(`FIXED_DEC_EXP`, line 320; lines 1622–1647: at most 18 characters for `0 ≤ e ≤ 15`, e.g.
`1000000000000000.0`, and `1 - e` leading characters `0.000…` plus the digits, at most 6 + 17 =
23, for `-5 ≤ e < 0`), or the exponent form `d.ddd…` (17 digits and `.`, lines 1649–1654) with `e`,
the exponent sign and at most three digits (lines 595–620 and 1656–1702), 18 + 5 = 23; with the
sign 24, reached by `-2.2250738585072014e-308`, `-1.7976931348623157e+308` and
`-0.000012345678901234568`. A non-finite float is written `null` (`serialize_f64`, `ser.rs` lines
169–180), 4 bytes. Checked on about 10⁶ values in Rust (`d19_float_text_bound`). The bound holds
without `serde_json`'s feature `arbitrary_precision`, as the `Number` model already assumes; the
translated configuration does not enable it. With that feature, which rmcp's dev-dependencies
enable, a parsed number keeps its source text (e.g. `1.50`) and its text has no bound. -/
def f64JsonTextMaxBytes : Nat := 24

/-- **Text of a finite `f64` in JSON** (opaque): what `serde_json`'s `Formatter::write_f64` writes
for the float of `N::Float(f)` (`ser.rs` lines 1716–1723: `zmij::Buffer::format_finite`, the
shortest representation that reads back as the same `f64`), together with the bound
`f64JsonTextMaxBytes` on its UTF-8 length (human decision DD2a, 2026-12-04: the bound is carried
by the type, so no axiom states it). Opaque: `F64` is an abstract type (human decision XD3), so
no float value is modelled. A non-finite float, which `Number`'s invariant excludes (`number.rs`
line 32), would be written `null` (`serialize_f64`, `ser.rs` lines 169–180); the constant stands
for that text as well. -/
opaque f64JsonText : F64 → {s : String // s.utf8ByteSize ≤ f64JsonTextMaxBytes} :=
  fun _ => ⟨"null", by decide⟩

/-- The JSON escape of the character `c` inside a string, as `format_escaped_str_contents` writes
it (`serde_json 1.0.157`, `ser.rs` lines 2079–2132 with the table `ESCAPE`, lines 2135–2166, and
`Formatter::write_char_escape`, lines 1766–1801): `\"` for `"`, `\\` for `\`, `\b`, `\t`, `\n`,
`\f`, `\r` for `U+0008`, `U+0009`, `U+000A`, `U+000C`, `U+000D`, `\u00` and two lower-case
hexadecimal digits (`HEX_DIGITS = b"0123456789abcdef"`) for the other characters below
`U+0020`, and the character itself otherwise (`U+007F`, `/` and every non-ASCII character
included). The Rust table is indexed by the bytes of the UTF-8 encoding; every escaped byte is
below `0x80`, and every byte of a multi-byte encoding is at least `0x80`, so escaping character by
character writes the same bytes. -/
def jsonEscapeChar (c : Char) : String :=
  if c = '"' then "\\\""
  else if c = '\\' then "\\\\"
  else if c.val = 0x08 then "\\b"
  else if c.val = 0x09 then "\\t"
  else if c.val = 0x0A then "\\n"
  else if c.val = 0x0C then "\\f"
  else if c.val = 0x0D then "\\r"
  else if c.val < 0x20 then
    "\\u00" ++ String.singleton (Nat.digitChar (c.toNat / 16)) ++
      String.singleton (Nat.digitChar (c.toNat % 16))
  else String.singleton c

/-- A JSON string: `"`, the escape of each character (`jsonEscapeChar`), `"`
(`format_escaped_str`, `ser.rs` lines 2069–2077, with `begin_string` and `end_string`, lines
1735–1751). Map keys are written the same way (`MapKeySerializer::serialize_str`, `ser.rs` line
804). -/
def jsonStringText (s : String) : String :=
  "\"" ++ String.join (s.toList.map jsonEscapeChar) ++ "\""

/-- A JSON number (`Serialize for Number` without `arbitrary_precision`, `number.rs` lines
378–389): a non-negative integer in decimal (`write_u64`, `itoa`, `ser.rs` lines 1655–1663), a
negative integer in decimal with `-` (`write_i64`, lines 1600–1608), a float by
`f64JsonText` (its text, at most `f64JsonTextMaxBytes` bytes). -/
def jsonNumberText : serde_json.number.Number → String
  | .posInt u => toString u.val
  | .negInt i => toString i.val
  | .float f => (f64JsonText f).val

mutual
/-- **Compact JSON text of a `serde_json::Value`**: what `<Value as Display>::fmt` writes without
the `#` flag (`value/mod.rs` lines 222–283: `ser::to_writer` with the `CompactFormatter`,
`ser.rs` lines 2177–2184) for `Serialize for Value` (`value/ser.rs` lines 11–35): `null`,
`true`/`false` (`write_null`, `write_bool`, `ser.rs` lines 1544–1561), the number
(`jsonNumberText`), the string (`jsonStringText`), an array as `[` and its items separated by
`,` and `]`, an object as `{` and its entries `key:value` separated by `,` and `}`, in the order of
the map (`serialize_seq`, `serialize_map` and the `Compound` impls, `ser.rs` lines 284–370 and
482–680, with `begin_array_value`, `begin_object_key` and `begin_object_value` of the compact
formatter (the trait defaults; `impl Formatter for CompactFormatter {}`, `ser.rs` line 1941)
writing `,` before every item but the first and `:` before a value, lines 1822–1918);
no whitespace. The order of an object's entries is the model's `entries`, ascending by key (the
`BTreeMap` of `serde_json::Map` without `preserve_order`, `map.rs` lines 1055–1063 iterate
`self.map.iter()`). -/
def jsonText : serde_json.value.Value → String
  | .Null => "null"
  | .Bool b => if b then "true" else "false"
  | .Number n => jsonNumberText n
  | .String s => jsonStringText s
  | .Array ⟨⟨_, l, _⟩⟩ => "[" ++ ",".intercalate (jsonItems l) ++ "]"
  | .Object ⟨es⟩ => "{" ++ ",".intercalate (jsonMembers es) ++ "}"

/-- The texts of the items of an array, in order (`jsonText` of each). -/
def jsonItems : {n : Nat} → Aeneas.Data.ListN.ListN serde_json.value.Value n → List String
  | _, .nil => []
  | _, .cons v vs => jsonText v :: jsonItems vs

/-- The texts `key:value` of the entries of an object, in order. -/
def jsonMembers : List (String × serde_json.value.Value) → List String
  | [] => []
  | (k, v) :: es => (jsonStringText k ++ ":" ++ jsonText v) :: jsonMembers es
end

/-- **Outcome of `serde_json::from_value`** (opaque): `serdeJsonFromValue inst v` is what
`serde_json::from_value::<T>(v)` returns for the `DeserializeOwned` instance `inst` of `T`
(`value/mod.rs` lines 1064–1069: `T::deserialize(value)` on the owned-`Value` deserializer,
`value/de.rs` line 282 onward): `Ok` of the value it builds or `Err` of a `serde_json` error.
Opaque because it depends on the `Deserialize` impl of the caller's type `T` (arbitrary code) and
on `serde_json`'s deserializer, neither of which is translated (plan Section 4). A function of
`inst` and the value, so it assumes a deterministic `Deserialize` impl without side effects; stated
exception: an impl that is non-deterministic or has side effects. A separate constant from
`decodeImplementationOwned` (an `Option` of one type, decision ID3) and from `serdeJsonFromSlice`
(the slice parser, different code). -/
noncomputable opaque serdeJsonFromValue {T : Type} (inst : serde_core.de.DeserializeOwned T)
    (v : serde_json.value.Value) : core.result.Result T serde_json.error.Error :=
  core.result.Result.Err (Classical.choice inferInstance)

/-- **Outcome of `serde_json::from_str`** (opaque): `serdeJsonFromStr inst s` is what
`serde_json::from_str::<T>(s)` returns for the `Deserialize` instance `inst` of `T` and the
string with UTF-8 bytes `s` (`de.rs` lines 2829–2834: `from_trait(read::StrRead::new(s))`,
lines 2627–2638, `T::deserialize` on a string deserializer, then `Deserializer::end`, which
rejects trailing non-whitespace). Opaque for the reasons of `serdeJsonFromValue`, with the same
stated exception. A separate constant from `serdeJsonFromSlice`: `StrRead` and `SliceRead` are
different readers (`read.rs`), and their agreement on UTF-8 input is not assumed. -/
noncomputable opaque serdeJsonFromStr {T : Type} (inst : serde_core.de.Deserialize T)
    (s : List Std.U8) : core.result.Result T serde_json.error.Error :=
  core.result.Result.Err (Classical.choice inferInstance)

end ExtModel

/-- [serde_json::value::from_value]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/value/mod.rs', lines 1064:0-1066:24
    Name pattern: [serde_json::value::from_value]
    Visibility: public

**Model:** `ok (serdeJsonFromValue inst value)`, an opaque outcome. Stated exceptions: the model
claims that the call returns; a `Deserialize` impl of the caller's type that panics, aborts or does
not terminate is not modelled (derived impls and `serde_json`'s own code return an `Err` instead
of panicking), nor a stack overflow on a deeply nested value (the owned-`Value` deserializer has
no recursion limit). -/
@[rust_fun "serde_json::value::from_value"]
noncomputable def serde_json.value.from_value {T : Type}
    (serde_coredeDeserializeOwnedInst : serde_core.de.DeserializeOwned T)
    (value : serde_json.value.Value) : Result (core.result.Result T serde_json.error.Error) :=
  ok (ExtModel.serdeJsonFromValue serde_coredeDeserializeOwnedInst value)

/-- [serde_json::de::from_str]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/de.rs', lines 2829:0-2831:27
    Name pattern: [serde_json::de::from_str]
    Visibility: public

**Model:** `ok (serdeJsonFromStr inst s.val)`, an opaque outcome of the bytes of the string. Stated
exceptions as for `serde_json::from_slice`: the model claims that the call returns (a panicking or
non-terminating `Deserialize` impl of the caller's type is not modelled; `serde_json`'s recursion
limit of 128 nested levels turns deep input into `Err`, `de.rs` `check_recursion!`). -/
@[rust_fun "serde_json::de::from_str"]
noncomputable def serde_json.de.from_str {T : Type}
    (serde_coredeDeserializeInst : serde_core.de.Deserialize T) (s : Str) :
    Result (core.result.Result T serde_json.error.Error) :=
  ok (ExtModel.serdeJsonFromStr serde_coredeDeserializeInst s.val)

/-- [rmcp::model::prim::value_to_string] (patch 19, hunk H1: the original `value.to_string()` of
`CallToolResult::structured` (D04) and `CallToolResult::structured_error` (D05)).
    Source: 'crates/rmcp/src/model.rs', lines 3784:4-3786:5

**Model:** `ExtModel.jsonText value` (the compact JSON text), with `ExtModel.growString` for the
capacity-overflow panic of a text longer than `isize::MAX` bytes (size convention). `to_string` is
`ToString` for `T: Display` (`alloc/src/string.rs` lines 3013–3018 and 3026–3039: a new `String`,
a `Formatter` with default options, so `alternate()` is false, and `Display::fmt`, whose error
would panic with "a Display implementation returned an error unexpectedly"); `Display for Value`
returns an error only if the serializer or the final flush of its 128-byte buffer does (1.0.157
`value/mod.rs` lines 238–253 and 282), neither of which happens for a `Value` written into a
`String` (the writer never fails, every map key is a string, and a `Number` float is finite).
`ToString` has no specialisation for `Value`. -/
def model.prim.value_to_string (value : serde_json.value.Value) : Result String :=
  ExtModel.growString (ExtModel.jsonText value)

/-- [rmcp::model::prim::null_value] (patch 19, hunk T1: the original `serde_json::Value::Null` of
`CallToolResult::into_typed` (D07)).
    Source: 'crates/rmcp/src/model.rs', lines 3788:4-3790:5

**Model:** `ok Value.Null`, the unit variant of the mirror of the Rust enum (it never fails: a
unit variant needs no allocation). -/
def model.prim.null_value : Result serde_json.value.Value :=
  ok serde_json.value.Value.Null

/-! ## `model.rs` request/notification parameter builders (RP01–RP43, translation patch 20)

External functions reached by the targets RP01–RP43 of `crates/rmcp/src/model.rs` (first half of
the request and notification parameter builders: `PaginatedRequestParams`,
`ProgressNotificationParam`, the `paginated_result!` expansions `ListResourcesResult`,
`ListResourceTemplatesResult`, `ListPromptsResult`, `ReadResourceRequestParams`,
`ReadResourceResult`, `SubscribeRequestParams`, `UnsubscribeRequestParams`,
`ResourceUpdatedNotificationParam`, `SubscriptionsListenResultMeta`, `SubscriptionsListenResult`,
`SubscriptionsAcknowledgedNotificationParams`, `GetPromptRequestParams`, `SetLevelRequestParams`,
`LoggingMessageNotificationParam`; RP23–RP25 `SubscriptionsListenResultMeta::{new,
subscription_id, set_subscription_id}` through hunks S1 and S2 of translation patch 20, RP29
`SubscriptionsListenResult::complete` through RP23, RP26 and RP27
`SubscriptionsListenResultMeta::{server_info, set_server_info}` through the patch-17 helpers, every
other target `ORIGINAL`): the two `model::prim` wrappers that patch 20 adds. The other functions
the targets reach have models already or come from the Aeneas library: `Vec::default` (modelled
as `Vec::new`, `alloc.vec.Vec.Insts.CoreDefaultDefault.default` above; the `Default` of the three
paginated results), `MetaObject::new` (Y01), `str::to_owned`, the `Deref`/`DerefMut`
of `MetaObject` (translated), `Map::get` with `Q = str` and `Map::insert` of
`serde_json::Map<String, Value>`, `Option::and_then` (RP24), the patch-17 wrappers
`model.prim.implementation_from_value` and `model.prim.implementation_to_value` (RP26, RP27), and
the caller's `Into<String>` instances (RP04, RP13, RP16, RP20–RP22, RP36, RP40, RP43). The `f64`
fields of `ProgressNotificationParam` (`progress`, `total`) are only moved (`F64` is abstract,
decision XD3; as OD5). Two exact models, both reusing the reviewed `NumberOrString` codecs of
patch 09 (decision YD1): `model.prim.request_id_to_value` is `ExtModel.encodeNumberOrString` and
`model.prim.request_id_from_value` is `ExtModel.decodeNumberOrString` (human decision RPD1,
2026-12-04: patch 20 and these models adopted as drafted; RPD2, RPD3: scope RP01–RP43, the `Deref`
and `DerefMut` impls of `SubscriptionsListenResultMeta` not targets; lead decision RPD4: RP26, RP27
linkage patch-17). No new `opaque` constant, no axiom.

Stated exceptions (as for the `RequestId` codecs of patch 09; for `formal/docs/TRUSTED_BASE.md`,
"Stated exceptions of the external models", at the cycle's records stage): `RequestId::deserialize`
on a `&Value` first deserializes a copy of the whole value, and a stack overflow on a deeply nested
value under the subscription-id key is not modelled (it aborts the process), nor is one when that
copy, or a value replaced by `Map::insert` in RP25 or RP27, is dropped (`serde_json 1.0.157` has no
iterative `Drop` for `Value`). Crates cited: `serde_json 1.0.157`, `serde_core 1.0.230` (pinned);
`rust-src` of `nightly-2026-11-25`; `rmcp` sources at `7caec76`. -/

/-- [rmcp::model::prim::request_id_to_value] (patch 20, hunk S1: the original
`subscription_id.into_json_value()` of `SubscriptionsListenResultMeta::new` (RP23) and
`SubscriptionsListenResultMeta::set_subscription_id` (RP25)).
    Source: 'crates/rmcp/src/model.rs', lines 3792:4-3794:5

**Model:** `ExtModel.encodeNumberOrString subscription_id`. `NumberOrString::into_json_value`
(`crates/rmcp/src/model.rs` lines 314–319 at `7caec76`) builds `Value::Number(Number::from(n))`
for `Number(n)` (`ExtModel.numberOfI64`, `serde_json 1.0.157` `number.rs` lines 768–797) and
`Value::String(s.to_string())` for `String(s)` with `s : Arc<str>`: `ToString` of `Arc<str>` is
the generic `spec_to_string` (`rust-src` `alloc/src/string.rs` lines 3026–3041: a new `String` and
a `Formatter` with default options; the `str` specialisations, lines 3160–3194, do not cover
`Arc<str>`), `Display for Arc<T>` delegates to the `str` (`alloc/src/rcs/arc.rs` lines 3882–3886),
and `Display for str` is `f.pad(self)` (`core/src/fmt/mod.rs` lines 2965–2969), whose fast path
without width or precision is `write_str(s)` (lines 1977–1981): the same text as the
`str::to_owned` of `ExtModel.encodeNumberOrString`, and the `expect` never panics (writing into a
`String` never fails). Only the allocation pattern differs (growth instead of one exact
allocation); neither fails (a Rust `str` has at most `isize::MAX` bytes, memory convention).
This is the value that `serde_json::to_value` gives for a `NumberOrString` (`encode_request_id` of
patch 09); their agreement is tested (`rp20_external_models_request_id` of patch 02), not
assumed. -/
def model.prim.request_id_to_value (subscription_id : model.NumberOrString) :
    Result serde_json.value.Value :=
  ExtModel.encodeNumberOrString subscription_id

/-- [rmcp::model::prim::request_id_from_value] (patch 20, hunk S2: the original
`RequestId::deserialize(value).ok()` of the closure of
`SubscriptionsListenResultMeta::subscription_id` (RP24)).
    Source: 'crates/rmcp/src/model.rs', lines 3796:4-3798:5

**Model:** `ExtModel.decodeNumberOrString value`, the reviewed model of the same expression on the
same `&Value` deserializer (`model.meta.prim.decode_request_id` of patch 09;
`NumberOrString::deserialize`, `crates/rmcp/src/model.rs` lines 361–390 at `7caec76`): an `i64`
from `PosInt` up to `i64::MAX`, `NegInt`, or an integral float below `2^53` in magnitude
(`ExtModel.f64IntegralToI64`, opaque), a `String` from `Value::String`, `None` for every other
value. -/
def model.prim.request_id_from_value (value : serde_json.value.Value) :
    Result (Option model.NumberOrString) :=
  ExtModel.decodeNumberOrString value

/-! ## `model.rs` second half (MH01–MH39, translation patch 21)

External functions reached by the targets MH01–MH39 of `crates/rmcp/src/model.rs` (upstream lines
3833–5164: `Root`, `ListRootsResult`, `TryFrom<ElicitRequestParamsWire>` for
`ElicitRequestParams`, `ElicitResult`, `ListToolsResult`, `GetPromptResult`, `GetTaskParams`,
`UpdateTaskParams`, `CancelTaskParams`, `TaskStatusNotificationParams`, `ListSkillsResult`,
`GetSkillRequestParams`, `ReadResourceDirectoryRequestParams`, `ClientRequest::method`,
`ClientResult::empty`, `ServerResult::{empty, task_ack, strip_result_type_for_legacy_peer,
fill_missing_cache_hints}` and the two `TryInto<CancelledNotification>` of `ServerNotification` and
`ClientNotification` (MH38, MH39); human decision MHD1, 2026-12-05: MH36
`strip_result_type_for_legacy_peer` through hunk T1 of translation patch 21, MH33
`ClientResult::empty` linkage `patch-18` through the type `CreateMessageResult` of hunk R1 (lead
decision MHD5), every other target `ORIGINAL`): one function of `Option`, `get_or_insert` (MH37
`fill_missing_cache_hints`). The other functions they reach have models already or come from the
Aeneas library: `Option::as_ref` and `Option::is_some_and` (MH36 through hunk T1, MH37),
`Option::take` (MH36 through hunk T1; library), `ResultType::is_complete` (translated),
`TaskAckResult::new` (MH35; translated, Q targets), the `Default` of `Vec` (MH10, MH23),
`Vec::new` (MH14; library), the `ConstString::as_str` default with the translated `VALUE`s and
`String::as_str` (MH32), and the caller's `Into<String>` instances (MH01, MH02, MH16–MH19, MH27,
MH29, MH30); MH38 and MH39 call no external function. Exact model (human decision MHD3,
2026-12-05), no `opaque` constant, no axiom. -/

/-- [core::option::{core::option::Option<T>}::get_or_insert]:
    Source: '/rustc/library/core/src/option.rs', lines 1753:4-1755:28
    Name pattern: [core::option::{core::option::Option<@T>}::get_or_insert]
    Visibility: public

**Model:** as the `get_or_insert_with` model with a closure returning `value`
(`self.get_or_insert_with(const || value)`, lines 1753–1758 in `rust-src` of `nightly-2026-11-25`,
and `get_or_insert_with`, lines 1807–1834): on `some x`, the payload `x` (`value` is dropped); on
`none`, `value`; in both cases the backward function stores the final value of the returned
mutable borrow as `some`. Never fails. Stated exception: the drop glue of the unused `value` on
`some x` is not modelled; the instantiations reached (`u64` and `CacheScope`, MH37) have none. -/
@[rust_fun "core::option::{core::option::Option<@T>}::get_or_insert"]
def core.option.Option.get_or_insert {T : Type _} (self : Option T) (value : T) :
    Result (T × (T → Option T)) :=
  match self with
  | some x => ok (x, fun x' => some x')
  | none => ok (value, fun x' => some x')

/-! ## `annotated.rs` builders (AN01–AN05, no translation patch)

The targets of `model/annotated.rs` (human decisions AND1–AND7, AND7a–AND7c, 2026-12-06; every
target `ORIGINAL`; AND1 `extension.rs` not covered, AND2 `Annotations::for_resource` not a target,
AND6 the derived `Default` AN05 a target) reach the opaque crate `chrono` (`chrono 0.4.46`, pinned
in `PINNED_DEPS`): AN03 `Annotations::with_timestamp` calls `DateTime::<Utc>::to_rfc3339` with the
instance `TimeZone for Utc`, AN04 `with_timestamp_now` calls `Utc::now` and then AN03. The
instance's methods `Clone`, `Offset::fix` and `TimeZone::{from_offset, offset_from_*}` have exact
models; its `Debug` model is total but not exact (it writes nothing, where chrono writes `Z`, as
`ParseIntError`'s; it is reached only as a field of the `TimeZone` instance AN03 passes to
`to_rfc3339`, through its `Offset` instance, and no target calls it); `to_rfc3339` calls `fix`
through the instance and then the opaque formatter `ExtModel.rfc3339` (AND3); `Utc::now` builds
the reading of `ExtModel.nowMs` (whole milliseconds) refined by the opaque
`ExtModel.nowSubmilliNanos` (the nanoseconds within that millisecond; AND4), so that the clock is
still one reading (the clock rule, extended by AND7, AND7a, AND7b and AND7c,
`formal/docs/TRUSTED_BASE.md`, "Review rules": only the statements listed at `ExtModel.nowMs`
mention `with_timestamp_now`, `Utc::now`, `nowMs`, `nowSubmilliNanos` or the `Defs` definition of
the `Utc::now` model value, each only with the conclusions stated there; that definition names only
`nowMs` and `nowSubmilliNanos` of these, and any other mention of it counts as a mention of both; no
statement relates two calls, and no statement states a law of `ExtModel.rfc3339`). AN01, AN02 and
AN05 call no external function except the `Default` of `Option` (AN05, an earlier model); AN02 only
moves its `F32` (float rule). The chrono types are plain structures (`Rmcp.TypesExternal`, AND5);
two `opaque` constants (`nowSubmilliNanos`, `rfc3339`; 37 → 39 in all), no axiom. -/

namespace ExtModel

/-- **Clock reading, sub-millisecond part** (opaque): the nanoseconds within the millisecond of
the one clock reading whose whole milliseconds are `nowMs`, that is
`Utc::now().timestamp_subsec_nanos() % 1_000_000` of the reading for which `nowMs` is
`Utc::now().timestamp_millis()` (`chrono-0.4.46/src/datetime/mod.rs` lines 231–234:
`timestamp() * 1000 + timestamp_subsec_millis()`). Its type bounds it by `1_000_000`.
Opaque because the clock is I/O (human decision AND4). With `nowMs` it is one reading, so
`Utc::now` and every reader of `now_ms` agree in the model (in Rust they are distinct readings).
Review rule: the clock rule as extended by human decisions AND7, AND7a, AND7b and AND7c
(`formal/docs/TRUSTED_BASE.md`, "Review rules"; the list is at `nowMs`): only the spec theorem
of AN04 `model.annotated.Annotations.with_timestamp_now` and its restatement and the step lemma
`chrono.offset.utc.Utc.now_spec` may mention it or the `Defs` definition of the `Utc::now` model
value, each only with the conclusions stated there; that definition names only `nowMs` and
`nowSubmilliNanos` of these. No statement has a premise or conclusion about its value, and none
relates two calls of `with_timestamp_now` or `Utc::now`. -/
opaque nowSubmilliNanos : {n : Nat // n < 1000000} := ⟨0, by decide⟩

/-- **RFC 3339 text** (opaque): `rfc3339 utc off` is the text that chrono's `write_rfc3339`
writes for the date and time `utc` (in UTC) shifted to local time by `off`
(`DateTime::to_rfc3339`, `chrono-0.4.46/src/datetime/mod.rs` lines 634–642: the local date and
time `overflowing_naive_local()`, i.e. `utc` plus `off` without a range check, and the offset;
`src/format/formatting.rs` lines 506–566 with `SecondsFormat::AutoSi` and `use_z = false`):
`YYYY-MM-DDTHH:MM:SS`, a year outside `0..=9999` with its sign and at least four digits
(`{year:+05}`), a leap second as second `60`, then `.` and 3, 6 or 9 digits when the nanoseconds
are not zero (the fewest that are exact), then the offset as `+HH:MM` or `-HH:MM` (`+00:00` for
UTC, never `Z`), its seconds rounded to the nearest minute, at most `23:59`
(`min((off + 30) / 60, 24 * 60 - 1)` of the absolute offset, `OffsetFormat::format` with
`OffsetPrecision::Minutes`, `formatting.rs` lines 412–418).
Opaque (human decision AND3): the calendar arithmetic and the decimal formatting are not modelled;
no statement states a law of it (no injectivity, length or format fact; human decision AND7); AN03
concludes only that the result is `self` with `last_modified := some (rfc3339 …)` (human decision
AND7c). -/
opaque rfc3339 : chrono.naive.datetime.NaiveDateTime → chrono.offset.fixed.FixedOffset → String

end ExtModel

/-- [chrono::offset::utc::{impl core::clone::Clone for chrono::offset::utc::Utc}::clone]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/offset/utc.rs', lines 43:15-43:20
    Name pattern: [chrono::offset::utc::{core::clone::Clone<chrono::offset::utc::Utc>}::clone]
    Visibility: public

**Model:** the value itself (the derived `Clone` of the unit struct `Utc`, `utc.rs` lines 43–52).
Exact. -/
@[rust_fun
  "chrono::offset::utc::{core::clone::Clone<chrono::offset::utc::Utc>}::clone"]
def chrono.offset.utc.Utc.Insts.CoreCloneClone.clone (self : chrono.offset.utc.Utc) :
    Result chrono.offset.utc.Utc :=
  ok self

/-- [chrono::offset::utc::{chrono::offset::utc::Utc}::now]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/offset/utc.rs', lines 95:4-95:33
    Name pattern: [chrono::offset::utc::{chrono::offset::utc::Utc}::now]
    Visibility: public

**Model:** `ok` of the `DateTime<Utc>` of the one clock reading: the timestamp
`nowMs / 1000` (floor division) and the sub-second nanoseconds
`(nowMs % 1000) * 1_000_000 + nowSubmilliNanos` (below `1_000_000_000`), the offset `Utc`.
`Utc::now` (`utc.rs` lines 95–99, the non-wasm branch) reads `SystemTime::now()`, takes the
duration since the Unix epoch and builds `DateTime::from_timestamp(secs, subsec_nanos)` with the
offset `Utc`; `nowMs` is that reading's `timestamp_millis()` (`timestamp() * 1000 +
timestamp_subsec_millis()`, `datetime/mod.rs` lines 231–234), so the timestamp and the
milliseconds of the sub-second part are recovered exactly and the rest is
`ExtModel.nowSubmilliNanos`. Environmental assumption (stated exception, not modelled, as at
`now_ms`): `Utc::now` panics if the system clock is before 1970 or outside chrono's range (lines
96–98: `expect("system time before Unix epoch")` and `from_timestamp(..).unwrap()`); the model
assumes a clock within that range. One reading for every call (in Rust each call reads the
clock anew), hence the clock rule as extended by human decisions AND7, AND7a, AND7b and AND7c
(`formal/docs/TRUSTED_BASE.md`, "Review rules"; the list is at `ExtModel.nowMs`): this model and
`model.annotated.Annotations.with_timestamp_now` itself are restricted, only the listed
statements mention them, each only with the conclusions stated there, and no statement relates
two calls. -/
@[rust_fun "chrono::offset::utc::{chrono::offset::utc::Utc}::now"]
def chrono.offset.utc.Utc.now :
    Result (chrono.datetime.DateTime chrono.offset.utc.Utc chrono.offset.utc.Utc) :=
  ok { dtUtc := { utcTimestamp := ExtModel.nowMs.val / 1000
                  utcSubsecNanos := (ExtModel.nowMs.val % 1000).toNat * 1000000
                    + ExtModel.nowSubmilliNanos.val }
       dtOffset := {} }

/-- [chrono::offset::utc::{impl core::fmt::Debug for chrono::offset::utc::Utc}::fmt]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/offset/utc.rs', lines 143:4-143:56
    Name pattern: [chrono::offset::utc::{core::fmt::Debug<chrono::offset::utc::Utc>}::fmt]
    Visibility: public

**Model (total, not exact; a stated exception, as `ParseIntError`'s `Debug`):** `Ok(())` and the
formatter unchanged; the text `Z` written (`write!(f, "Z")`, lines 142–146) is not modelled.
`core::fmt::Formatter` is opaque in the Aeneas library, so no exact model exists. It is reached
only as a field of the instance `Offset for Utc` (the `Debug` supertrait); no target calls it. -/
@[rust_fun
  "chrono::offset::utc::{core::fmt::Debug<chrono::offset::utc::Utc>}::fmt"]
def chrono.offset.utc.Utc.Insts.CoreFmtDebug.fmt (_self : chrono.offset.utc.Utc)
    (f : core.fmt.Formatter) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), f)

/-- [chrono::offset::utc::{impl chrono::offset::Offset for chrono::offset::utc::Utc}::fix]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/offset/utc.rs', lines 137:4-137:32
    Name pattern: [chrono::offset::utc::{chrono::offset::Offset<chrono::offset::utc::Utc>}::fix]
    Visibility: public

**Model:** the offset `0` (`FixedOffset::east_opt(0).unwrap()`, lines 136–140; `east_opt`
accepts `0`, `offset/fixed.rs` lines 62–68, so the `unwrap` never panics). Exact. -/
@[rust_fun
  "chrono::offset::utc::{chrono::offset::Offset<chrono::offset::utc::Utc>}::fix"]
def chrono.offset.utc.Utc.Insts.ChronoOffsetOffset.fix (_self : chrono.offset.utc.Utc) :
    Result chrono.offset.fixed.FixedOffset :=
  ok { offsetLocalMinusUtc := 0#i32 }

/-- [chrono::offset::utc::{impl chrono::offset::TimeZone<chrono::offset::utc::Utc> for chrono::offset::utc::Utc}::from_offset]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/offset/utc.rs', lines 117:4-117:39
    Name pattern: [chrono::offset::utc::{chrono::offset::TimeZone<chrono::offset::utc::Utc, chrono::offset::utc::Utc>}::from_offset]
    Visibility: public

**Model:** `Utc` (lines 117–119). Exact. -/
@[rust_fun
  "chrono::offset::utc::{chrono::offset::TimeZone<chrono::offset::utc::Utc, chrono::offset::utc::Utc>}::from_offset"]
def chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.from_offset
    (_state : chrono.offset.utc.Utc) : Result chrono.offset.utc.Utc :=
  ok {}

/-- [chrono::offset::utc::{impl chrono::offset::TimeZone<chrono::offset::utc::Utc> for chrono::offset::utc::Utc}::offset_from_local_date]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/offset/utc.rs', lines 121:4-121:80
    Name pattern: [chrono::offset::utc::{chrono::offset::TimeZone<chrono::offset::utc::Utc, chrono::offset::utc::Utc>}::offset_from_local_date]
    Visibility: public

**Model:** `LocalResult::Single(Utc)` (lines 121–123; `MappedLocalTime` is an alias of
`LocalResult`, `offset/mod.rs` line 77). Exact. -/
@[rust_fun
  "chrono::offset::utc::{chrono::offset::TimeZone<chrono::offset::utc::Utc, chrono::offset::utc::Utc>}::offset_from_local_date"]
def chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_local_date
    (_self : chrono.offset.utc.Utc) (_local : chrono.naive.date.NaiveDate) :
    Result (chrono.offset.LocalResult chrono.offset.utc.Utc) :=
  ok (chrono.offset.LocalResult.Single {})

/-- [chrono::offset::utc::{impl chrono::offset::TimeZone<chrono::offset::utc::Utc> for chrono::offset::utc::Utc}::offset_from_local_datetime]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/offset/utc.rs', lines 124:4-124:88
    Name pattern: [chrono::offset::utc::{chrono::offset::TimeZone<chrono::offset::utc::Utc, chrono::offset::utc::Utc>}::offset_from_local_datetime]
    Visibility: public

**Model:** `LocalResult::Single(Utc)` (lines 124–126). Exact. -/
@[rust_fun
  "chrono::offset::utc::{chrono::offset::TimeZone<chrono::offset::utc::Utc, chrono::offset::utc::Utc>}::offset_from_local_datetime"]
def chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_local_datetime
    (_self : chrono.offset.utc.Utc) (_local : chrono.naive.datetime.NaiveDateTime) :
    Result (chrono.offset.LocalResult chrono.offset.utc.Utc) :=
  ok (chrono.offset.LocalResult.Single {})

/-- [chrono::offset::utc::{impl chrono::offset::TimeZone<chrono::offset::utc::Utc> for chrono::offset::utc::Utc}::offset_from_utc_date]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/offset/utc.rs', lines 128:4-128:59
    Name pattern: [chrono::offset::utc::{chrono::offset::TimeZone<chrono::offset::utc::Utc, chrono::offset::utc::Utc>}::offset_from_utc_date]
    Visibility: public

**Model:** `Utc` (lines 128–130). Exact. -/
@[rust_fun
  "chrono::offset::utc::{chrono::offset::TimeZone<chrono::offset::utc::Utc, chrono::offset::utc::Utc>}::offset_from_utc_date"]
def chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_utc_date
    (_self : chrono.offset.utc.Utc) (_utc : chrono.naive.date.NaiveDate) :
    Result chrono.offset.utc.Utc :=
  ok {}

/-- [chrono::offset::utc::{impl chrono::offset::TimeZone<chrono::offset::utc::Utc> for chrono::offset::utc::Utc}::offset_from_utc_datetime]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/offset/utc.rs', lines 131:4-131:67
    Name pattern: [chrono::offset::utc::{chrono::offset::TimeZone<chrono::offset::utc::Utc, chrono::offset::utc::Utc>}::offset_from_utc_datetime]
    Visibility: public

**Model:** `Utc` (lines 131–133). Exact. -/
@[rust_fun
  "chrono::offset::utc::{chrono::offset::TimeZone<chrono::offset::utc::Utc, chrono::offset::utc::Utc>}::offset_from_utc_datetime"]
def chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.offset_from_utc_datetime
    (_self : chrono.offset.utc.Utc) (_utc : chrono.naive.datetime.NaiveDateTime) :
    Result chrono.offset.utc.Utc :=
  ok {}

/-- [chrono::datetime::{chrono::datetime::DateTime<Tz, Clause0_Offset>}::to_rfc3339]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/chrono-0.4.46/src/datetime/mod.rs', lines 634:4-634:38
    Name pattern: [chrono::datetime::{chrono::datetime::DateTime<@Tz, @Clause0_Offset>}::to_rfc3339]
    Visibility: public

**Model:** `off`, the `fix` of the stored offset through the instance (`Offset::fix`; Rust
`self.offset.fix()`, `datetime/mod.rs` lines 590 and 638), then
`ok (ExtModel.rfc3339 self.dtUtc off)`. `to_rfc3339` (lines 634–642) computes
`overflowing_naive_local()` (`self.datetime.overflowing_add_offset(self.offset.fix())`, lines
589–591) and `self.offset.fix()` again, then `write_rfc3339(..., SecondsFormat::AutoSi, false)`
into a `String` and `expect`s success. The `expect` never panics: writing to a `String` never
fails (`impl fmt::Write for String`, `/rustc/library/alloc/src/string.rs` lines 3588–3600:
`write_str` and `write_char` push and return `Ok(())`, so `write!` into it fails only if a
`Display` impl does, and the integer `Display` impls (the `i32` year, `format/formatting.rs`
line 519; the `u32` fraction digits, lines 549–553) cannot fail), and the only other `Err` of
`write_rfc3339` (`formatting.rs` lines 506–566, with `OffsetFormat::format`, lines 395–471) is
`write_hundreds` with `n ≥ 100` (lines 616–625, the check at 617–619), unreachable
for chrono values: it receives the century and the year within the century (a year in `0..=9999`),
the month, the day, the hour, the minute, the second (at most `60`, a leap second), and the offset's
hours and minutes (`|local_minus_utc| < 86_400`, `offset/fixed.rs` lines 62–68, so at most `23`
hours after rounding), all below `100`. The two `fix` calls are one in the model: the instance
reached (`Offset for Utc`) has the exact, pure model `ok 0` above, so calling it once or twice is
the same. Stated exceptions: the text is the opaque `ExtModel.rfc3339`; the allocation of the
`String` (capacity 32) is not modelled. -/
@[rust_fun
  "chrono::datetime::{chrono::datetime::DateTime<@Tz, @Clause0_Offset>}::to_rfc3339"]
def chrono.datetime.DateTime.to_rfc3339 {Tz : Type} {Clause0_Offset : Type}
    (offsetTimeZoneInst : chrono.offset.TimeZone Tz Clause0_Offset)
    (self : chrono.datetime.DateTime Tz Clause0_Offset) : Result String := do
  let off ← offsetTimeZoneInst.OffsetInst.fix self.dtOffset
  ok (ExtModel.rfc3339 self.dtUtc off)

/-! ## `handler/server` tool names, version negotiation and result conversions (HS01–HS15,
translation patch 22)

External functions reached by the targets of human decision HSD1 (2026-12-07, scope B): HS01
`validate_and_warn_tool_name`, HS02 `validate_tool_name` and HS03 `ToolNameValidationResult::new`
of `crates/rmcp/src/handler/server/tool_name_validation.rs`; HS04 `negotiate_protocol_version` of
`crates/rmcp/src/service/server.rs` with its helpers HS04a–HS04d (`fallback_version`,
`newest_version_with_initialize`, `newest_index_with_initialize`, `is_newer_with_initialize`, new
functions of patch 22); HS05 `ErrorData::unsupported_protocol_version` of `model.rs`; HS06–HS10
the five sync `IntoCallToolResult` impls and HS11–HS14 the four sync `IntoGetPromptResult` impls;
HS15 `into_tool_argument_error` of `router/tool.rs`. HS03 and HS06–HS14 are `ORIGINAL`; HS01,
HS02, HS04, HS04a–HS04d, HS05 and HS15 go through translation patch 22 (hunks V1, S1–S3, J1, R1;
HSD2).

Patch 22 adds three private `prim` modules and a function to the module `prim` of `model.rs`, whose
functions (`Source:` lines refer to the patched copy, patch 22 on top of patches 01–21) are opaque
in the translation and modelled here: the `str` tests with a `char` pattern and the two messages of
`validate_tool_name` (`tool_name_validation::prim`), the `json!` value of
`unsupported_protocol_version` (`model::prim`), the `&str` prefix test of `into_tool_argument_error`
(`router::tool::prim`) and three event functions
(`tool_name_validation::prim::issue_tool_name_warning`, `server::prim::{warn_no_initialize_version,
debug_fallback}`). The other functions reached are of the standard library: `Clone` and `PartialEq`
of `Cow` (the derived `Clone` and `PartialEq` of `ProtocolVersion`), the two `From` impls between
`&str`, `Cow<str>` and `String` (`From<&str> for Cow<str>` in HS05 and HS10, `From<Cow<str>> for
String` in HS15), and `Result::and_then` (HS14).

Two `opaque` constants (human decision HSD3; 39 → 41 in all): the invalid-characters warning
`ExtModel.toolNameInvalidCharsMessage` and the error data `ExtModel.unsupportedProtocolVersionData`.
No-content rule (HSD3): no statement states or depends on their values (no premise or conclusion
about them beyond naming them as the value returned). Every other model is exact. Stated exceptions:
the `tracing` side effects of the three event functions are not modelled (they return `()`; their
callsite metadata other than the target differs from upstream, HSD6), and the invalid-characters
warning is one fixed text per name, while Rust lists the characters in the iteration order of a
`HashSet` with a fresh `RandomState`, so its text can vary between calls (as `ExtModel.randomState`,
HSD8), and `invalid_chars_message` never fails, while Rust's `RandomState::new` panics if the
operating system's random source fails (as `HashMap::new`, exception (N), accepted for HS01 and HS02
on 2026-12-08). The stack depth of the recursion of hunk S3 is a stated exception of patch 22 (its
header, "Limits"; TRUSTED_BASE, "Stated exceptions of the external models"), not of these models
(HSD5a). No axiom. -/

namespace ExtModel

/-- Whether a byte is one of the characters `validate_tool_name` allows: `A`–`Z` (65–90), `a`–`z`
(97–122), `0`–`9` (48–57), `.` (46), `_` (95) and `-` (45) (the set
`"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-"` of
`tool_name_validation::prim::invalid_chars_message`). -/
def toolNameAllowedByte (b : Std.U8) : Bool :=
  (65 ≤ b.val && b.val ≤ 90) || (97 ≤ b.val && b.val ≤ 122) || (48 ≤ b.val && b.val ≤ 57) ||
    b.val == 46 || b.val == 95 || b.val == 45

/-- **Invalid-characters warning** (opaque, human decisions HSD3, HSD8): the text
`Tool name contains invalid characters: "c1", "c2", …` that `validate_tool_name` pushes for a
name (given by its UTF-8 bytes) with a character outside the allowed set, listing each such
character once (`tool_name_validation::prim::invalid_chars_message`). Opaque because Rust lists
the characters in the iteration order of a `HashSet` built with a fresh `RandomState` (random
per call), and formats them with `format!`, which has no exact model (`core::fmt::Arguments` is
`Unit` in the Aeneas library). The model makes it one fixed text per name (as
`ExtModel.randomState`, HSD8); Rust's text can vary between calls. No-content rule: no
statement states or depends on its value (its length, its prefix, the characters it lists, or
equality between two names); a statement only names it as the warning returned. -/
opaque toolNameInvalidCharsMessage : List Std.U8 → String

/-- **Unsupported protocol version data** (opaque, human decision HSD3): the
`serde_json::Value` that `ErrorData::unsupported_protocol_version` stores as `data`, the object
`{"requested": requested, "supported": supported}` built by `json!` (`model::prim::
unsupported_protocol_version_data`; `ProtocolVersion` serializes as its string, so `to_value`
does not fail and the `unwrap` of `json!` does not panic). No-content rule: no statement states or
depends on its value (no field, no shape, no relation between two calls); a statement only names
it as the data returned. The default `Value::Null` only makes the type inhabited. -/
opaque unsupportedProtocolVersionData :
    model.ProtocolVersion → List model.ProtocolVersion → serde_json.value.Value :=
  fun _ _ => serde_json.value.Value.Null

end ExtModel

/-- [core::result::{core::result::Result<T, E>}::and_then]:
    Source: '/rustc/library/core/src/result.rs', lines 1481:4-1483:64
    Name pattern: [core::result::{core::result::Result<@T, @E>}::and_then]
    Visibility: public

**Model:** the body (lines 1481–1489 in `rust-src` of `nightly-2026-11-25`): `op(t)` through the
`FnOnce` instance for `Ok(t)` (its failure propagates), `Err(e)` for `Err(e)`. Exact. Written with
`Aeneas.Std.Result.ok` (ordering note above). -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::and_then"]
def core.result.Result.and_then {T : Type} {E : Type} {U : Type} {F : Type}
    (opsfunctionFnOnceFTupleTResultInst : core.ops.function.FnOnce F T (core.result.Result U E))
    (self : core.result.Result T E) (op : F) : Result (core.result.Result U E) :=
  match self with
  | core.result.Result.Ok t => opsfunctionFnOnceFTupleTResultInst.call_once op t
  | core.result.Result.Err e => Aeneas.Std.Result.ok (core.result.Result.Err e)

/-- [alloc::borrow::{impl core::clone::Clone for alloc::borrow::Cow<'_0, B, Clause0_Owned>}::clone]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 197:4-197:27
    Name pattern: [alloc::borrow::{core::clone::Clone<alloc::borrow::Cow<'0, @B, @Clause0_Owned>>}::clone]
    Visibility: public

**Model:** the body (lines 197–205): `Borrowed(b) ↦ Borrowed(b)`; `Owned(o) ↦ Owned(o.borrow()
.to_owned())` through the `Borrow` and `ToOwned` of the `ToOwned` instance (their failure
propagates). Exact. For `ProtocolVersion` (`Cow<'static, str>`) the instance is `ToOwned` of
`str`, whose `to_owned` model returns the same text. -/
@[rust_fun
  "alloc::borrow::{core::clone::Clone<alloc::borrow::Cow<'0, @B, @Clause0_Owned>>}::clone"]
def alloc.borrow.Cow.Insts.CoreCloneClone.clone {B : Type} {Clause0_Owned : Type}
    (ToOwnedInst : alloc.borrow.ToOwned B Clause0_Owned)
    (self : alloc.borrow.Cow B Clause0_Owned) : Result (alloc.borrow.Cow B Clause0_Owned) :=
  match self with
  | alloc.borrow.Cow.Borrowed b => ok (alloc.borrow.Cow.Borrowed b)
  | alloc.borrow.Cow.Owned o => do
    let b ← ToOwnedInst.coreborrowBorrowInst.borrow o
    let o' ← ToOwnedInst.to_owned b
    ok (alloc.borrow.Cow.Owned o')

/-- [alloc::borrow::{impl core::cmp::PartialEq<alloc::borrow::Cow<'b, C, Clause2_Owned>> for alloc::borrow::Cow<'a, B, Clause1_Owned>}::eq]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 392:4-392:44
    Name pattern: [alloc::borrow::{core::cmp::PartialEq<alloc::borrow::Cow<'a, @B, @Clause1_Owned>, alloc::borrow::Cow<'b, @C, @Clause2_Owned>>}::eq]
    Visibility: public

**Model:** the body (lines 386–395: `PartialEq::eq(&**self, &**other)`): both sides dereferenced
with the `Deref` model of `Cow` (`alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref`), then compared
with the `PartialEq<C>` instance of `B`; every failure propagates. Exact. -/
@[rust_fun
  "alloc::borrow::{core::cmp::PartialEq<alloc::borrow::Cow<'a, @B, @Clause1_Owned>, alloc::borrow::Cow<'b, @C, @Clause2_Owned>>}::eq"]
def alloc.borrow.Cow.Insts.CoreCmpPartialEqCow.eq {B : Type _} {C : Type _} {Clause1_Owned : Type _}
    {Clause2_Owned : Type _} (corecmpPartialEqInst : core.cmp.PartialEq B C)
    (ToOwnedInst : alloc.borrow.ToOwned B Clause1_Owned)
    (ToOwnedInst1 : alloc.borrow.ToOwned C Clause2_Owned)
    (self : alloc.borrow.Cow B Clause1_Owned) (other : alloc.borrow.Cow C Clause2_Owned) :
    Result Bool := do
  let a ← alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref ToOwnedInst self
  let b ← alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref ToOwnedInst1 other
  corecmpPartialEqInst.eq a b

/-- [alloc::string::{impl core::convert::From<alloc::borrow::Cow<'a, str, alloc::string::String>> for alloc::string::String}::from]:
    Source: '/rustc/library/alloc/src/string.rs', lines 3442:4-3442:38
    Name pattern: [alloc::string::{core::convert::From<alloc::string::String, alloc::borrow::Cow<'a, str, alloc::string::String>>}::from]
    Visibility: public

**Model:** `s.into_owned()` (lines 3442–3444) with the `ToOwned` of `str`: `Borrowed(b)` gives the
`str::to_owned` model of `b` (`Str.Insts.AllocBorrowToOwnedString.to_owned`; `fail undef` only
for bytes that are not UTF-8, which no Rust `&str` is), `Owned(o)` gives `o`. Exact (the
`into_owned` model `alloc.borrow.Cow.into_owned` with that instance, unfolded: the instance is
defined in the translation, after this file). -/
@[rust_fun
  "alloc::string::{core::convert::From<alloc::string::String, alloc::borrow::Cow<'a, str, alloc::string::String>>}::from"]
def alloc.string.String.Insts.CoreConvertFromCowAStrString.from
    (s : alloc.borrow.Cow Str String) : Result String :=
  match s with
  | alloc.borrow.Cow.Borrowed b => Str.Insts.AllocBorrowToOwnedString.to_owned b
  | alloc.borrow.Cow.Owned o => ok o

/-- [alloc::string::{impl core::convert::From<&'a str> for alloc::borrow::Cow<'a, str, alloc::string::String>}::from]:
    Source: '/rustc/library/alloc/src/string.rs', lines 3463:4-3463:39
    Name pattern: [alloc::string::{core::convert::From<alloc::borrow::Cow<'a, str, alloc::string::String>, &'a str>}::from]
    Visibility: public

**Model:** `Cow::Borrowed(s)` (lines 3463–3465). Exact; never fails. -/
@[rust_fun
  "alloc::string::{core::convert::From<alloc::borrow::Cow<'a, str, alloc::string::String>, &'a str>}::from"]
def alloc.borrow.CowAStrString.Insts.CoreConvertFromSharedAStr.from (s : Str) :
    Result (alloc.borrow.Cow Str String) :=
  ok (alloc.borrow.Cow.Borrowed s)

/-- [rmcp::handler::server::router::tool::prim::starts_with] (patch 22, hunk R1: the original
`error.message.starts_with(TOOL_ARGUMENT_DESERIALIZATION_ERROR_PREFIX)` of HS15).
    Source: 'crates/rmcp/src/handler/server/router/tool.rs', lines 160:4-162:5

**Model:** whether the bytes of `pre` are a prefix of the bytes of `message`
(`message.starts_with(prefix)` with a `&str` pattern: `core/src/str/mod.rs` lines 1440–1442,
`pat.is_prefix_of(self)`, and `core/src/str/pattern.rs` lines 1030–1032:
`haystack.as_bytes().starts_with(self.as_bytes())`). Defined on every `Str`; exact. -/
def handler.server.router.tool.prim.starts_with (message : Str) (pre : Str) : Result Bool :=
  ok (decide (pre.val <+: message.val))

/-- [rmcp::handler::server::tool_name_validation::prim::too_long_message] (patch 22, hunk V1: the
original `format!("Tool name exceeds maximum length of 128 characters (current: {})",
name.len())` of HS02).
    Source: 'crates/rmcp/src/handler/server/tool_name_validation.rs', lines 104:4-109:5

**Model:** the literal text with `len` in decimal (`Display for usize`, generated by
`impl_Display!` of `core/src/fmt/num.rs`, lines 121–151 and 622 in `rust-src` of
`nightly-2026-11-25`: `f.pad_integral(true, "", digits)`, the decimal digits with no sign and no
padding), which is Lean's `toString` of a `Nat`, as `model.prim.too_many_values_message` (patch
15). The result has at most 82 bytes (the 61-byte prefix, at most 20 digits, `)`), so no
capacity panic. Exact. -/
def handler.server.tool_name_validation.prim.too_long_message (len : Std.Usize) :
    Result String :=
  ok ("Tool name exceeds maximum length of 128 characters (current: " ++ toString len.val ++ ")")

/-- [rmcp::handler::server::tool_name_validation::prim::contains] (patch 22, hunk V1: the
original `name.contains(' ')` and `name.contains(',')` of HS02).
    Source: 'crates/rmcp/src/handler/server/tool_name_validation.rs', lines 111:4-113:5

**Model:** whether the UTF-8 bytes of `c` occur contiguously in the bytes of `s` (Rust `name`)
(`core/src/str/mod.rs` lines 1402–1404, `pat.is_contained_in(self)`; `impl Pattern for char`,
`core/src/str/pattern.rs` lines 609 and 632–639: for `c < 128` a byte search
`haystack.as_bytes().contains(&(c as u8))`, the one-byte infix test, otherwise the `&str`
search of `c.encode_utf8(..)`, lines 1034–1062, the byte infix test as at
`transport.auth.metadata_resolver.prim.contains`). Defined on every `Str`; exact. -/
def handler.server.tool_name_validation.prim.contains (s : Str) (c : Char) : Result Bool :=
  ok (decide (ExtModel.utf8 (String.singleton c) <:+: s.val))

/-- [rmcp::handler::server::tool_name_validation::prim::starts_with] (patch 22, hunk V1: the
original `name.starts_with('-')` and `name.starts_with('.')` of HS02).
    Source: 'crates/rmcp/src/handler/server/tool_name_validation.rs', lines 115:4-117:5

**Model:** whether the UTF-8 bytes of `c` are a prefix of the bytes of `s` (Rust `name`)
(`core/src/str/mod.rs` lines 1440–1442, `pat.is_prefix_of(self)`; `impl Pattern for char`,
`core/src/str/pattern.rs` lines 642–644: `self.encode_utf8(&mut [0u8; 4]).is_prefix_of(haystack)`,
and lines 1030–1032: `haystack.as_bytes().starts_with(self.as_bytes())`). Defined on every
`Str`; exact. -/
def handler.server.tool_name_validation.prim.starts_with (s : Str) (c : Char) :
    Result Bool :=
  ok (decide (ExtModel.utf8 (String.singleton c) <+: s.val))

/-- [rmcp::handler::server::tool_name_validation::prim::ends_with] (patch 22, hunk V1: the
original `name.ends_with('-')` and `name.ends_with('.')` of HS02).
    Source: 'crates/rmcp/src/handler/server/tool_name_validation.rs', lines 119:4-121:5

**Model:** whether the UTF-8 bytes of `c` are a suffix of the bytes of `s` (Rust `name`)
(`core/src/str/mod.rs` lines 1465–1470, `pat.is_suffix_of(self)`; `impl Pattern for char`,
`core/src/str/pattern.rs` lines 652–657: `self.encode_utf8(&mut [0u8; 4]).is_suffix_of(haystack)`,
and lines 1077–1082: `haystack.as_bytes().ends_with(self.as_bytes())`). Defined on every `Str`;
exact. -/
def handler.server.tool_name_validation.prim.ends_with (s : Str) (c : Char) :
    Result Bool :=
  ok (decide (ExtModel.utf8 (String.singleton c) <:+ s.val))

/-- [rmcp::handler::server::tool_name_validation::prim::invalid_chars_message] (patch 22, hunk
V1: the original `HashSet` collection of the characters outside the allowed set and the
`format!` of the warning of HS02, returning `None` instead of the `is_empty` test).
    Source: 'crates/rmcp/src/handler/server/tool_name_validation.rs', lines 125:4-147:5

**Model:** `none` if every byte of `s` (Rust `name`) is allowed (`ExtModel.toolNameAllowedByte`),
otherwise `some (ExtModel.toolNameInvalidCharsMessage s.val)`. The `None` case is exact on UTF-8
(every Rust `&str`): `name.chars()` yields a char outside the set exactly when some byte is outside
the set, because the allowed characters are ASCII, an ASCII char is its byte, and every byte of a
non-ASCII char is at least 128. The text is the opaque constant (human decision HSD8; stated
exception: one fixed text per name, while Rust's order of the listed characters follows a fresh
`RandomState` per call). Stated exception, as for `HashMap::new` (exception (N)): the model never
fails, while the two `HashSet`s take `RandomState::new` (`HashSet::new`,
`std/src/collections/hash/set.rs` lines 149–151; `FromIterator`, lines 1182–1193; `Default for
RandomState`, `std/src/hash/random.rs` lines 146–152, then `new`, lines 55–76): the first
`RandomState` of a thread runs `hashmap_random_keys`, which panics if the operating system's random
source fails (`std/src/sys/random/linux.rs` lines 166–172, `getrandom` with `insecure = true`:
the panics at lines 127 and 159). Allocation is not modelled (memory convention). -/
def handler.server.tool_name_validation.prim.invalid_chars_message (s : Str) :
    Result (Option String) :=
  if s.val.all ExtModel.toolNameAllowedByte then ok none
  else ok (some (ExtModel.toolNameInvalidCharsMessage s.val))

/-- [rmcp::handler::server::tool_name_validation::prim::issue_tool_name_warning] (patch 22, hunk
V1: the original body of `issue_tool_name_warning` of HS01, with the target of its events made
explicit).
    Source: 'crates/rmcp/src/handler/server/tool_name_validation.rs', lines 150:4-168:5

**Model:** `ok ()`. Stated exception: the side effect, one `tracing` event at level `WARN` naming
`name`, one per warning and three fixed ones, all with target
`rmcp::handler::server::tool_name_validation` (the target they have in the unpatched source), is
not modelled; the function returns `()` and the events do not change any value of the translated
code. A subscriber that panics or blocks is not modelled. -/
def handler.server.tool_name_validation.prim.issue_tool_name_warning (_s : Str)
    (_warnings : Slice String) : Result Unit :=
  ok ()

/-- [rmcp::model::prim::unsupported_protocol_version_data] (patch 22, hunk J1: the original
`json!({"requested": requested, "supported": supported})` of HS05).
    Source: 'crates/rmcp/src/model.rs', lines 3802:4-3810:5

**Model:** `ok` of the opaque value `ExtModel.unsupportedProtocolVersionData requested supported`
(human decision HSD3; no-content rule at the constant). Never fails: `json!` serializes each
`ProtocolVersion` as its string (`to_value` of a string does not fail), so its `unwrap` does not
panic. Allocation is not modelled (memory convention). -/
def model.prim.unsupported_protocol_version_data (requested : model.ProtocolVersion)
    (supported : Slice model.ProtocolVersion) : Result serde_json.value.Value :=
  ok (ExtModel.unsupportedProtocolVersionData requested supported.val)

/-- [rmcp::service::server::prim::warn_no_initialize_version] (patch 22, hunk S1: the original
`warn!` event of HS04 when no handshake version is left, with its target made explicit).
    Source: 'crates/rmcp/src/service/server.rs', lines 508:4-514:5

**Model:** `ok ()`. Stated exception: the side effect, a `tracing` event at level `WARN` with
target `rmcp::service::server` and the field `client_requested` (`ProtocolVersion`'s `Display`),
is not modelled, as at `handler.server.tool_name_validation.prim.issue_tool_name_warning`. -/
def service.server.prim.warn_no_initialize_version (_client_requested : model.ProtocolVersion) :
    Result Unit :=
  ok ()

/-- [rmcp::service::server::prim::debug_fallback] (patch 22, hunk S1: the original `debug!`
event of HS04 on a fallback, with its target made explicit).
    Source: 'crates/rmcp/src/service/server.rs', lines 516:4-523:5

**Model:** `ok ()`. Stated exception: the side effect, a `tracing` event at level `DEBUG` with
target `rmcp::service::server` and the fields `client_requested` and `negotiated`, is not
modelled, as at `handler.server.tool_name_validation.prim.issue_tool_name_warning`. -/
def service.server.prim.debug_fallback (_client_requested : model.ProtocolVersion)
    (_negotiated : model.ProtocolVersion) : Result Unit :=
  ok ()

/-! ## Transport targets (TR01–TR44, translation patch 23, human decisions of 2026-12-08)

External functions reached by the targets of the transport cycle (scope M): TR01
`validate_custom_header` and TR02 `extract_scope_from_header` of
`crates/rmcp/src/transport/common/http_header.rs`; TR03 `session_id` and TR04–TR07 the
`ServerSseMessage` constructors of `common/server_side_http.rs`; TR08 `EventId::from_str` and
TR09 the `Default` of `SessionConfig` of `streamable_http_server/session/local.rs`; TR10
`SessionState::new` of `session/store.rs`; TR11–TR14 and TR19–TR26 the `Accept`,
`MCP-Protocol-Version`, status, `Host` and `Origin` helpers of `streamable_http_server/tower.rs`
(with the helpers TR12a, TR12b, TR13a–TR13c of patch 23); TR30–TR34 the SSE retry policies of
`common/client_side_sse.rs`; TR35–TR38, TR43, TR44 of `streamable_http_client.rs`. TR01–TR03,
TR08, TR11–TR14 and TR20–TR26 go through translation patch 23 (hunks H1, H2, U1, E1, S1, S2, Q1,
V1–V3, A1–A3, O1–O3); the others are `ORIGINAL`.

Patch 23 adds a private module `prim` to `http_header.rs`, `server_side_http.rs`, `session/local.rs`
and `tower.rs`, whose functions (`Source:` lines refer to the patched copy, patch 23 on top of
patches 01–22) are opaque in the translation and modelled here: the `str` pattern searches (`find`,
`split_once`, `trim`, `trim_start`, `trim_matches`, `strip_prefix`, `strip_suffix`), the char at a
byte index and the slices of byte ranges (hunk S1), the reads of the `Accept` values of a
`HeaderMap` (hunk S2), the `format!`, the `HeaderMap::get` and the two boxed text bodies of TR14
(hunks V1–V3), the `to_string` of a `HeaderName` (TR01) and of a fresh `Uuid` (TR03). The other
functions reached are of `core`, `alloc`, `std` and `http`; the types reached are also of `bytes`
and `http-body-util` (`Bytes`, `BoxBody`, in `Rmcp.TypesExternal`).

Exact models, except where stated: the URI parser (`Uri::try_from`, `Uri::scheme_str`,
`Uri::authority`) is three `opaque` functions over the abstract `Uri` (human decision TRD3), whose
text result, the scheme, is a Lean `String` (`ExtModel.SliceString`), so its bytes are UTF-8 by
construction, as a Rust `&str` is (human decision TRD8 of 2026-12-10, review finding TR6-3);
`Authority::try_from`, `Authority::host` and `Authority::port_u16` were opaque too and are exact,
computable definitions since human decision HVD3 of 2026-12-17; the response bodies of TR14 are the
opaque `ExtModel.textBody` of their text (TRD2: HTTP response bodies are opaque values, while the
response head, its status, version and headers, is modelled exactly with exact `StatusCode`
constants); the random bits of `Uuid::new_v4` are the opaque `ExtModel.uuidRandomBits` (as
`ExtModel.randomState`). The no-content rule applies to all of them, in the words of the review rule
"`transport/` values" of docs/TRUSTED_BASE.md (human decisions of 2026-12-09): a statement may
branch on the outcome of any of the three URI functions and must then hold for every outcome;
statements may also branch on the joint outcome of several of these functions if the conclusion
holds for every combination (human decision of 2026-12-10, TRD9); facts true of every value of
`uuidRandomBits` are allowed (the session id text has 36 characters, `-` at positions 8, 13, 18 and
23, lowercase hexadecimal digits elsewhere, the version digit `4` and the variant digit `8`–`b`); no
statement states or relies on a particular value of these functions or relates two of their values.
Five `opaque` functions and constants and three carriers (`Uri`, `BoxBody`, the `AnyMap` of
`http::Extensions`, `Rmcp.TypesExternal`); no axiom. Stated exceptions, each at its model: the
`Debug` of `http::Error` (total, not exact, as `ParseIntError`'s `Debug`), the panic of
`Uuid::new_v4` when the operating system's random source fails, the `HashMap::insert` model (no
hashing: keys are compared with their `Eq` instance and a new key is appended to the entries, so the
entry order is not Rust's table order and no statement may depend on it, the review rule "`HashSet`
order" of docs/TRUSTED_BASE.md extended to `HashMap` entries by the human decisions of 2026-12-09;
faithful for TR43, whose `HeaderName` keys have a derived `Eq` and `Hash` that agree), and the
memory convention (allocation failure not modelled). -/

namespace ExtModel

/-- The first index `i ≤ l.length` at which the bytes `needle` occur in `l`, `none` if they do not
occur: `str::find` with a `&str` pattern (`core/src/str/mod.rs` lines 1516–1518,
`pat.into_searcher(self).next_match()`; `StrSearcher`, `core/src/str/pattern.rs`, returns the
leftmost match, and `0` for the empty needle). -/
def findBytes (needle l : List Std.U8) : Option Nat :=
  (List.range (l.length + 1)).find? (fun i => needle.isPrefixOf (l.drop i))

/-- The first index `i < l.length` at which one of the byte strings `encs` occurs in `l`. For the
UTF-8 encodings of a set of chars and a valid UTF-8 `l` this is the byte index of the first char
of `l` in the set (`str::find` with a char predicate, the `MultiCharEqSearcher` of
`core/src/str/pattern.rs`): an encoding begins with a byte that is not a continuation byte, so it
occurs only at a char boundary, and UTF-8 is prefix-free, so the char there is the encoded one. -/
def findEncoded (encs : List (List Std.U8)) (l : List Std.U8) : Option Nat :=
  (List.range l.length).find? (fun i => encs.any (fun w => w.isPrefixOf (l.drop i)))

/-- `l` without its leading and trailing occurrences of the byte strings `encs`: the leading run
is dropped from the front, then the trailing run of the rest from the back, as
`ExtModel.trimWhitespace` (which is this function for `ExtModel.whitespaceUtf8`). For the UTF-8
encodings of a set of chars and a valid UTF-8 `l` this is the char-level `trim_matches`
(`core/src/str/mod.rs` lines 2397–2414; the reason is given at `ExtModel.trimWhitespace`). -/
def trimEncoded (encs : List (List Std.U8)) (l : List Std.U8) : List Std.U8 :=
  let front := dropEncodedPrefixes encs l.length l
  (dropEncodedPrefixes (encs.map List.reverse) front.length front.reverse).reverse

/-- `trimEncoded` returns a list no longer than its input. -/
theorem length_trimEncoded_le (encs : List (List Std.U8)) (l : List Std.U8) :
    (trimEncoded encs l).length ≤ l.length := by
  unfold trimEncoded
  simp only [List.length_reverse]
  refine le_trans (length_dropEncodedPrefixes_le _ _ _) ?_
  rw [List.length_reverse]
  exact length_dropEncodedPrefixes_le _ _ _

/-- A slice without leading and trailing encodings fits in a slice. -/
theorem length_trimEncoded_le_max (encs : List (List Std.U8)) (s : Slice Std.U8) :
    (trimEncoded encs s.val).length ≤ Usize.max :=
  le_trans (length_trimEncoded_le encs s.val) s.property

/-- A slice without its leading encodings fits in a slice. -/
theorem length_dropEncodedPrefixes_le_max (encs : List (List Std.U8)) (s : Slice Std.U8) :
    (dropEncodedPrefixes encs s.val.length s.val).length ≤ Usize.max :=
  le_trans (length_dropEncodedPrefixes_le encs _ s.val) s.property

/-- The UTF-8 encoding of one char (`char::encode_utf8`). -/
def utf8OfChar (c : Char) : List Std.U8 := utf8 (String.singleton c)

/-- The number of bytes of the UTF-8 sequence that a lead byte announces: 1 below `0x80`, 2 below
`0xE0`, 3 below `0xF0`, 4 otherwise (only meaningful for a lead byte). -/
def utf8SeqLength (b : Std.U8) : Nat :=
  if b.val < 0x80 then 1 else if b.val < 0xE0 then 2 else if b.val < 0xF0 then 3 else 4

/-- The first char of the bytes `l` and its length in bytes, `none` if `l` does not begin with the
UTF-8 encoding of a char (`Chars::next` on a valid UTF-8 `l`, `core/src/str/validations.rs`,
`next_code_point`, which reads the sequence its lead byte announces). -/
def utf8FirstChar? (l : List Std.U8) : Option (Char × Nat) :=
  match l with
  | [] => none
  | b :: _ =>
    match strOfBytes? (l.take (utf8SeqLength b)) with
    | some s =>
      match s.toList with
      | [c] => some (c, utf8SeqLength b)
      | _ => none
    | none => none

/-- Whether a byte is a UTF-8 continuation byte (`b & 0xC0 == 0x80`). -/
def isContByte (b : Std.U8) : Bool := decide (128 ≤ b.val ∧ b.val < 192)

/-- The byte at index `i`, `0` past the end (`safe_get`, `core/src/str/lossy.rs` lines
207–209). -/
def byteAt (l : List Std.U8) (i : Nat) : Std.U8 := l.getD i (byte 0)

/-- One step of `Utf8Chunks::next` (`core/src/str/lossy.rs` lines 201–288) at the start of the
nonempty `l`: `(some c, n)` if `l` begins with the `n`-byte encoding of the char `c`, otherwise
`(none, n)` with `n ≥ 1` the length of the maximal invalid subpart at the start (the bytes the
loop consumes before its `break`): an ASCII byte is a char; a lead byte of width 2 (`0xC2`–`0xDF`)
needs a continuation byte; of width 3 (`0xE0`–`0xEF`) a second byte in `A0..BF` after `E0`,
`80..9F` after `ED`, `80..BF` otherwise, then a continuation byte; of width 4 (`0xF0`–`0xF4`) a
second byte in `90..BF` after `F0`, `80..8F` after `F4`, `80..BF` otherwise, then two
continuation bytes; every other byte (`0x80`–`0xC1`, `0xF5`–`0xFF`, width 0 in `UTF8_CHAR_WIDTH`,
`core/src/str/validations.rs` lines 254–280) is an invalid subpart of one byte. The char is
computed from the payload bits of the bytes. -/
def utf8LossyStep (l : List Std.U8) : Option Char × Nat :=
  let b0 := byteAt l 0
  let b1 := byteAt l 1
  let b2 := byteAt l 2
  let b3 := byteAt l 3
  if b0.val < 0x80 then (some (Char.ofNat b0.val), 1)
  else if 0xC2 ≤ b0.val ∧ b0.val ≤ 0xDF then
    if isContByte b1 then (some (Char.ofNat ((b0.val % 32) * 64 + b1.val % 64)), 2)
    else (none, 1)
  else if 0xE0 ≤ b0.val ∧ b0.val ≤ 0xEF then
    let secondOk :=
      if b0.val = 0xE0 then decide (0xA0 ≤ b1.val ∧ b1.val ≤ 0xBF)
      else if b0.val = 0xED then decide (0x80 ≤ b1.val ∧ b1.val ≤ 0x9F)
      else isContByte b1
    if !secondOk then (none, 1)
    else if !isContByte b2 then (none, 2)
    else (some (Char.ofNat ((b0.val % 16) * 4096 + (b1.val % 64) * 64 + b2.val % 64)), 3)
  else if 0xF0 ≤ b0.val ∧ b0.val ≤ 0xF4 then
    let secondOk :=
      if b0.val = 0xF0 then decide (0x90 ≤ b1.val ∧ b1.val ≤ 0xBF)
      else if b0.val = 0xF4 then decide (0x80 ≤ b1.val ∧ b1.val ≤ 0x8F)
      else isContByte b1
    if !secondOk then (none, 1)
    else if !isContByte b2 then (none, 2)
    else if !isContByte b3 then (none, 3)
    else
      (some (Char.ofNat ((b0.val % 8) * 262144 + (b1.val % 64) * 4096 + (b2.val % 64) * 64 +
        b3.val % 64)), 4)
  else (none, 1)

/-- `utf8LossyStep` consumes at least one byte. -/
theorem utf8LossyStep_pos (l : List Std.U8) : 0 < (utf8LossyStep l).2 := by
  simp only [utf8LossyStep]
  split_ifs <;> simp

/-- The chars of `String::from_utf8_lossy(l)`: the decoded chars of the valid sequences and one
`U+FFFD` for each maximal invalid subpart (`ExtModel.utf8LossyStep`), in order
(`alloc/src/string.rs` lines 632–658: the chunks of `utf8_chunks`, each one's valid part, then
`REPLACEMENT` if its invalid part is nonempty). -/
def utf8LossyChars (l : List Std.U8) : List Char :=
  match l with
  | [] => []
  | b :: rest =>
    ((utf8LossyStep (b :: rest)).1.getD '�') ::
      utf8LossyChars ((b :: rest).drop (utf8LossyStep (b :: rest)).2)
termination_by l.length
decreasing_by
  have h1 := utf8LossyStep_pos (b :: rest)
  simp only [List.length_drop, List.length_cons]
  omega

/-- Whether a byte is a `tchar` of RFC 9110 (`!#$%&'*+-.^_`|~`, digits, letters), the bytes with a
nonzero entry in `http`'s `HEADER_CHARS` (`http-1.6.0/src/header/name.rs` lines 1009–1037). -/
def isHeaderTchar (b : Std.U8) : Bool :=
  decide (b.val ∈ [33, 35, 36, 37, 38, 39, 42, 43, 45, 46, 94, 95, 96, 124, 126] ∨
    (48 ≤ b.val ∧ b.val ≤ 57) ∨ (65 ≤ b.val ∧ b.val ≤ 90) ∨ (97 ≤ b.val ∧ b.val ≤ 122))

/-- The entry of `HEADER_CHARS` for a `tchar`: ASCII uppercase letters lowercased, every other
`tchar` unchanged (`http-1.6.0/src/header/name.rs` lines 1009–1037). -/
def headerCharLower (b : Std.U8) : Std.U8 :=
  if 65 ≤ b.val ∧ b.val ≤ 90 then byte (b.val + 32) else b

/-- The text of the header name that `http` parses from the bytes `l`, `none` if they are not a
header name: `parse_hdr` with `HEADER_CHARS` (`http-1.6.0/src/header/name.rs` lines 1073–1107):
empty or longer than `MAX_HEADER_NAME_LEN = 65535` (`header/mod.rs` line 137) is invalid, so is
a byte that is not a `tchar` (entry 0 of the table); otherwise the name is the bytes lowercased
through the table (for at most 64 bytes in the scratch buffer, above that compared with
`eq_ignore_ascii_case`, lines 1622–1631, which is the same comparison). -/
def headerNameOf? (l : List Std.U8) : Option (List Std.U8) :=
  if l.length = 0 ∨ 65535 < l.length ∨ !(l.all isHeaderTchar) then none
  else some (l.map headerCharLower)

/-- Whether the bytes are a name that `HeaderName::from_static` accepts without being a standard
name: nonempty, at most 65535 bytes, every byte a `tchar` other than an ASCII uppercase letter
(the nonzero entries of `HEADER_CHARS_H2`, `http-1.6.0/src/header/name.rs` lines 1043–1071). -/
def isStaticCustomName (l : List Std.U8) : Bool :=
  decide (l.length ≠ 0 ∧ l.length ≤ 65535) &&
    l.all (fun b => isHeaderTchar b && !(decide (65 ≤ b.val ∧ b.val ≤ 90)))

/-- The 81 names of `http`'s `standard_headers!` table, in the order of the `StandardHeader`
variants (`http-1.6.0/src/header/name.rs` lines 167–989); the index of a name is the
discriminant of its variant. -/
def standardHeaderNames : List String :=
  ["accept", "accept-charset", "accept-encoding", "accept-language", "accept-ranges",
    "access-control-allow-credentials", "access-control-allow-headers",
    "access-control-allow-methods", "access-control-allow-origin",
    "access-control-expose-headers", "access-control-max-age", "access-control-request-headers",
    "access-control-request-method", "age", "allow", "alt-svc", "authorization",
    "cache-control", "cache-status", "cdn-cache-control", "connection", "content-disposition",
    "content-encoding", "content-language", "content-length", "content-location",
    "content-range", "content-security-policy", "content-security-policy-report-only",
    "content-type", "cookie", "dnt", "date", "etag", "expect", "expires", "forwarded", "from",
    "host", "if-match", "if-modified-since", "if-none-match", "if-range", "if-unmodified-since",
    "last-modified", "link", "location", "max-forwards", "origin", "pragma",
    "proxy-authenticate", "proxy-authorization", "public-key-pins",
    "public-key-pins-report-only", "range", "referer", "referrer-policy", "refresh",
    "retry-after", "sec-websocket-accept", "sec-websocket-extensions", "sec-websocket-key",
    "sec-websocket-protocol", "sec-websocket-version", "server", "set-cookie",
    "strict-transport-security", "te", "trailer", "transfer-encoding", "user-agent", "upgrade",
    "upgrade-insecure-requests", "vary", "via", "warning", "www-authenticate",
    "x-content-type-options", "x-dns-prefetch-control", "x-frame-options", "x-xss-protection"]

/-- The eight bytes of `n` in little-endian order (`usize::to_ne_bytes` on the 64-bit
little-endian targets of the evidence runs, x86_64 and aarch64). -/
def leBytes8 (n : Nat) : List Std.U8 := (List.range 8).map (fun i => byte (n / 256 ^ i))

/-- The index of the bytes `l` in `standardHeaderNames`, `none` if they are not a standard
name. -/
def standardHeaderIndex? (l : List Std.U8) : Option Nat :=
  (standardHeaderNames.map utf8).findIdx? (fun n => decide (n = l))

/-- `leBytes8` has eight bytes. -/
theorem length_leBytes8 (n : Nat) : (leBytes8 n).length = 8 := by
  simp [leBytes8]

/-- The eight little-endian bytes of `n` as a slice. -/
def leBytes8Slice (n : Nat) : Slice Std.U8 :=
  Slice.from (leBytes8 n) (by rw [length_leBytes8]; scalar_tac)

/-- The byte strings that the derived `Hash` of a `HeaderName` with text `l` writes, one per call
of `Hasher::write`: for a standard name with index `k` (`standardHeaderIndex?`) the discriminant
`0` of `Repr::Standard`, then `k`, each as an `isize` (`write_isize`, whose default is
`write_usize(i as usize)`, i.e. `write(&i.to_ne_bytes())`, `core/src/hash/mod.rs` lines 392–394
and 429–431); for any other name the discriminant `1` of `Repr::Custom`, then the bytes (`impl
Hash for Custom`: `hasher.write(self.0.as_bytes())`, `http-1.6.0/src/header/name.rs` lines
1598–1603). The derived `Hash` of an enum hashes `discriminant_value(self)`, an `isize` for the
default representation, before the fields. -/
def headerNameHashBytes (l : List Std.U8) : List (List Std.U8) :=
  match standardHeaderIndex? l with
  | some k => [leBytes8 0, leBytes8 k]
  | none => [leBytes8 1, l]

/-- The model of the insertion of `HashMap::insert` into the entries: the first entry whose key
`key` satisfies `k == key` (through the `Eq` instance, in hashbrown's orientation; its failures
propagate) gets the value `v`, and its old value is returned; the stored key is kept. `none`
and the entries unchanged if there is no such entry. -/
def hashMapInsertEntries {K V : Type} (corecmpEqInst : core.cmp.Eq K) (k : K) (v : V) :
    List (K × V) → Result (Option V × List (K × V))
  | [] => ok (none, [])
  | (key, old) :: rest => do
    let b ← corecmpEqInst.partialEqInst.eq k key
    if b then ok (some old, (key, v) :: rest)
    else do
      let (o, rest') ← hashMapInsertEntries corecmpEqInst k v rest
      ok (o, (key, old) :: rest')

/-- The text of the name `http::header::ACCEPT` (`http-1.6.0/src/header/name.rs` line 167). -/
def acceptName : List Std.U8 := utf8 "accept"

/-- The values of the name `accept` of a header map, in their `get_all` order. -/
def acceptValues {T : Type} (h : http.header.map.HeaderMap T) : List T :=
  (h.entries.filter (fun e => decide (e.1.text.val = acceptName))).map Prod.snd

/-- Whether a byte is accepted by `http`'s `is_valid_ascii` (`b >= 32 && b < 127 || b == b'\t'`,
`http-1.6.0/src/header/value.rs` lines 543–545). -/
def isValidHeaderAscii (b : Std.U8) : Bool :=
  decide ((32 ≤ b.val ∧ b.val < 127) ∨ b.val = 9)

/-- The text of a `HeaderValue` if every byte passes `is_valid_ascii` (`isValidHeaderAscii`: visible
ASCII, space or tab; `HeaderValue::to_str`), `none` otherwise. -/
def headerValueText? (v : http.header.value.HeaderValue) : Option Str :=
  if v.inner.data.val.all isValidHeaderAscii then some v.inner.data else none

/-- The default head of a response (`Parts::new`, `http-1.6.0/src/response.rs` lines 497–507):
status `200` (`StatusCode::default()` is `OK`, `status.rs` lines 230–235), `HTTP/1.1`
(`version.rs` lines 55–60), no header, no extension. -/
def defaultResponseParts : ResponseParts :=
  { status := { code := 200#u16, code_range := by decide }, version := .Http11,
    headers := { entries := [] }, extensions := { map := none } }

/-- The `u32` power `b ^ e` saturated at `u32::MAX` (`u32::saturating_pow`, `checked_pow` or
`MAX`). For `b ≥ 2` and `e ≥ 32` the power is at least `2^32`, so the saturated value is
`U32.max` without computing it. -/
def saturatingPowU32 (b e : Nat) : Nat :=
  if b ≤ 1 then b ^ e else if 32 ≤ e then U32.max else min (b ^ e) U32.max

/-- The digit loop of the unsigned `from_ascii_bytes_radix_impl` for radix 10 with the maximum
`max` (`core/src/num/mod.rs` lines 1819–1874), as `ExtModel.u8DigitLoop` with `255` replaced by
`max`: a byte that is not a decimal digit is `InvalidDigit`; a value above `max` is
`PosOverflow`. -/
def unsignedDigitLoop (max : Nat) (acc : Nat) : List Std.U8 → Except ExtModel.IntErrorKind Nat
  | [] => .ok acc
  | c :: rest =>
    match decDigit? c with
    | none => .error .InvalidDigit
    | some d =>
      if acc * 10 + d ≤ max then unsignedDigitLoop max (acc * 10 + d) rest
      else .error .PosOverflow

/-- `from_str` of an unsigned integer type with maximum `max` (`core/src/num/mod.rs` lines
1649–1651 and 1784–1875, radix 10): empty input is `Empty`; a single `+` or `-` is
`InvalidDigit`; a leading `+` is removed (a leading `-` stays and is an `InvalidDigit` of the
loop); then `ExtModel.unsignedDigitLoop` from `0`. -/
def unsignedFromAscii (max : Nat) (src : List Std.U8) : Except ExtModel.IntErrorKind Nat :=
  match src with
  | [] => .error .Empty
  | [c] =>
    if c.val = 43 ∨ c.val = 45 then .error .InvalidDigit
    else unsignedDigitLoop max 0 [c]
  | c :: rest =>
    if c.val = 43 then unsignedDigitLoop max 0 rest
    else unsignedDigitLoop max 0 (c :: rest)

/-- The lowercase hexadecimal digit of `n < 16` (`nibble_to_hex` with the lowercase offset,
`uuid-1.26.1/src/fmt.rs` lines 185–187). -/
def uuidHexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- The bits of `Uuid::new_v4()` from the random `u128` `r`: version 4 and the RFC 4122 variant
set by `r & 0xFFFFFFFFFFFF4FFFBFFFFFFFFFFFFFFF | 0x40008000000000000000` (`uuid-1.26.1/src/v4.rs`
lines 33–39). -/
def uuidV4Bits (r : Nat) : Nat :=
  (r &&& 0xFFFFFFFFFFFF4FFFBFFFFFFFFFFFFFFF) ||| 0x40008000000000000000

/-- A `u32` built from a natural number below `10^9` has that value, so it is a valid
`Duration::nanos`. -/
theorem val_u32_ofNat_lt (v : Nat) (h : v < 1000000000) :
    (⟨BitVec.ofNat 32 v⟩ : Std.U32).val < 1000000000 := by
  show (BitVec.ofNat 32 v).toNat < _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The hyphenated lowercase text of the `u128` `v` (`Uuid::from_u128` stores `v.to_be_bytes()`,
`uuid-1.26.1/src/builder.rs` lines 206–208; `format_simple` and `format_hyphenated`, `src/fmt.rs`
lines 190–234: the 32 hexadecimal digits from the most significant, with `-` after the 8th, 12th,
16th and 20th). -/
def uuidHyphenated (v : Nat) : String :=
  let d := (List.range 32).map (fun i => uuidHexDigit (v / 16 ^ (31 - i) % 16))
  String.ofList (d.take 8 ++ ['-'] ++ (d.drop 8).take 4 ++ ['-'] ++ (d.drop 12).take 4 ++
    ['-'] ++ (d.drop 16).take 4 ++ ['-'] ++ d.drop 20)

/-- **Random bits of `Uuid::new_v4`** (opaque, human decision 2026-12-08): the `u128` that
`uuid::rng::u128()` returns for the UUID of `session_id` (TR03): sixteen bytes of `getrandom`
read in native byte order (`uuid-1.26.1/src/rng.rs` lines 48–63). The model makes it one fixed
value (as `ExtModel.randomState`); Rust draws a fresh value per call, so that two session ids
differ (with overwhelming probability; the patch-02 test `tr_session_id_distinct_values`), a fact
of the Rust code only, which this model cannot express. No-content rule and the review rule
"`transport/` values" as changed by the human decision of 2026-12-09 (facts true of every value
allowed): no statement states or depends on its particular value; a statement may state a fact
that holds for every value, such as the length 36 of the text of the session id, the `-` at
positions 8, 13, 18 and 23, lowercase hexadecimal digits elsewhere, the version digit `4` and
the variant digit `8`–`b`; none relates two calls of `session_id` (two ids equal or unequal). -/
opaque uuidRandomBits : Std.U128

/-- **`URI` parse** (opaque, human decision TRD3): `Uri::try_from(s)` for the bytes `s`
(`http-1.6.0/src/uri/mod.rs`, `TryFrom<&str> for Uri`, lines 718–725: `t.parse()`, the `FromStr` of
lines 889 ff., through `Uri::from_shared`, line 293, and `parse_full`, line 823): `Ok` of the parsed
URI or `Err` of an `InvalidUri`. No-content rule: no statement states or relies on which strings
parse or on a particular result. Branching on the outcome is allowed; a statement that branches must
hold for every outcome, and none states or relies on a particular outcome or relates two (the review
rule "`transport/` values" of docs/TRUSTED_BASE.md, human decisions of 2026-12-09).
Statements may also branch on the joint outcome of several of the three opaque URI functions
(uriTryFrom, uriSchemeStr, uriAuthority) if the conclusion holds for every combination (human
decision of 2026-12-10, TRD9). The default only makes the type
inhabited. -/
opaque uriTryFrom : List Std.U8 → core.result.Result http.uri.Uri http.uri.InvalidUri :=
  fun _ => core.result.Result.Err { kind := .Empty }

/-- A Lean `String` whose UTF-8 encoding fits in an Aeneas `Slice` (at most `Usize.max` bytes).
Every Rust `&str` does, having at most `isize::MAX` bytes. The scheme and host texts of the URI
functions below are of this type, so they are valid UTF-8 by construction (a Lean `String` always
is), as the `&str` results of `Uri::scheme_str` and `Authority::host` are (human decision TRD8 of
2026-12-10 on review finding TR6-3), and their `Str` never exceeds the slice bound. -/
abbrev SliceString : Type := {s : String // (utf8 s).length ≤ Usize.max}

/-- The `Str` of a `SliceString`: its UTF-8 bytes (`utf8`, the conversion of
`String::as_bytes`). -/
def SliceString.toStr (s : SliceString) : Str := Std.Slice.from (utf8 s.val) s.property

/-- The empty `SliceString`. -/
def SliceString.empty : SliceString := ⟨"", by simp [utf8]⟩

/-- **Scheme of a URI** (opaque, TRD3): `Uri::scheme_str` (`http-1.6.0/src/uri/mod.rs` lines
502–508, `pub fn scheme_str(&self) -> Option<&str>`: the scheme's text, `None` for a URI without
scheme). The text is a `SliceString`, a Lean `String`, so it is UTF-8 by construction, as a Rust
`&str` is (human decision TRD8 of 2026-12-10, review finding TR6-3: the translated code applies
`str::to_ascii_lowercase`, which fails `undef` off UTF-8, to it in TR24 `parse_origin_value`,
reached from TR25 and TR26). This states no more than the Rust type: no statement states or relies on which text it is.
No-content rule. Branching on the outcome is allowed; a statement that branches must hold for every
outcome, and none states or relies on a particular outcome or relates two (the review rule
"`transport/` values" of docs/TRUSTED_BASE.md, human decisions of 2026-12-09).
Statements may also branch on the joint outcome of several of the three opaque URI functions
(uriTryFrom, uriSchemeStr, uriAuthority) if the conclusion holds for every combination (human
decision of 2026-12-10, TRD9). -/
opaque uriSchemeStr : http.uri.Uri → Option SliceString := fun _ => none

/-- **Authority of a URI** (opaque, TRD3): `Uri::authority` (`http-1.6.0/src/uri/mod.rs` lines
548–554): the authority, `None` for a URI without one. No-content rule. Branching on the outcome is
allowed; a statement that branches must hold for every outcome, and none states or relies on a
particular outcome or relates two (the review rule "`transport/` values" of docs/TRUSTED_BASE.md,
human decisions of 2026-12-09).
Statements may also branch on the joint outcome of several of the three opaque URI functions
(uriTryFrom, uriSchemeStr, uriAuthority) if the conclusion holds for every combination (human
decision of 2026-12-10, TRD9). -/
opaque uriAuthority : http.uri.Uri → Option http.uri.authority.Authority := fun _ => none

/-- Whether the byte is `PLAIN` in `AUTHORITY_MAP` (`http-1.6.0/src/uri/authority.rs` lines
474–490): a nonzero entry of `URI_CHARS` (`src/uri/mod.rs` lines 154–182) other than
`/ ? # : [ ] @`, that is a digit, an ASCII letter, or one of `! $ & ' ( ) * + , - . ; = _ ~`. -/
def isAuthorityPlain (b : Std.U8) : Bool :=
  let n := b.val
  (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) ||
    [33, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 59, 61, 95, 126].contains n

/-- The local variables of the loop of `validate_authority_bytes` (`authority.rs` lines 499–504).
Rust starts `at_sign_pos` at `s.len()`, "none seen"; the model uses an `Option`. -/
structure AuthorityScan where
  /-- `colon_cnt`: the colons since the start, the last `]` or the last `@`. -/
  colons : Nat := 0
  /-- `start_bracket`: a `[` was read. -/
  startBracket : Bool := false
  /-- `end_bracket`: a `]` was read. -/
  endBracket : Bool := false
  /-- `has_percent`: a `%` was read since the start, the last `]` or the last `@`. -/
  percent : Bool := false
  /-- `at_sign_pos`: the index of the last `@`. -/
  atSign : Option Nat := none

/-- The loop of `validate_authority_bytes` (`authority.rs` lines 507–573) from index `i` and state
`st`, on the bytes from `i`: `end` (line 503 or 523) with the final state, or the error kind of the
first refused byte (`Authority::parse`, lines 89–100, maps the private `AuthorityError` to it). In
the order of the source: a plain byte (516–520); `/`, `?` or `#` ends the authority (522–525); `%`
(527–539); `:`, refused as the ninth one counted (543–547, `MAX_COLONS` 8, line 505); `[` (548–553);
`]` (554–562); `@` (563–570); any other byte is an invalid char (540–542). -/
def authorityScan (i : Nat) (st : AuthorityScan) :
    List Std.U8 → Except UriErrorKind (Nat × AuthorityScan)
  | [] => .ok (i, st)
  | b :: rest =>
    if isAuthorityPlain b then authorityScan (i + 1) st rest
    else if b.val = 47 ∨ b.val = 63 ∨ b.val = 35 then .ok (i, st)
    else if b.val = 37 then authorityScan (i + 1) { st with percent := true } rest
    else if b.val = 58 then
      if 8 ≤ st.colons then .error .InvalidAuthority
      else authorityScan (i + 1) { st with colons := st.colons + 1 } rest
    else if b.val = 91 then
      if st.percent || st.startBracket then .error .InvalidAuthority
      else authorityScan (i + 1) { st with startBracket := true } rest
    else if b.val = 93 then
      if !st.startBracket || st.endBracket then .error .InvalidAuthority
      else authorityScan (i + 1) { st with endBracket := true, colons := 0, percent := false } rest
    else if b.val = 64 then
      authorityScan (i + 1) { st with atSign := some i, colons := 0, percent := false } rest
    else .error .InvalidUriChar

/-- `Authority::parse_non_empty` (`authority.rs` lines 111–116) through `validate_authority_bytes`
(lines 494–595): the end of the authority in `s`, or the error kind. In the order of the source: the
empty text (112–114, 495–497); the loop; unequal brackets (575–577); more than one colon counted
(579–582); nothing after the last `@` (584–587); a `%` still recorded (589–592). -/
def authorityCheck (s : List Std.U8) : Except UriErrorKind Nat :=
  if s.isEmpty then .error .Empty
  else
    match authorityScan 0 {} s with
    | .error e => .error e
    | .ok (stop, st) =>
      if st.startBracket ≠ st.endBracket then .error .InvalidAuthority
      else if 1 < st.colons then .error .InvalidAuthority
      else if 0 < stop ∧ st.atSign = some (stop - 1) then .error .InvalidAuthority
      else if st.percent then .error .InvalidAuthority
      else .ok stop

/-- **Authority parse** (human decision HVD3 of 2026-12-17; opaque before, TRD3):
`Authority::try_from(s)` for the bytes `s` (`http-1.6.0/src/uri/authority.rs`, `TryFrom<&str>`,
lines 382–388, through `TryFrom<&[u8]>`, lines 370–380, and `create_authority`, lines 450–470): the
error of `authorityCheck`, `InvalidUriChar` if the authority ends before the text does (lines
458–460), else the text itself. Exact. The two other `InvalidUriChar` branches, bytes that are not
UTF-8 or too long for a slice, only make the function total: an accepted text has only ASCII bytes
(the comment of lines 508–511), and the argument is the content of a `Str`. Compared with the crate
by `trusted/evidence/http-authority-diff`. -/
def authorityTryFrom (s : List Std.U8) :
    core.result.Result http.uri.authority.Authority http.uri.InvalidUri :=
  match authorityCheck s with
  | .error e => .Err { kind := e }
  | .ok stop =>
    if stop ≠ s.length then .Err { kind := .InvalidUriChar }
    else
      match strOfBytes? s with
      | none => .Err { kind := .InvalidUriChar }
      | some t =>
        if h : t.utf8ByteSize ≤ Usize.max then .Ok { text := t, utf8ByteSize_le := h }
        else .Err { kind := .InvalidUriChar }

/-- The chars after the last `c`, all of them if there is none (`rsplit(c).next()`). -/
def afterLast (c : Char) (l : List Char) : List Char := (l.reverse.takeWhile (· ≠ c)).reverse

/-- The function `host` (`authority.rs` lines 428–446) on the chars of the text: of the part after
the last `@` (lines 429–432), the part up to and including the first `]` if it starts with `[`
(lines 434–439), else the part before the first `:` (lines 441–444). -/
def authorityHostChars (l : List Char) : List Char :=
  let hostPort := afterLast '@' l
  if hostPort.head? = some '[' then hostPort.take (hostPort.findIdx (· = ']') + 1)
  else hostPort.takeWhile (· ≠ ':')

/-- The host is a part of the text. -/
theorem authorityHostChars_sublist (l : List Char) : (authorityHostChars l).Sublist l := by
  have h : (afterLast '@' l).Sublist l := by
    have := (List.takeWhile_sublist (· ≠ '@') (l := l.reverse)).reverse
    simpa [afterLast] using this
  unfold authorityHostChars
  dsimp only
  split
  · exact (List.take_sublist _ _).trans h
  · exact (List.takeWhile_sublist _).trans h

/-- The loop of `ByteArray.toList` from index `i`: the accumulator, then the bytes from `i`. -/
theorem byteArrayToListLoop_eq (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  fun_induction ByteArray.toList.loop bs i r with
  | case1 i r h ih =>
    rw [ih]
    have h' : i < bs.data.toList.length := by rw [Array.length_toList]; exact h
    rw [List.drop_eq_getElem_cons h', List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    rw [ByteArray.get!, getElem!_pos bs.data i h, Array.getElem_toList]
  | case2 i r h =>
    have h' : bs.data.toList.length ≤ i := by
      rw [Array.length_toList]; exact Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le h', List.append_nil]

/-- `utf8 s` has `s.utf8ByteSize` bytes. -/
theorem length_utf8_eq_utf8ByteSize (s : String) : (utf8 s).length = s.utf8ByteSize := by
  rw [utf8, List.length_map, ByteArray.toList, byteArrayToListLoop_eq, List.reverse_nil,
    List.nil_append, List.drop_zero, Array.length_toList]
  rfl

/-- A sublist of the chars has no longer an encoding. -/
theorem utf8ByteSize_ofList_le {l m : List Char} (h : l.Sublist m) :
    (String.ofList l).utf8ByteSize ≤ (String.ofList m).utf8ByteSize := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    rw [String.ofList_cons, String.utf8ByteSize_append]
    omega
  | cons_cons a _ ih =>
    rw [String.ofList_cons, String.ofList_cons, String.utf8ByteSize_append,
      String.utf8ByteSize_append]
    omega

/-- **Host of an authority** (human decision HVD3 of 2026-12-17; opaque before, TRD3):
`Authority::host` (`http-1.6.0/src/uri/authority.rs` lines 140–142, `host(self.as_str())`):
`authorityHostChars` of the text, without the userinfo and the port, an IPv6 literal with its
brackets. A `SliceString`, so UTF-8 by construction (human decision TRD8 of 2026-12-10). Exact for
every text that `authorityTryFrom` accepts; for the two other kinds of text on which Rust panics
(stated at `Authority::host` below) it is an ordinary value. The opaque `uriAuthority` may give any
text in the model; Rust gives only parsed ones. -/
def authorityHost (a : http.uri.authority.Authority) : SliceString :=
  ⟨String.ofList (authorityHostChars a.text.toList), by
    rw [length_utf8_eq_utf8ByteSize]
    refine le_trans (utf8ByteSize_ofList_le (authorityHostChars_sublist _)) ?_
    rw [String.ofList_toList]
    exact a.utf8ByteSize_le⟩

/-- **Port of an authority** (human decision HVD3 of 2026-12-17; opaque before, TRD3):
`Authority::port_u16` (`http-1.6.0/src/uri/authority.rs` lines 196–198) through `port` (lines
179–184): `None` without a `:`, else the text after the last `:` read by `str::parse::<u16>`
(`Port::from_str`, `src/uri/port.rs`; `unsignedFromAscii`), `None` if that fails. Exact. -/
def authorityPortU16 (a : http.uri.authority.Authority) : Option Std.U16 :=
  let l := a.text.toList
  if ':' ∈ l then
    match unsignedFromAscii U16.max (utf8 (String.ofList (afterLast ':' l))) with
    | .ok n => some ⟨BitVec.ofNat 16 n⟩
    | .error _ => none
  else none

/-- **Text body** (opaque, human decision TRD2): the `BoxBody<Bytes, Infallible>` that
`Full::new(Bytes::from(text)).boxed()` builds from the bytes `t` of the text (the `prim` functions
`static_text_body` and `text_body` of TR14, hunks V1 and V3 of patch 23; `Full::new`,
`http-body-util-0.1.5/src/full.rs` lines 22–29, `BodyExt::boxed`, `src/lib.rs` lines 86–91, and
`BoxBody::new`, `src/combinators/box_body.rs` lines 23–31: the `Full` body pinned in a `Box` as a
trait object). Why opaque: the body is read only through the trait `http_body::Body` (declared at
`http-body-1.1.0/src/lib.rs` line 38), whose one required method is `fn poll_frame(self: Pin<&mut
Self>, cx: &mut Context<'_>) -> Poll<Option<Result<Frame<Self::Data>, Self::Error>>>` (lines 62–65;
`Full`'s impl, `http-body-util-0.1.5/src/full.rs` lines 50–62, yields its data as one frame, none
for empty data, and then `None`); `Frame<T>` holds a data buffer or trailers
(`http-body-1.1.0/src/frame.rs` lines 3–17). `Pin` is an axiom type of the Aeneas library, so no
model can state this method (patch 23, "Why each hunk is needed", V1). A function of the bytes: the
model gives bodies of equal texts the same value. No statement states or depends on its value
(no-content rule). -/
noncomputable opaque textBody (t : List Std.U8) :
    http_body_util.combinators.box_body.BoxBody bytes.bytes.Bytes Never

end ExtModel

/-- [core::convert::{impl core::convert::TryFrom<U, !> for T}::try_from]:
    Source: '/rustc/library/core/src/convert/mod.rs', lines 821:4-821:44
    Name pattern: [core::convert::{core::convert::TryFrom<@T, @U, !>}::try_from]
    Visibility: public

**Model:** `Ok(U::into(value))` (lines 821–823): the `Into` instance's conversion (its failure
propagates), never `Err` (the error type is `!`). Exact. -/
@[rust_fun "core::convert::{core::convert::TryFrom<@T, @U, !>}::try_from"]
def core.convert.TryFromTUNever.Blanket.try_from {T : Type} {U : Type}
    (IntoInst : core.convert.Into U T) (value : U) :
    Result (core.result.Result T Never) := do
  let t ← IntoInst.into value
  ok (core.result.Result.Ok t)

/-- [core::num::{u8}::is_ascii_digit]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 971:4-971:46
    Name pattern: [core::num::{u8}::is_ascii_digit]
    Visibility: public

**Model:** `true` exactly for the bytes `0x30`–`0x39` (`matches!(*self, b'0'..=b'9')`, lines
971–973). Exact. -/
@[rust_fun "core::num::{u8}::is_ascii_digit"]
def core.num.U8.is_ascii_digit (self : Std.U8) : Result Bool :=
  ok (decide (48 ≤ self.val ∧ self.val ≤ 57))

/-- [core::num::{u32}::saturating_pow]:
    Source: '/rustc/library/core/src/num/uint_macros.rs', lines 2725:8-2725:59 (expanded at
    '/rustc/library/core/src/num/mod.rs', lines 1299:4-1323:5)
    Name pattern: [core::num::{u32}::saturating_pow]
    Visibility: public

**Model:** `min (self ^ exp) u32::MAX` (`match self.checked_pow(exp) { Some(x) => x, None =>
Self::MAX }`, lines 2725–2730), computed as `ExtModel.saturatingPowU32`. Exact; never fails. -/
@[rust_fun "core::num::{u32}::saturating_pow"]
def core.num.U32.saturating_pow (self : Std.U32) (exp : Std.U32) : Result Std.U32 :=
  ok ⟨BitVec.ofNat 32 (ExtModel.saturatingPowU32 self.val exp.val)⟩

/-- [core::num::{impl core::str::traits::FromStr<core::num::error::ParseIntError> for usize}::from_str]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 1649:12-1649:68 (expanded at lines
    1881:0-1881:57)
    Name pattern: [core::num::{core::str::traits::FromStr<usize, core::num::error::ParseIntError>}::from_str]
    Visibility: public

**Model:** `Ok v` where `ExtModel.unsignedFromAscii Usize.max` gives the number `v`, `Err { kind
}` where it gives the error kind. Rust: `usize::from_str_radix(src, 10)` (lines 1649–1651), i.e.
`from_ascii_bytes_radix_impl(src.as_bytes(), 10)`; radix 10 passes the radix check, so this
never panics. Grammar: an optional single `+`, then at least one ASCII digit and nothing else;
error kinds `Empty`, `InvalidDigit`, `PosOverflow` (the first met from the left). Defined on
every `Str`; the number is at most `Usize.max`, so it is the value of the `Usize` built from it.
Exact. -/
@[rust_fun
  "core::num::{core::str::traits::FromStr<usize, core::num::error::ParseIntError>}::from_str"]
def Usize.Insts.CoreStrTraitsFromStrParseIntError.from_str (src : Str) :
    Result (core.result.Result Std.Usize core.num.error.ParseIntError) :=
  match ExtModel.unsignedFromAscii Usize.max src.val with
  | .ok v => ok (core.result.Result.Ok (ExtModel.usize v))
  | .error kind => ok (core.result.Result.Err { kind })

/-- [core::num::{impl core::str::traits::FromStr<core::num::error::ParseIntError> for u64}::from_str]:
    Source: '/rustc/library/core/src/num/mod.rs', lines 1649:12-1649:68 (expanded at lines
    1881:0-1881:57)
    Name pattern: [core::num::{core::str::traits::FromStr<u64, core::num::error::ParseIntError>}::from_str]
    Visibility: public

**Model:** as the `usize` model with the maximum `U64.max`: `Ok v` where
`ExtModel.unsignedFromAscii U64.max` gives `v`, `Err { kind }` otherwise (lines 1649–1651).
Exact. -/
@[rust_fun
  "core::num::{core::str::traits::FromStr<u64, core::num::error::ParseIntError>}::from_str"]
def U64.Insts.CoreStrTraitsFromStrParseIntError.from_str (src : Str) :
    Result (core.result.Result Std.U64 core.num.error.ParseIntError) :=
  match ExtModel.unsignedFromAscii U64.max src.val with
  | .ok v => ok (core.result.Result.Ok ⟨BitVec.ofNat 64 v⟩)
  | .error kind => ok (core.result.Result.Err { kind })

/-- [core::str::iter::{impl core::iter::traits::iterator::Iterator<u8> for core::str::iter::Bytes<'_0>}::any]:
    Source: '/rustc/library/core/src/str/iter.rs', lines 324:4-326:37
    Name pattern: [core::str::iter::{core::iter::traits::iterator::Iterator<core::str::iter::Bytes<'0>, u8>}::any]
    Visibility: public

**Model:** calls the closure (through its `FnMut` instance, whose failures propagate) on the
remaining bytes in order, stops at the first `true`, and returns whether one was found and the
iterator advanced past every byte it consumed (`ExtModel.sliceIterAny`), as the `all` model of
the same iterator. The Rust function is `self.0.any(f)` (lines 324–329) on
`Copied<slice::Iter<u8>>`, the default `Iterator::any`, which consumes the items up to and
including the first one for which the closure returns `true`. Exact. -/
@[rust_fun
  "core::str::iter::{core::iter::traits::iterator::Iterator<core::str::iter::Bytes<'0>, u8>}::any"]
def core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.any {F : Type}
    (opsfunctionFnMutFTupleU8BoolInst : core.ops.function.FnMut F Std.U8 Bool)
    (self : core.str.iter.Bytes) (f : F) : Result (Bool × core.str.iter.Bytes) := do
  let (b, n) ← ExtModel.sliceIterAny opsfunctionFnMutFTupleU8BoolInst
    (self.inner.slice.val.drop self.inner.i) f
  ok (b, { inner := { self.inner with i := self.inner.i + n } })

/-- [core::str::{str}::is_char_boundary]:
    Source: '/rustc/library/core/src/str/mod.rs', lines 377:4-377:62
    Name pattern: [core::str::{str}::is_char_boundary]
    Visibility: public

**Model:** `ExtModel.isCharBoundary` (lines 377–400: `0` always, the length and beyond exactly the
length, inside when the byte there is not a continuation byte). Defined on every `Str`. Exact. -/
@[rust_fun "core::str::{str}::is_char_boundary"]
def core.str.Str.is_char_boundary (self : Str) (index : Std.Usize) : Result Bool :=
  ok (ExtModel.isCharBoundary self.val index.val)

/-- [core::str::traits::{impl core::ops::index::Index<I, Clause0_Output> for str}::index]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 64:4-64:43
    Name pattern: [core::str::traits::{core::ops::index::Index<str, @I, @Clause0_Output>}::index]
    Visibility: public

**Model:** the `index` of the `SliceIndex` instance (`index.index(self)`, lines 64–66); its
failure propagates. Exact. -/
@[rust_fun
  "core::str::traits::{core::ops::index::Index<str, @I, @Clause0_Output>}::index"]
def Str.Insts.CoreOpsIndexIndex.index {I : Type} {Clause0_Output : Type}
    (sliceindexSliceIndexIStrClause0_OutputInst :
      core.slice.index.SliceIndex I Str Clause0_Output)
    (self : Str) (index : I) : Result Clause0_Output :=
  sliceindexSliceIndexIStrClause0_OutputInst.index index self

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 192:4-192:54
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get]
    Visibility: public

**Model:** `Some` of the bytes `start..end` if `start ≤ end` and both are char boundaries
(`ExtModel.isCharBoundary`, which is `false` beyond the length), otherwise `None` (lines 192–194
forward to `range::Range::get`, lines 263–272, with `check_range`, lines 127–150: `start <= end
<= len`, then `start == len` or a boundary at `start`, and `end == len` or a boundary at `end`).
Defined on every `Str`. Exact. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    (self : core.ops.range.Range Std.Usize) (slice : Str) : Result (Option Str) :=
  if self.start.val ≤ self.end.val ∧ ExtModel.isCharBoundary slice.val self.start.val ∧
      ExtModel.isCharBoundary slice.val self.end.val then
    ok (some (Slice.from ((slice.val.take self.end.val).drop self.start.val)
      (by have := slice.property; simp only [List.length_drop, List.length_take]; omega)))
  else ok none

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 196:4-196:66
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_mut]
    Visibility: public

**Model:** as `get`, with a backward function that writes a returned slice of the same length
back over the bytes `start..end` and otherwise returns the slice unchanged (the model of the
Aeneas library for `[T]`, `core.slice.index.SliceIndexRangeUsizeSlice.get_mut`; lines 196–198,
`range::Range::get_mut`, lines 274–282). No target calls it (a field of the instance). Exact. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_mut"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
    (self : core.ops.range.Range Std.Usize) (slice : Str) :
    Result ((Option Str) × (Option Str → Str)) :=
  if self.start.val ≤ self.end.val ∧ ExtModel.isCharBoundary slice.val self.start.val ∧
      ExtModel.isCharBoundary slice.val self.end.val then
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut self slice
  else ok (none, fun _ => slice)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_unchecked]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 201:4-201:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked]
    Visibility: public

**Model:** `fail undef`, as the model of the Aeneas library for `[T]`
(`core.slice.index.SliceIndexRangeUsizeSlice.get_unchecked`): raw pointers have no value model.
Not exact (stated exception, unreachable): only the safe methods above reach it in Rust, and the
models of those do not call it; no target calls it. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
    (_self : core.ops.range.Range Std.Usize) (_slice : ConstRawPtr Str) :
    Result (ConstRawPtr Str) :=
  fail undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_unchecked_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 229:4-229:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked_mut]
    Visibility: public

**Model:** `fail undef`, as `get_unchecked` (raw pointers have no value model; unreachable). -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked_mut"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
    (_self : core.ops.range.Range Std.Usize) (_slice : MutRawPtr Str) :
    Result (MutRawPtr Str) :=
  fail undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::index]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 249:4-249:48
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index]
    Visibility: public

**Model:** the `get` model, `fail panic` on `None` (`match self.get(slice) { Some(s) => s, None
=> super::slice_error_fail(slice, start, end) }`, lines 249–251 forward to `range::Range::index`,
lines 333–339; `slice_error_fail` panics). Defined on every `Str`. Exact. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
    (self : core.ops.range.Range Std.Usize) (slice : Str) : Result Str := do
  let r ← core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get self slice
  match r with
  | some s => ok s
  | none => fail panic

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::index_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 253:4-253:60
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index_mut]
    Visibility: public

**Model:** as `index`, with the backward function of the Aeneas library model for `[T]`
(`core.slice.index.SliceIndexRangeUsizeSlice.index_mut`; lines 253–255 forward to
`range::Range::index_mut`, lines 341–350). No target calls it (a field of the instance). Exact. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index_mut"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
    (self : core.ops.range.Range Std.Usize) (slice : Str) : Result (Str × (Str → Str)) :=
  if self.start.val ≤ self.end.val ∧ ExtModel.isCharBoundary slice.val self.start.val ∧
      ExtModel.isCharBoundary slice.val self.end.val then
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut self slice
  else fail panic

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeTo<usize>}::get]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 425:4-425:54
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeTo<usize>, str, str>}::get]
    Visibility: public

**Model:** `Some` of the first `end` bytes if `end` is a char boundary (`ExtModel.isCharBoundary`,
`false` beyond the length), otherwise `None` (lines 425–433). Defined on every `Str`. Exact. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeTo<usize>, str, str>}::get"]
def core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    (self : core.ops.range.RangeTo Std.Usize) (slice : Str) : Result (Option Str) :=
  if ExtModel.isCharBoundary slice.val self.end.val then
    ok (some (Slice.from (slice.val.take self.end.val) (ExtModel.length_take_le_max slice _)))
  else ok none

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeTo<usize>}::get_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 435:4-435:66
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeTo<usize>, str, str>}::get_mut]
    Visibility: public

**Model:** as `get`, with the backward function of the Aeneas library model for `[T]`
(`core.slice.index.SliceIndexRangeToUsizeSlice.get_mut`; lines 435–443). No target calls it.
Exact. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeTo<usize>, str, str>}::get_mut"]
def core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
    (self : core.ops.range.RangeTo Std.Usize) (slice : Str) :
    Result ((Option Str) × (Option Str → Str)) :=
  if ExtModel.isCharBoundary slice.val self.end.val then
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut self slice
  else ok (none, fun _ => slice)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeTo<usize>}::get_unchecked]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 445:4-445:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeTo<usize>, str, str>}::get_unchecked]
    Visibility: public

**Model:** `fail undef` (raw pointers have no value model; unreachable, as for `Range`). -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeTo<usize>, str, str>}::get_unchecked"]
def core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
    (_self : core.ops.range.RangeTo Std.Usize) (_slice : ConstRawPtr Str) :
    Result (ConstRawPtr Str) :=
  fail undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeTo<usize>}::get_unchecked_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 450:4-450:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeTo<usize>, str, str>}::get_unchecked_mut]
    Visibility: public

**Model:** `fail undef` (raw pointers have no value model; unreachable, as for `Range`). -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeTo<usize>, str, str>}::get_unchecked_mut"]
def core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
    (_self : core.ops.range.RangeTo Std.Usize) (_slice : MutRawPtr Str) :
    Result (MutRawPtr Str) :=
  fail undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeTo<usize>}::index]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 455:4-455:48
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeTo<usize>, str, str>}::index]
    Visibility: public

**Model:** the `get` model, `fail panic` on `None` (lines 455–461: `slice_error_fail` panics).
Defined on every `Str`. Exact. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeTo<usize>, str, str>}::index"]
def core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
    (self : core.ops.range.RangeTo Std.Usize) (slice : Str) : Result Str :=
  if ExtModel.isCharBoundary slice.val self.end.val then
    ok (Slice.from (slice.val.take self.end.val) (ExtModel.length_take_le_max slice _))
  else fail panic

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeTo<usize>}::index_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 463:4-463:60
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeTo<usize>, str, str>}::index_mut]
    Visibility: public

**Model:** as `index`, with the backward function of the Aeneas library model for `[T]`
(`core.slice.index.SliceIndexRangeToUsizeSlice.index_mut`; lines 463–470). No target calls it.
Exact. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeTo<usize>, str, str>}::index_mut"]
def core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
    (self : core.ops.range.RangeTo Std.Usize) (slice : Str) : Result (Str × (Str → Str)) :=
  if ExtModel.isCharBoundary slice.val self.end.val then
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut self slice
  else fail panic

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 494:4-494:54
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get]
    Visibility: public

**Model:** `Some` of the bytes from `start` if `start` is a char boundary
(`ExtModel.isCharBoundary`, `false` beyond the length), otherwise `None` (lines 494–502).
Defined on every `Str`. Exact. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    (self : core.ops.range.RangeFrom Std.Usize) (slice : Str) : Result (Option Str) :=
  if ExtModel.isCharBoundary slice.val self.start.val then
    ok (some (Slice.from (slice.val.drop self.start.val) (ExtModel.length_drop_le_max slice _)))
  else ok none

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 504:4-504:66
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_mut]
    Visibility: public

**Model:** as `get`, with a backward function that writes a returned slice of the same length
back over the bytes from `start` and otherwise returns the slice unchanged (lines 504–512). No
target calls it. Exact. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_mut"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
    (self : core.ops.range.RangeFrom Std.Usize) (slice : Str) :
    Result ((Option Str) × (Option Str → Str)) :=
  if ExtModel.isCharBoundary slice.val self.start.val then
    ok (some (Slice.from (slice.val.drop self.start.val) (ExtModel.length_drop_le_max slice _)),
      fun s' => match s' with
        | some s' =>
          if h : s'.val.length = slice.val.length - self.start.val then
            Slice.from (slice.val.take self.start.val ++ s'.val) (by
              have := slice.property
              rw [List.length_append, List.length_take]
              omega)
          else slice
        | none => slice)
  else ok (none, fun _ => slice)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_unchecked]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 514:4-514:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked]
    Visibility: public

**Model:** `fail undef` (raw pointers have no value model; unreachable, as for `Range`). -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
    (_self : core.ops.range.RangeFrom Std.Usize) (_slice : ConstRawPtr Str) :
    Result (ConstRawPtr Str) :=
  fail undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_unchecked_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 520:4-520:75
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked_mut]
    Visibility: public

**Model:** `fail undef` (raw pointers have no value model; unreachable, as for `Range`). -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked_mut"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
    (_self : core.ops.range.RangeFrom Std.Usize) (_slice : MutRawPtr Str) :
    Result (MutRawPtr Str) :=
  fail undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::index]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 526:4-526:48
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index]
    Visibility: public

**Model:** the `get` model, `fail panic` on `None` (lines 526–532: `slice_error_fail` panics).
Defined on every `Str`. Exact. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
    (self : core.ops.range.RangeFrom Std.Usize) (slice : Str) : Result Str :=
  if ExtModel.isCharBoundary slice.val self.start.val then
    ok (Slice.from (slice.val.drop self.start.val) (ExtModel.length_drop_le_max slice _))
  else fail panic

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::index_mut]:
    Source: '/rustc/library/core/src/str/traits.rs', lines 534:4-534:60
    Name pattern: [core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index_mut]
    Visibility: public

**Model:** as `index`, with the backward function of `get_mut` (lines 534–542). No target calls
it. Exact. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index_mut"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
    (self : core.ops.range.RangeFrom Std.Usize) (slice : Str) : Result (Str × (Str → Str)) :=
  if ExtModel.isCharBoundary slice.val self.start.val then
    ok (Slice.from (slice.val.drop self.start.val) (ExtModel.length_drop_le_max slice _),
      fun s' =>
        if h : s'.val.length = slice.val.length - self.start.val then
          Slice.from (slice.val.take self.start.val ++ s'.val) (by
            have := slice.property
            rw [List.length_append, List.length_take]
            omega)
        else slice)
  else fail panic

/-- [core::time::{impl core::cmp::PartialEq<core::time::Duration> for core::time::Duration}::eq]:
    Source: '/rustc/library/core/src/time.rs', lines 81:22-81:31
    Name pattern: [core::time::{core::cmp::PartialEq<core::time::Duration, core::time::Duration>}::eq]
    Visibility: public

**Model:** field-wise equality (`#[derive(PartialEq)]` on `Duration { secs: u64, nanos:
Nanoseconds }`, line 81; `Nanoseconds` is a `u32` newtype with derived equality). Exact. -/
@[rust_fun
  "core::time::{core::cmp::PartialEq<core::time::Duration, core::time::Duration>}::eq"]
def core.time.Duration.Insts.CoreCmpPartialEqDuration.eq (self : core.time.Duration)
    (other : core.time.Duration) : Result Bool :=
  ok (decide (self.secs = other.secs ∧ self.nanos = other.nanos))

/-- [core::time::{impl core::cmp::Eq for core::time::Duration}::assert_fields_are_eq]:
    Source: '/rustc/library/core/src/time.rs', lines 81:33-81:35
    Name pattern: [core::time::{core::cmp::Eq<core::time::Duration>}::assert_fields_are_eq]
    Visibility: public

**Model:** `ok ()` (the derived `Eq` method only asserts the field types at compile time,
line 81). Exact. -/
@[rust_fun
  "core::time::{core::cmp::Eq<core::time::Duration>}::assert_fields_are_eq"]
def core.time.Duration.Insts.CoreCmpEq.assert_fields_are_eq (_self : core.time.Duration) :
    Result Unit :=
  ok ()

/-- [core::time::{impl core::cmp::PartialOrd<core::time::Duration> for core::time::Duration}::partial_cmp]:
    Source: '/rustc/library/core/src/time.rs', lines 81:37-81:47
    Name pattern: [core::time::{core::cmp::PartialOrd<core::time::Duration, core::time::Duration>}::partial_cmp]
    Visibility: public

**Model:** `Some` of the `Ord` model (`#[derive(PartialOrd)]`, line 81: the fields in order,
`u64` and `u32` totally ordered). Exact. -/
@[rust_fun
  "core::time::{core::cmp::PartialOrd<core::time::Duration, core::time::Duration>}::partial_cmp"]
def core.time.Duration.Insts.CoreCmpPartialOrdDuration.partial_cmp (self : core.time.Duration)
    (other : core.time.Duration) : Result (Option Ordering) :=
  ok (some ((compare self.secs.val other.secs.val).then (compare self.nanos.val other.nanos.val)))

/-- [core::time::{impl core::cmp::Ord for core::time::Duration}::cmp]:
    Source: '/rustc/library/core/src/time.rs', lines 81:49-81:52
    Name pattern: [core::time::{core::cmp::Ord<core::time::Duration>}::cmp]
    Visibility: public

**Model:** the lexicographic order of `(secs, nanos)` (`#[derive(Ord)]`, line 81: the fields in
declaration order). Exact. -/
@[rust_fun "core::time::{core::cmp::Ord<core::time::Duration>}::cmp"]
def core.time.Duration.Insts.CoreCmpOrd.cmp (self : core.time.Duration)
    (other : core.time.Duration) : Result Ordering :=
  ok ((compare self.secs.val other.secs.val).then (compare self.nanos.val other.nanos.val))

/-- [core::time::{core::time::Duration}::from_secs]:
    Source: '/rustc/library/core/src/time.rs', lines 306:4-306:49
    Name pattern: [core::time::{core::time::Duration}::from_secs]
    Visibility: public

**Model:** `secs` seconds and no nanoseconds (`Duration { secs, nanos: Nanoseconds::ZERO }`,
lines 306–308). Exact. -/
@[rust_fun "core::time::{core::time::Duration}::from_secs"]
def core.time.Duration.from_secs (secs : Std.U64) : Result core.time.Duration :=
  ok { secs, nanos := 0#u32, nanos_lt := by decide }

/-- [core::time::{core::time::Duration}::from_millis]:
    Source: '/rustc/library/core/src/time.rs', lines 326:4-326:53
    Name pattern: [core::time::{core::time::Duration}::from_millis]
    Visibility: public

**Model:** `millis / 1000` seconds and `(millis % 1000) * 1_000_000` nanoseconds (lines 326–334).
Exact. -/
@[rust_fun "core::time::{core::time::Duration}::from_millis"]
def core.time.Duration.from_millis (millis : Std.U64) : Result core.time.Duration :=
  ok { secs := ⟨BitVec.ofNat 64 (millis.val / 1000)⟩,
       nanos := ⟨BitVec.ofNat 32 (millis.val % 1000 * 1000000)⟩,
       nanos_lt := ExtModel.val_u32_ofNat_lt _ (by
         have h : millis.val % 1000 < 1000 := Nat.mod_lt _ (by decide)
         omega) }

/-- [core::time::{core::time::Duration}::saturating_mul]:
    Source: '/rustc/library/core/src/time.rs', lines 903:4-903:59
    Name pattern: [core::time::{core::time::Duration}::saturating_mul]
    Visibility: public

**Model:** with `t = nanos * rhs` and `s = secs * rhs + t / 10^9`: `Duration { secs: s, nanos: t %
10^9 }` if `s ≤ u64::MAX`, otherwise `Duration::MAX` (`u64::MAX` seconds and `999_999_999`
nanoseconds) (lines 903–908: `checked_mul`, lines 872–885, computes `t` in `u64` without
overflow, then `secs.checked_mul(rhs)` and `checked_add(t / 10^9)`; `None` exactly when `s`
exceeds `u64::MAX`, and then `Duration::MAX`, line 252). Exact. -/
@[rust_fun "core::time::{core::time::Duration}::saturating_mul"]
def core.time.Duration.saturating_mul (self : core.time.Duration) (rhs : Std.U32) :
    Result core.time.Duration :=
  let t := self.nanos.val * rhs.val
  let s := self.secs.val * rhs.val + t / 1000000000
  if s ≤ U64.max then
    ok { secs := ⟨BitVec.ofNat 64 s⟩, nanos := ⟨BitVec.ofNat 32 (t % 1000000000)⟩,
         nanos_lt := ExtModel.val_u32_ofNat_lt _ (Nat.mod_lt _ (by decide)) }
  else
    ok { secs := ⟨BitVec.ofNat 64 U64.max⟩, nanos := 999999999#u32, nanos_lt := by decide }

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::insert]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1332:4-1332:53
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::insert]
    Visibility: public

**Model:** if an entry with a key equal to `k` exists, its value is replaced by `v` and the old
value returned (the stored key is kept and `k` dropped); otherwise `(k, v)` is appended and
`None` returned. The Rust function is `self.base.insert(k, v)` (lines 1332–1334), i.e. hashbrown
0.17.1 `HashMap::insert` (`src/map.rs` lines 1806–1822): it probes with
`equivalent_key(&k)`, i.e. `k == stored.borrow()` (`src/lib.rs` lines 151–159), and either
`mem::replace`s the slot's value or inserts the pair. Equality goes through the `Eq` instance of
`K` in that orientation (its failure propagates); hashing is not modelled, for the reason given
at `std.collections.hash.map.HashMap.get` (faithful for `Hash`/`Eq` instances that agree and do
not fail; the instances here are `HeaderName`, whose equality and hash are functions of its text,
and, since translation patch 25, `K = Cow<'static, str>` (`add_route`), whose `Hash` hashes
`&**self` (`alloc/src/borrow.rs` lines 446–454) and whose equality is that of the `str`s it derefs
to (lines 386–395); see the `Cow` models of the section "`ToolRouter` registration and
visibility").
Appending a new key gives an entry order that is not Rust's (Rust's order follows the hash table
and is unspecified): no statement may depend on the order of the entries (the review rule
"`HashSet` order" of docs/TRUSTED_BASE.md, extended to `HashMap` entries by the human decisions of
2026-12-09). Not modelled: the allocation of the table growth (memory convention). -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::insert"]
def std.collections.hash.map.HashMap.insert
    {K : Type} {V : Type} {S : Type} {A : Type} {Clause2_Hasher : Type}
    (corecmpEqInst : core.cmp.Eq K) (_corehashHashInst : core.hash.Hash K)
    (_corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher)
    (self : std.collections.hash.map.HashMap K V S A) (k : K) (v : V) :
    Result ((Option V) × (std.collections.hash.map.HashMap K V S A)) := do
  let r ← ExtModel.hashMapInsertEntries corecmpEqInst k v self.entries
  match r with
  | (some old, entries) => ok (some old, { self with entries })
  | (none, _) => ok (none, { self with entries := self.entries ++ [(k, v)] })

/-- [alloc::rcs::arc::{alloc::rcs::arc::Arc<T>}::new]:
    Source: '/rustc/library/alloc/src/rcs/arc.rs', lines 438:4-438:33
    Name pattern: [alloc::rcs::arc::{alloc::rcs::arc::Arc<@T>}::new]
    Visibility: public

**Model:** the value in a new `Arc` (`Arc { ptr, alloc }` over a new `ArcInner { strong: 1,
weak: 1, data }`, lines 438–448); the counts are not modelled (`alloc.rcs.arc.Arc`). Exact. -/
@[rust_fun "alloc::rcs::arc::{alloc::rcs::arc::Arc<@T>}::new"]
def alloc.rcs.arc.Arc.new {T : Type} (data : T) : Result (alloc.rcs.arc.Arc T) :=
  ok { data }

/-- [alloc::rcs::arc::{impl core::convert::From<alloc::string::String> for alloc::rcs::arc::Arc<str>}::from]:
    Source: '/rustc/library/alloc/src/rcs/arc.rs', lines 4173:4-4173:34
    Name pattern: [alloc::rcs::arc::{core::convert::From<alloc::rcs::arc::Arc<str>, alloc::string::String>}::from]
    Visibility: public

**Model:** an `Arc<str>` of the string's UTF-8 bytes (`Arc::from(&v[..])`, lines 4161–4175, which
copies the bytes into a new allocation), through the `String::as_bytes` model (`fail
maximumSizeExceeded` only for a Lean `String` longer than `Usize.max` bytes, which no Rust
`String` is). Exact. -/
@[rust_fun
  "alloc::rcs::arc::{core::convert::From<alloc::rcs::arc::Arc<str>, alloc::string::String>}::from"]
def alloc.rcs.arc.ArcStr.Insts.CoreConvertFromString.from (v : String) :
    Result (alloc.rcs.arc.Arc Str) := do
  let data ← alloc.string.String.as_bytes v
  ok { data }

/-- [alloc::string::{alloc::string::String}::from_utf8_lossy]:
    Source: '/rustc/library/alloc/src/string.rs', lines 632:4-632:52
    Name pattern: [alloc::string::{alloc::string::String}::from_utf8_lossy]
    Visibility: public

**Model:** `Borrowed(v)` if the bytes are valid UTF-8 (`ExtModel.strOfBytes?`, the set that
`core::str::from_utf8` accepts; then `utf8_chunks` yields at most one chunk, with an empty invalid
part, and the function returns `Cow::Borrowed(first_valid)`, which is all of `v`; `""` for no
byte), otherwise `Owned` of the chars of `ExtModel.utf8LossyChars`: each valid sequence decoded,
one `U+FFFD` per maximal invalid subpart (lines 632–658; `Utf8Chunks::next`,
`core/src/str/lossy.rs` lines 201–288), through `ExtModel.growString` (the result is pushed into
a `String`, whose growth panics above `isize::MAX` bytes). Exact (human decision TRD4). -/
@[rust_fun "alloc::string::{alloc::string::String}::from_utf8_lossy"]
def alloc.string.String.from_utf8_lossy (v : Slice Std.U8) :
    Result (alloc.borrow.Cow Str String) :=
  match ExtModel.strOfBytes? v.val with
  | some _ => ok (alloc.borrow.Cow.Borrowed v)
  | none => do
    let s ← ExtModel.growString (String.ofList (ExtModel.utf8LossyChars v.val))
    ok (alloc.borrow.Cow.Owned s)

/-- [alloc::string::{alloc::string::String}::len]:
    Source: '/rustc/library/alloc/src/string.rs', lines 1914:4-1914:36
    Name pattern: [alloc::string::{alloc::string::String}::len]
    Visibility: public

**Model:** the number of UTF-8 bytes (`self.vec.len()`, lines 1914–1916), through the
`String::as_bytes` model (`fail maximumSizeExceeded` only for a Lean `String` longer than
`Usize.max` bytes, which no Rust `String` is). Exact. -/
@[rust_fun "alloc::string::{alloc::string::String}::len"]
def alloc.string.String.len (self : String) : Result Std.Usize := do
  let b ← alloc.string.String.as_bytes self
  ok (Slice.len b)

/-- [http::error::{impl core::fmt::Debug for http::error::Error}::fmt]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/error.rs', lines 35:4-35:56
    Name pattern: [http::error::{core::fmt::Debug<http::error::Error>}::fmt]
    Visibility: public

**Model (total, not exact; a stated exception, as `ParseIntError`'s `Debug`):** `Ok(())` and the
formatter unchanged; the text `http::Error(..)` written (lines 35–42) is not modelled.
`core::fmt::Formatter` is opaque in the Aeneas library, so no exact model exists. It is reached
only through `Result::expect` in TR14 `validate_protocol_version_header`, whose `Err` path is
`fail panic` whatever the formatter holds (`core.result.Result.expect` of the Aeneas library),
and that path is never taken (`Builder::body` returns `Ok` for the builder of TR14). -/
@[rust_fun "http::error::{core::fmt::Debug<http::error::Error>}::fmt"]
def http.error.Error.Insts.CoreFmtDebug.fmt (_self : http.error.Error)
    (f : core.fmt.Formatter) : Result ((core.result.Result Unit core.fmt.Error) ×
    core.fmt.Formatter) :=
  ok (core.result.Result.Ok (), f)

/-- [http::error::{impl core::convert::From<!> for http::error::Error}::from]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/error.rs', lines 143:4-143:51
    Name pattern: [http::error::{core::convert::From<http::error::Error, !>}::from]
    Visibility: public

**Model:** the empty match on the argument (`impl From<std::convert::Infallible> for Error`,
lines 142–146: `match err {}`; `Infallible` is `!`, which has no value). Exact. -/
@[rust_fun "http::error::{core::convert::From<http::error::Error, !>}::from"]
def http.error.Error.Insts.CoreConvertFromNever.from (err : Never) : Result http.error.Error :=
  nomatch err

/-- [http::header::name::{impl core::cmp::PartialEq<http::header::name::HeaderName> for http::header::name::HeaderName}::eq]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/name.rs', lines 32:20-32:29
    Name pattern: [http::header::name::{core::cmp::PartialEq<http::header::name::HeaderName, http::header::name::HeaderName>}::eq]
    Visibility: public

**Model:** equality of the texts (the derived `PartialEq` of `HeaderName` and `Repr<Custom>`,
lines 32–47: the same `Standard` variant or equal `Custom` bytes; the text determines the
variant, `http.header.name.HeaderName`). Exact. -/
@[rust_fun
  "http::header::name::{core::cmp::PartialEq<http::header::name::HeaderName, http::header::name::HeaderName>}::eq"]
def http.header.name.HeaderName.Insts.CoreCmpPartialEqHeaderName.eq
    (self : http.header.name.HeaderName) (other : http.header.name.HeaderName) : Result Bool :=
  ok (decide (self.text.val = other.text.val))

/-- [http::header::name::{impl core::cmp::Eq for http::header::name::HeaderName}::assert_fields_are_eq]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/name.rs', lines 32:16-32:18
    Name pattern: [http::header::name::{core::cmp::Eq<http::header::name::HeaderName>}::assert_fields_are_eq]
    Visibility: public

**Model:** `ok ()` (the derived `Eq` method only asserts the field types at compile time,
line 32). Exact. -/
@[rust_fun
  "http::header::name::{core::cmp::Eq<http::header::name::HeaderName>}::assert_fields_are_eq"]
def http.header.name.HeaderName.Insts.CoreCmpEq.assert_fields_are_eq
    (_self : http.header.name.HeaderName) : Result Unit :=
  ok ()

/-- [http::header::name::{impl core::hash::Hash for http::header::name::HeaderName}::hash]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/name.rs', lines 32:31-32:35
    Name pattern: [http::header::name::{core::hash::Hash<http::header::name::HeaderName>}::hash]
    Visibility: public

**Model:** writes the byte strings `ExtModel.headerNameHashBytes` of the text through the
hasher instance, one `write` each, in order (for a standard name with index `k`,
`ExtModel.standardHeaderIndex?`, the eight bytes of `0` and of `k`; for any other name the eight
bytes of `1` and the text) (the derived `Hash` of `HeaderName` and of `Repr`,
lines 32 and 43, with `impl Hash for Custom`, lines 1598–1603; each `write_isize` of a
discriminant is one `write` of its eight native-endian bytes, the default methods of `Hasher`,
`core/src/hash/mod.rs` lines 392–394 and 429–431, which `DefaultHasher` does not override,
`std/src/hash/random.rs` lines 125–143). Exact on the 64-bit little-endian targets. No model
hashes a key (`HashMap::insert` compares keys only); the instance is required by its signature. -/
@[rust_fun
  "http::header::name::{core::hash::Hash<http::header::name::HeaderName>}::hash"]
def http.header.name.HeaderName.Insts.CoreHashHash.hash {__H : Type}
    (corehashHasherInst : core.hash.Hasher __H) (self : http.header.name.HeaderName)
    (state : __H) : Result __H :=
  match ExtModel.standardHeaderIndex? self.text.val with
  | some k => do
    let st ← corehashHasherInst.write state (ExtModel.leBytes8Slice 0)
    corehashHasherInst.write st (ExtModel.leBytes8Slice k)
  | none => do
    let st ← corehashHasherInst.write state (ExtModel.leBytes8Slice 1)
    corehashHasherInst.write st self.text

/-- [http::header::name::{http::header::name::HeaderName}::from_static]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/name.rs', lines 1240:4-1240:61
    Name pattern: [http::header::name::{http::header::name::HeaderName}::from_static]
    Visibility: public

**Model:** the name with the same text if it is one of the 81 standard names or passes the
`HEADER_CHARS_H2` check (`ExtModel.isStaticCustomName`: nonempty, at most 65535 bytes, lowercase
`tchar`s only), otherwise `fail panic` (lines 1240–1266: `StandardHeader::from_bytes`, then the
check, then `panic!("HeaderName::from_static with invalid bytes")`). Every standard name passes
the check, so the test is the check alone. Exact. -/
@[rust_fun "http::header::name::{http::header::name::HeaderName}::from_static"]
def http.header.name.HeaderName.from_static (src : Str) : Result http.header.name.HeaderName :=
  if ExtModel.isStaticCustomName src.val then ok { text := src } else fail panic

/-- [http::header::name::{http::header::name::HeaderName}::as_str]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/name.rs', lines 1272:4-1272:32
    Name pattern: [http::header::name::{http::header::name::HeaderName}::as_str]
    Visibility: public

**Model:** the text (lines 1272–1277). Exact. -/
@[rust_fun "http::header::name::{http::header::name::HeaderName}::as_str"]
def http.header.name.HeaderName.as_str (self : http.header.name.HeaderName) : Result Str :=
  ok self.text

/-- [http::header::value::{http::header::value::HeaderValue}::from_str]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/value.rs', lines 105:4-105:73
    Name pattern: [http::header::value::{http::header::value::HeaderValue}::from_str]
    Visibility: public

**Model:** `Ok` of the value with the same bytes, not sensitive, if every byte is accepted by
`is_valid_ascii` (`ExtModel.isValidHeaderAscii`: `32 ≤ b < 127` or the tab `9`), otherwise
`Err(InvalidHeaderValue)` (lines 105–111 through `try_from_generic`, lines 216–233, with
`Bytes::copy_from_slice`). Exact. -/
@[rust_fun "http::header::value::{http::header::value::HeaderValue}::from_str"]
def http.header.value.HeaderValue.from_str (src : Str) :
    Result (core.result.Result http.header.value.HeaderValue
      http.header.value.InvalidHeaderValue) :=
  if src.val.all ExtModel.isValidHeaderAscii then
    ok (core.result.Result.Ok { inner := { data := src }, sensitive := false })
  else ok (core.result.Result.Err {})

/-- [http::header::value::{http::header::value::HeaderValue}::to_str]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/value.rs', lines 248:4-248:52
    Name pattern: [http::header::value::{http::header::value::HeaderValue}::to_str]
    Visibility: public

**Model:** `Ok` of the bytes if every byte is accepted by `is_valid_ascii`
(`ExtModel.headerValueText?`), otherwise `Err(ToStrError)` (lines 248–261). Exact. -/
@[rust_fun "http::header::value::{http::header::value::HeaderValue}::to_str"]
def http.header.value.HeaderValue.to_str (self : http.header.value.HeaderValue) :
    Result (core.result.Result Str http.header.value.ToStrError) :=
  match ExtModel.headerValueText? self with
  | some s => ok (core.result.Result.Ok s)
  | none => ok (core.result.Result.Err {})

/-- [http::response::{http::response::Response<()>}::builder]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/response.rs', lines 226:4-226:31
    Name pattern: [http::response::{http::response::Response<()>}::builder]
    Visibility: public

**Model:** the builder of the default head (`Builder::new()`, lines 226–228; `Builder::new` is
`Builder::default()`, lines 536–538; the `Default` of `Builder` is `Builder { inner:
Ok(Parts::new()) }`, lines 759–766; `ExtModel.defaultResponseParts`). Exact. -/
@[rust_fun "http::response::{http::response::Response<()>}::builder"]
def http.response.ResponseTuple.builder : Result http.response.Builder :=
  ok { inner := core.result.Result.Ok ExtModel.defaultResponseParts }

/-- [http::response::{http::response::Builder}::status]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/response.rs', lines 554:4-557:62
    Name pattern: [http::response::{http::response::Builder}::status]
    Visibility: public

**Model:** on a builder holding a head, the head with the status that the `TryInto` instance
returns, or the error that the `Into` instance makes of its error; a builder holding an error is
returned unchanged (lines 554–563: `self.and_then(move |mut head| { head.status =
status.try_into().map_err(Into::into)?; Ok(head) })`, with `and_then`, lines 749–756, applying
the closure only to `Ok`). Failures of the instances propagate. Exact. -/
@[rust_fun "http::response::{http::response::Builder}::status"]
def http.response.Builder.status {T : Type} {Clause0_Error : Type}
    (coreconvertTryIntoTStatusCodeClause0_ErrorInst :
      core.convert.TryInto T http.status.StatusCode Clause0_Error)
    (coreconvertIntoClause0_ErrorErrorInst : core.convert.Into Clause0_Error http.error.Error)
    (self : http.response.Builder) (status : T) : Result http.response.Builder :=
  match self.inner with
  | core.result.Result.Ok head => do
    let r ← coreconvertTryIntoTStatusCodeClause0_ErrorInst.try_into status
    match r with
    | core.result.Result.Ok sc => ok { inner := core.result.Result.Ok { head with status := sc } }
    | core.result.Result.Err e => do
      let e' ← coreconvertIntoClause0_ErrorErrorInst.into e
      ok { inner := core.result.Result.Err e' }
  | core.result.Result.Err e => ok { inner := core.result.Result.Err e }

/-- [http::response::{http::response::Builder}::body]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/response.rs', lines 743:4-743:56
    Name pattern: [http::response::{http::response::Builder}::body]
    Visibility: public

**Model:** `Ok` of the response with the builder's head and `body`, or the builder's error
(`self.inner.map(move |head| Response { head, body })`, lines 743–745). Exact. -/
@[rust_fun "http::response::{http::response::Builder}::body"]
def http.response.Builder.body {T : Type} (self : http.response.Builder) (body : T) :
    Result (core.result.Result (http.response.Response T) http.error.Error) :=
  match self.inner with
  | core.result.Result.Ok head => ok (core.result.Result.Ok { head, bodyValue := body })
  | core.result.Result.Err e => ok (core.result.Result.Err e)

/-- [http::status::{http::status::StatusCode}::BAD_REQUEST]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/status.rs', lines
    310:12-310:40 (expanded at lines 326:0-525:1)
    Name pattern: [http::status::{http::status::StatusCode}::BAD_REQUEST]
    Visibility: public

**Model:** the code `400` (`(400, BAD_REQUEST, "Bad Request")`, line 399, through
`status_codes!`, lines 300–324). Exact (human decision TRD2). -/
@[rust_const "http::status::{http::status::StatusCode}::BAD_REQUEST"]
def http.status.StatusCode.BAD_REQUEST : Result http.status.StatusCode :=
  ok { code := 400#u16, code_range := by decide }

/-- [http::status::{http::status::StatusCode}::OK]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/status.rs', lines
    310:12-310:40 (expanded at lines 326:0-525:1)
    Name pattern: [http::status::{http::status::StatusCode}::OK]
    Visibility: public

**Model:** the code `200` (`(200, OK, "OK")`, line 342, through `status_codes!`). Exact. -/
@[rust_const "http::status::{http::status::StatusCode}::OK"]
def http.status.StatusCode.OK : Result http.status.StatusCode :=
  ok { code := 200#u16, code_range := by decide }

/-- [http::status::{http::status::StatusCode}::NOT_FOUND]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/status.rs', lines
    310:12-310:40 (expanded at lines 326:0-525:1)
    Name pattern: [http::status::{http::status::StatusCode}::NOT_FOUND]
    Visibility: public

**Model:** the code `404` (`(404, NOT_FOUND, "Not Found")`, line 411, through `status_codes!`).
Exact. -/
@[rust_const "http::status::{http::status::StatusCode}::NOT_FOUND"]
def http.status.StatusCode.NOT_FOUND : Result http.status.StatusCode :=
  ok { code := 404#u16, code_range := by decide }

/-- [http::uri::authority::{http::uri::authority::Authority}::host]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/uri/authority.rs', lines 140:4-140:30
    Name pattern: [http::uri::authority::{http::uri::authority::Authority}::host]
    Visibility: public

**Model:** `ok` of the `Str` of the UTF-8 bytes of the host `ExtModel.authorityHost`, a Lean
`String` (`ExtModel.SliceString.toStr`), computed from the text (human decision HVD3; opaque before,
TRD3 and TRD8). Never fails. Rust (`host(self.as_str())`, lines 140–142) panics on a text whose part
after the last `@` is empty or starts with `[` without a `]`; `Authority::try_from` accepts no such
text, and every `Authority` that a caller can get is parsed (the empty one, `Authority::empty`,
lines 31–35, stays inside a `Uri`, whose `authority()` then is `None`, `uri/mod.rs` lines 548–554).
-/
@[rust_fun "http::uri::authority::{http::uri::authority::Authority}::host"]
def http.uri.authority.Authority.host (self : http.uri.authority.Authority) : Result Str :=
  ok (ExtModel.authorityHost self).toStr

/-- [http::uri::authority::{http::uri::authority::Authority}::port_u16]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/uri/authority.rs', lines 196:4-196:41
    Name pattern: [http::uri::authority::{http::uri::authority::Authority}::port_u16]
    Visibility: public

**Model:** `ok` of the port `ExtModel.authorityPortU16`, computed from the text (human decision
HVD3; opaque before, TRD3). Exact. Never fails (lines 196–198, `self.port().map(|p| p.as_u16())`;
`port()`, lines 179–184, is `rfind(':')` and `Port::from_str(&bytes[i + 1..]).ok()`, which parses
the text after the last `:` as a `u16`, so a port that is not a `u16` gives `None`, not a failure;
the parser of the authority, `validate_authority_bytes`, lines 494 ff., does not check the port). -/
@[rust_fun "http::uri::authority::{http::uri::authority::Authority}::port_u16"]
def http.uri.authority.Authority.port_u16 (self : http.uri.authority.Authority) :
    Result (Option Std.U16) :=
  ok (ExtModel.authorityPortU16 self)

/-- [http::uri::authority::{impl core::convert::TryFrom<&'_0 str, http::uri::InvalidUri> for http::uri::authority::Authority}::try_from]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/uri/authority.rs', lines 385:4-385:53
    Name pattern: [http::uri::authority::{core::convert::TryFrom<http::uri::authority::Authority, &'0 str, http::uri::InvalidUri>}::try_from]
    Visibility: public

**Model:** `ok` of the outcome `ExtModel.authorityTryFrom` of the bytes, computed (human decision
HVD3; opaque before, TRD3). Exact, with the error kind. Never fails: the parser returns `Err` for
every input it rejects (lines 382–388). -/
@[rust_fun
  "http::uri::authority::{core::convert::TryFrom<http::uri::authority::Authority, &'0 str, http::uri::InvalidUri>}::try_from"]
def http.uri.authority.Authority.Insts.CoreConvertTryFromShared0StrInvalidUri.try_from
    (s : Str) :
    Result (core.result.Result http.uri.authority.Authority http.uri.InvalidUri) :=
  ok (ExtModel.authorityTryFrom s.val)

/-- [http::uri::{http::uri::Uri}::scheme_str]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/uri/mod.rs', lines 502:4-502:44
    Name pattern: [http::uri::{http::uri::Uri}::scheme_str]
    Visibility: public

**Model:** `ok` of the `Str` of the UTF-8 bytes of the opaque scheme `ExtModel.uriSchemeStr`, a
Lean `String` (`ExtModel.SliceString.toStr`), `None` where it is `None` (TRD3, UTF-8 by
construction since the human decision TRD8 of 2026-12-10; no-content rule). Never fails (lines
502–508). -/
@[rust_fun "http::uri::{http::uri::Uri}::scheme_str"]
def http.uri.Uri.scheme_str (self : http.uri.Uri) : Result (Option Str) :=
  ok ((ExtModel.uriSchemeStr self).map ExtModel.SliceString.toStr)

/-- [http::uri::{http::uri::Uri}::authority]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/uri/mod.rs', lines 548:4-548:49
    Name pattern: [http::uri::{http::uri::Uri}::authority]
    Visibility: public

**Model:** `ok` of the opaque authority `ExtModel.uriAuthority` (TRD3; no-content rule).
Never fails (lines 548–554). -/
@[rust_fun "http::uri::{http::uri::Uri}::authority"]
def http.uri.Uri.authority (self : http.uri.Uri) :
    Result (Option http.uri.authority.Authority) :=
  ok (ExtModel.uriAuthority self)

/-- [http::uri::{impl core::convert::TryFrom<&'_0 str, http::uri::InvalidUri> for http::uri::Uri}::try_from]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/uri/mod.rs', lines 722:4-722:53
    Name pattern: [http::uri::{core::convert::TryFrom<http::uri::Uri, &'0 str, http::uri::InvalidUri>}::try_from]
    Visibility: public

**Model:** `ok` of the opaque outcome `ExtModel.uriTryFrom` of the bytes (TRD3;
no-content rule). Never fails: the parser returns `Err` for every input it rejects (lines
718–725). -/
@[rust_fun
  "http::uri::{core::convert::TryFrom<http::uri::Uri, &'0 str, http::uri::InvalidUri>}::try_from"]
def http.uri.Uri.Insts.CoreConvertTryFromShared0StrInvalidUri.try_from (t : Str) :
    Result (core.result.Result http.uri.Uri http.uri.InvalidUri) :=
  ok (ExtModel.uriTryFrom t.val)

/-- [rmcp::transport::common::http_header::prim::header_name_string] (patch 23, hunk H1: the
original `name.to_string()` of TR01).
    Source: 'crates/rmcp/src/transport/common/http_header.rs', lines 91:4-93:5

**Model:** the `String` of the name's text (`ToString` through `Display for HeaderName`,
`http-1.6.0/src/header/name.rs` lines 1316–1320: `fmt::Display::fmt(self.as_str(), fmt)`, which
writes the text unchanged with no width), through the `str::to_owned` model (`fail undef` only
for bytes that are not UTF-8, which no header name is: its bytes are ASCII `tchar`s). Exact. -/
def transport.common.http_header.prim.header_name_string
    (headerName : http.header.name.HeaderName) : Result String :=
  Str.Insts.AllocBorrowToOwnedString.to_owned headerName.text

/-- [rmcp::transport::common::http_header::prim::find] (patch 23, hunk H2: the original
`header_lowercase.find(scope_key)` of TR02).
    Source: 'crates/rmcp/src/transport/common/http_header.rs', lines 95:4-97:5

**Model:** the index of the first occurrence of the bytes of `needle` in `haystack`
(`ExtModel.findBytes`), `None` if they do not occur (`str::find` with a `&str` pattern). Defined
on every `Str`. Exact. -/
def transport.common.http_header.prim.find (haystack : Str) (needle : Str) :
    Result (Option Std.Usize) :=
  ok ((ExtModel.findBytes needle.val haystack.val).map ExtModel.usize)

/-- [rmcp::transport::common::http_header::prim::strip_quote] (patch 23, hunk H2: the original
`value_slice.strip_prefix('"')` of TR02).
    Source: 'crates/rmcp/src/transport/common/http_header.rs', lines 99:4-101:5

**Model:** `Some` of the bytes after the first if that is `"` (34), otherwise `None`
(`str::strip_prefix` with a `char` pattern: `core/src/str/mod.rs` lines 2478–2480,
`prefix.strip_prefix_of(self)`; for a one-byte char the prefix test of its byte). Defined on
every `Str`. Exact. -/
def transport.common.http_header.prim.strip_quote (value : Str) : Result (Option Str) :=
  match value.val with
  | b :: _ =>
    if b.val = 34 then
      ok (some (Slice.from (value.val.drop 1) (ExtModel.length_drop_le_max value _)))
    else ok none
  | [] => ok none

/-- [rmcp::transport::common::http_header::prim::find_quote] (patch 23, hunk H2: the original
`stripped.find('"')` of TR02).
    Source: 'crates/rmcp/src/transport/common/http_header.rs', lines 103:4-105:5

**Model:** the index of the first byte `"` (34), `None` if there is none (`str::find` with a
`char` pattern; in UTF-8 the byte 34 occurs only as that char). Defined on every `Str`. Exact. -/
def transport.common.http_header.prim.find_quote (value : Str) : Result (Option Std.Usize) :=
  ok ((value.val.findIdx? (fun b => decide (b.val = 34))).map ExtModel.usize)

/-- [rmcp::transport::common::http_header::prim::find_scope_end] (patch 23, hunk H2: the original
`value_slice.find(|c: char| c == ',' || c == ';' || c.is_whitespace())` of TR02).
    Source: 'crates/rmcp/src/transport/common/http_header.rs', lines 107:4-109:5

**Model:** the index of the first `,` (44), `;` (59) or UTF-8-encoded `White_Space` char
(`ExtModel.whitespaceUtf8`), `None` if there is none (`ExtModel.findEncoded`; `str::find` with a
char predicate, `core/src/str/pattern.rs`, `CharPredicateSearcher`; `char::is_whitespace` at
`ExtModel.whitespaceCodePoints`). Defined on every `Str`; it equals the char-level search on
valid UTF-8 (every Rust `&str`; see `ExtModel.findEncoded`). -/
def transport.common.http_header.prim.find_scope_end (value : Str) :
    Result (Option Std.Usize) :=
  ok ((ExtModel.findEncoded ([[44#u8], [59#u8]] ++ ExtModel.whitespaceUtf8) value.val).map
    ExtModel.usize)

/-- [rmcp::transport::common::server_side_http::prim::new_v4_string] (patch 23, hunk U1: the
original `uuid::Uuid::new_v4().to_string()` of TR03).
    Source: 'crates/rmcp/src/transport/common/server_side_http.rs', lines 25:4-27:5

**Model:** the hyphenated lowercase text (`ExtModel.uuidHyphenated`) of the version-4 bits
(`ExtModel.uuidV4Bits`) of the opaque random value `ExtModel.uuidRandomBits` (`ToString` through
`Display for Uuid`, `uuid-1.26.1/src/fmt.rs` lines 31–35 and 55–59: `LowerHex` of the
`Hyphenated` form, `f.write_str(self.encode_lower(..))`, lines 1154–1158, which writes the 36
bytes with no width). Exact up to the random value. Stated exception: Rust's `getrandom` path
panics when the operating system's random source fails (`src/rng.rs` lines 53–63); the model
never fails. Allocation is not modelled (memory convention). -/
def transport.common.server_side_http.prim.new_v4_string : Result String :=
  ok (ExtModel.uuidHyphenated (ExtModel.uuidV4Bits ExtModel.uuidRandomBits.val))

/-- [rmcp::transport::streamable_http_server::session::local::prim::split_once] (patch 23, hunk E1:
the original `s.split_once("/")` of TR08).
    Source: 'crates/rmcp/src/transport/streamable_http_server/session/local.rs', lines 1314:4-1316:5

**Model:** `Some` of the bytes before and after the first occurrence of the bytes of `delimiter`
(`ExtModel.findBytes`), `None` if they do not occur (`str::split_once` with a `&str` pattern,
`core/src/str/mod.rs` lines 2005–2009: `let (start, end) =
delimiter.into_searcher(self).next_match()?;`, then the slices before `start` and from `end`).
Defined on every `Str`. Exact. -/
def transport.streamable_http_server.session.local.prim.split_once (value : Str)
    (delimiter : Str) : Result (Option (Str × Str)) :=
  match ExtModel.findBytes delimiter.val value.val with
  | none => ok none
  | some i =>
    ok (some (Slice.from (value.val.take i) (ExtModel.length_take_le_max value _),
      Slice.from (value.val.drop (i + delimiter.val.length)) (ExtModel.length_drop_le_max value _)))

/-- [rmcp::transport::streamable_http_server::tower::prim::char_at] (patch 23, hunk S1: a new
function, not an upstream expression: the char at a byte index for the loop that replaces the
`split` of `split_unquoted`; that its `expect` never fails there is the S1 argument of the patch
header).
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 191:4-197:5

**Model:** `fail panic` if `index` is not a char boundary (`ExtModel.isCharBoundary`, `false`
beyond the length: `value[index..]` panics) or equals the length (`chars().next()` is `None`
and `expect` panics); otherwise the char that begins at `index` and its UTF-8 length
(`ExtModel.utf8FirstChar?`; `char::len_utf8` of a decoded char is the length of its encoding),
and `fail undef` if the bytes there are not the encoding of a char, which no Rust `&str` is.
Exact on valid UTF-8. -/
def transport.streamable_http_server.tower.prim.char_at (value : Str) (index : Std.Usize) :
    Result (Char × Std.Usize) :=
  if !ExtModel.isCharBoundary value.val index.val then fail panic
  else
    match value.val.drop index.val with
    | [] => fail panic
    | rest =>
      match ExtModel.utf8FirstChar? rest with
      | some (c, n) => ok (c, ExtModel.usize n)
      | none => fail undef

/-- [rmcp::transport::streamable_http_server::tower::prim::slices] (patch 23, hunk S1: a new
function, not an upstream expression: the slices of the byte ranges of `split_unquoted`).
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 200:4-205:5

**Model:** the slices `value[start..end]` of the ranges, in order, through the `Range` index model
(`fail panic` for a range that is not a pair of char boundaries in order, as Rust's indexing),
collected into a `Vec` (`ExtModel.collectVec` with the 16-byte `&str`). Exact. -/
def transport.streamable_http_server.tower.prim.slices (value : Str)
    (ranges : Slice (Std.Usize × Std.Usize)) : Result (alloc.vec.Vec Str) := do
  let parts ← ranges.val.mapM (fun r =>
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
      { start := r.1, «end» := r.2 } value)
  ExtModel.collectVec 16 parts

/-- [rmcp::transport::streamable_http_server::tower::prim::accept_count] (patch 23, hunk S2: a new
function, not an upstream expression: the number of `Accept` values that `get_all(ACCEPT).iter()`,
the start of the original iterator chain of `accepted_media_types`, yields).
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 207:4-209:5

**Model:** the number of values of the name `accept` (`ExtModel.acceptValues`;
`headers.get_all(ACCEPT).iter().count()`: `GetAll::iter`, `http-1.6.0/src/header/map.rs`, yields
the name's values in order). The count is at most the number of pairs, below `Usize.max` for any
map that exists. Exact. -/
def transport.streamable_http_server.tower.prim.accept_count
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) : Result Std.Usize :=
  ok (ExtModel.usize (ExtModel.acceptValues headers).length)

/-- [rmcp::transport::streamable_http_server::tower::prim::accept_value] (patch 23, hunk S2: a new
function, not an upstream expression: the `Accept` value with an index, read with `nth`, and the
original `to_str().ok()`).
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 211:4-217:5

**Model:** the text of the `index`-th value of the name `accept` if every byte passes
`is_valid_ascii` (visible ASCII, space or tab; `ExtModel.headerValueText?`), `None` if there
is no such value or one of its bytes does not
(`get_all(ACCEPT).iter().nth(index).and_then(|value| value.to_str().ok())`). Exact. -/
def transport.streamable_http_server.tower.prim.accept_value
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (index : Std.Usize) :
    Result (Option Str) :=
  match (ExtModel.acceptValues headers)[index.val]? with
  | some v => ok (ExtModel.headerValueText? v)
  | none => ok none

/-- [rmcp::transport::streamable_http_server::tower::prim::essence_slices] (patch 23, hunk S2: a new
function, not an upstream expression: the slices of the accepted essences; that its `expect` never
fails there is the S2 argument of the patch header).
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 219:4-230:5

**Model:** for each triple `(value_index, start, end)`, in order, the slice `start..end` (the
`Range` index model) of the text of the `value_index`-th `Accept` value (the `accept_value`
model; `fail panic` if it is `None`, the `expect`), collected into a `Vec`
(`ExtModel.collectVec` with the 16-byte `&str`). Exact. -/
def transport.streamable_http_server.tower.prim.essence_slices
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (essences : Slice (Std.Usize × Std.Usize × Std.Usize)) : Result (alloc.vec.Vec Str) := do
  let parts ← essences.val.mapM (fun (e : Std.Usize × Std.Usize × Std.Usize) => do
    let v ← transport.streamable_http_server.tower.prim.accept_value headers e.1
    match v with
    | some text =>
      core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
        { start := e.2.1, «end» := e.2.2 } text
    | none => fail panic)
  ExtModel.collectVec 16 parts

/-- [rmcp::transport::streamable_http_server::tower::prim::trim_start] (patch 23, hunk S2: a new
function, not an upstream expression: upstream calls `trim` only, and S2 locates the start of the
trimmed essence of a media type with the leading trim).
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 236:4-238:5

**Model:** the bytes without their leading UTF-8-encoded `White_Space` chars
(`ExtModel.dropEncodedPrefixes` with `ExtModel.whitespaceUtf8`; `s.trim_start()`,
`core/src/str/mod.rs` lines 2245–2247, `trim_start_matches(char::is_whitespace)`). Defined on
every `Str`; it equals the char-level trim on valid UTF-8, as `transport.auth.prim.trim`. -/
def transport.streamable_http_server.tower.prim.trim_start (value : Str) : Result Str :=
  ok (Slice.from (ExtModel.dropEncodedPrefixes ExtModel.whitespaceUtf8 value.val.length value.val)
    (ExtModel.length_dropEncodedPrefixes_le_max _ value))

/-- [rmcp::transport::streamable_http_server::tower::prim::trim] (patch 23, hunks S2, A2, O1, O2:
the original `trim()` of the `Accept`, `Host` and `Origin` helpers).
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 232:4-234:5

**Model:** the bytes without leading and trailing `White_Space` chars
(`ExtModel.trimWhitespace`), the model of `transport.auth.prim.trim` (patch 06). Defined on
every `Str`; it equals the char-level trim on valid UTF-8. -/
def transport.streamable_http_server.tower.prim.trim (value : Str) : Result Str :=
  transport.auth.prim.trim value

/-- [rmcp::transport::streamable_http_server::tower::prim::split_once] (patch 23, hunks S2 and Q1:
the original `split_once('=')` and `split_once('.')`).
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 240:4-242:5

**Model:** `Some` of the bytes before and after the first occurrence of the UTF-8 encoding of
`delimiter` (`ExtModel.findBytes` with `ExtModel.utf8OfChar`), `None` if there is none
(`str::split_once` with a `char` pattern, `core/src/str/mod.rs` lines 2005–2009). Defined on
every `Str`; it equals the char-level split on valid UTF-8 (UTF-8 is prefix-free and an
encoding begins at a char boundary). Exact. -/
def transport.streamable_http_server.tower.prim.split_once (value : Str) (delimiter : Char) :
    Result (Option (Str × Str)) :=
  match ExtModel.findBytes (ExtModel.utf8OfChar delimiter) value.val with
  | none => ok none
  | some i =>
    ok (some (Slice.from (value.val.take i) (ExtModel.length_take_le_max value _),
      Slice.from (value.val.drop (i + (ExtModel.utf8OfChar delimiter).length))
        (ExtModel.length_drop_le_max value _)))

/-- [rmcp::transport::streamable_http_server::tower::prim::trim_matches] (patch 23, hunk A1: the
original `trim_matches('[')` and `trim_matches(']')` of `normalize_host`).
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 244:4-246:5

**Model:** the bytes without the leading and trailing repetitions of the UTF-8 encoding of
`character` (`ExtModel.trimEncoded`; `str::trim_matches` with a `char` pattern,
`core/src/str/mod.rs` lines 2397–2414). Defined on every `Str`; it equals the char-level trim on
valid UTF-8. Exact. -/
def transport.streamable_http_server.tower.prim.trim_matches (value : Str) (character : Char) :
    Result Str :=
  ok (Slice.from (ExtModel.trimEncoded [ExtModel.utf8OfChar character] value.val)
    (ExtModel.length_trimEncoded_le_max _ value))

/-- [rmcp::transport::streamable_http_server::tower::prim::strip_suffix] (patch 23, hunk O2: the
original `strip_suffix(":*")` of `parse_allowed_origin`).
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 248:4-250:5

**Model:** the model of `transport.auth.prim.strip_suffix` (patch 06): `Some` of all but the last
`suffix.len()` bytes if the bytes of `suffix` are a suffix of the bytes of `value`, otherwise
`None`. Defined on every `Str`. Exact. -/
def transport.streamable_http_server.tower.prim.strip_suffix (value : Str) (suffix : Str) :
    Result (Option Str) :=
  transport.auth.prim.strip_suffix value suffix

/-- [rmcp::transport::streamable_http_server::tower::prim::get_header] (patch 23, hunk V2: the
original `headers.get(HEADER_MCP_PROTOCOL_VERSION)` of TR14).
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 252:4-254:5

**Model:** `None` if the bytes of the name are not a header name (`ExtModel.headerNameOf?`: empty,
longer than 65 535 bytes, or a byte that is not a `tchar`), otherwise the value of the first pair
whose name is the lowercased name, `None` if there is none (`HeaderMap::get`,
`http-1.6.0/src/header/map.rs` lines 865–870, `self.get2(&key)`, and `get2`, lines 872–883: `match
key.find(self) { Some((_, found)) => Some(&self.entries[found].value), None => None }`, with the
`Sealed for &str` impl, lines 4136–4139: `HdrName::from_bytes(self.as_bytes(), |hdr|
map.find(&hdr)).unwrap_or(None)`; `parse_hdr`, `src/header/name.rs` lines 1073–1107, lowercases
through `HEADER_CHARS` and rejects the bytes it maps to `0`; `HeaderMap::find`, `map.rs` lines
1569–1597, returns the entry of the name, whose value is the name's first value in `get_all` order,
the first pair of the name in the model). Exact. -/
def transport.streamable_http_server.tower.prim.get_header
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (headerName : Str) :
    Result (Option http.header.value.HeaderValue) :=
  match ExtModel.headerNameOf? headerName.val with
  | none => ok none
  | some n => ok ((headers.entries.find? (fun e => decide (e.1.text.val = n))).map Prod.snd)

/-- [rmcp::transport::streamable_http_server::tower::prim::static_text_body] (patch 23, hunk V3: the
original `Full::new(Bytes::from("..")).boxed()` of TR14).
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 260:4-262:5

**Model:** `ok` of the opaque body `ExtModel.textBody` of the bytes of the text (human decision
TRD2 of 2026-12-08, as worded on 2026-12-09: HTTP response bodies are opaque values; no-content
rule at the constant).
`Bytes::from(&'static str)` (`bytes-1.12.2/src/bytes.rs` lines 946–950), `Full::new`
(`http-body-util-0.1.5/src/full.rs` lines 22–29) and `BodyExt::boxed` (`src/lib.rs` lines 86–91)
do not fail (memory convention: the `Box` allocation is not modelled). -/
noncomputable def transport.streamable_http_server.tower.prim.static_text_body (text : Str) :
    Result (http_body_util.combinators.box_body.BoxBody bytes.bytes.Bytes Never) :=
  ok (ExtModel.textBody text.val)

/-- [rmcp::transport::streamable_http_server::tower::prim::text_body] (patch 23, hunk V1: the
original `Full::new(Bytes::from(..)).boxed()` of TR14).
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 264:4-266:5

**Model:** `ok` of the opaque body `ExtModel.textBody` of the UTF-8 bytes of the text (human
decision TRD2; no-content rule at the constant). `Bytes::from(String)`
(`bytes-1.12.2/src/bytes.rs` lines 1043–1047), `Full::new` and `BodyExt::boxed` do not fail
(memory convention). -/
noncomputable def transport.streamable_http_server.tower.prim.text_body (text : String) :
    Result (http_body_util.combinators.box_body.BoxBody bytes.bytes.Bytes Never) :=
  ok (ExtModel.textBody (ExtModel.utf8 text))

/-- [rmcp::transport::streamable_http_server::tower::prim::unsupported_version_message] (patch 23,
hunk V1: the original `format!` of the body of the `400` response of TR14).
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 256:4-258:5

**Model:** `"Bad Request: Unsupported MCP-Protocol-Version: "` followed by the text of
`version_str` (`Display for str` writes the text unchanged with no width, `f.pad(self)`),
through `ExtModel.growString`; `fail undef` if the bytes are not UTF-8, which no Rust `&str` is.
Exact. -/
def transport.streamable_http_server.tower.prim.unsupported_version_message (version_str : Str) :
    Result String :=
  match ExtModel.strOfBytes? version_str.val with
  | some v => ExtModel.growString ("Bad Request: Unsupported MCP-Protocol-Version: " ++ v)
  | none => fail undef


/-! ## `ToolRouter` registration and visibility (TRR01–TRR17, translation patch 25)

The models of the ToolRouter cycle (human decisions TRRD1–TRRD4 of 2026-12-14, scope Medium):

* three instances of `Cow` (`Borrow::borrow`, `Ord::cmp`, `Hash::hash`), each the instance of the
  borrowed type applied to `&**self` (the `Deref` model), exact. `Borrow::borrow` carries this
  file's second linter exception (its Aeneas name repeats `Cow`'s namespace component `borrow`;
  human decision TRRD4). Since this cycle the `Cow` models `Deref::deref` and `PartialEq<Cow>::eq`
  take their type arguments in any universe (`Type _`; the instances that the translation of
  `ToolRouter<S>`, whose `S : Type _` is universe-polymorphic, passes them): a universe widening
  with no semantic change, the bodies are unchanged (approved with patch 25, human decision TRRD6);
* `slice::sort_by`: a stable sort by the comparator (TRRD4), exact for a comparator that is a total
  preorder, with the stated exception below;
* `HashMap::into_values` with `IntoValues::next`, `HashMap::remove`, `HashSet::new`,
  `HashSet::contains` and `HashSet::remove`, over the association-list models (hashing not
  modelled, as for `HashMap::get`; the order of the entries carries no meaning);
* the `prim` functions of patch 25: `notifier` and `notify` over the ghost counter
  `prim::Notifier` (TRRD3), `tool_attr` (the opaque projection `ExtModel.toolAttr` of the abstract
  `ToolRoute`, TRRD2), `visible_tools` and `extend_names` (the original expressions, exact up to
  the order of the `HashMap`/`HashSet` models).

Evidence: `formal/trusted/evidence/README.md`, "`ToolRouter` externals (translation patch 25,
targets TRR01–TRR17)"; the tests `trr_*` of `02-phase2-tests.patch`. -/

set_option linter.dupNamespace false in
/-- [alloc::borrow::{impl core::borrow::Borrow<B> for alloc::borrow::Cow<'a, B, Clause0_Owned>}::borrow]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 190:4-190:26
    Name pattern: [alloc::borrow::{core::borrow::Borrow<alloc::borrow::Cow<'a, @B, @Clause0_Owned>, @B>}::borrow]
    Visibility: public

**Model:** the `Deref` model of `Cow` (`alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref`): the Rust
body is `self` coerced to `&B` (lines 190–192), i.e. `&**self` through `Deref for Cow` (lines
344–356: `Borrowed(borrowed) => borrowed`, `Owned(ref owned) => owned.borrow()`). Exact. In the
translation it borrows a `Cow<'static, str>` key of the tool map or the disabled set as `str`, for
`contains_key`, `contains` and `remove` with a `&str` argument. -/
@[rust_fun "alloc::borrow::{core::borrow::Borrow<alloc::borrow::Cow<'a, @B, @Clause0_Owned>, @B>}::borrow"]
def alloc.borrow.Cow.Insts.CoreBorrowBorrow.borrow {B : Type _} {Clause0_Owned : Type _}
    (ToOwnedInst : alloc.borrow.ToOwned B Clause0_Owned)
    (self : alloc.borrow.Cow B Clause0_Owned) : Result B :=
  alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref ToOwnedInst self

/-- [alloc::borrow::{impl core::cmp::Ord for alloc::borrow::Cow<'_0, B, Clause1_Owned>}::cmp]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 380:4-380:43
    Name pattern: [alloc::borrow::{core::cmp::Ord<alloc::borrow::Cow<'0, @B, @Clause1_Owned>>}::cmp]
    Visibility: public

**Model:** `Ord::cmp(&**self, &**other)` (lines 375–383): both sides through the `Deref` model,
then the `Ord` instance of `B`; every failure propagates. Exact. In the translation `B = str`
(the comparator of `list_all`, `a.name.cmp(&b.name)`), whose `Ord` is the byte-lexicographic
order. -/
@[rust_fun "alloc::borrow::{core::cmp::Ord<alloc::borrow::Cow<'0, @B, @Clause1_Owned>>}::cmp"]
def alloc.borrow.Cow.Insts.CoreCmpOrd.cmp {B : Type _} {Clause1_Owned : Type _}
    (corecmpOrdInst : core.cmp.Ord B) (ToOwnedInst : alloc.borrow.ToOwned B Clause1_Owned)
    (self other : alloc.borrow.Cow B Clause1_Owned) : Result Ordering := do
  let a ← alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref ToOwnedInst self
  let b ← alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref ToOwnedInst other
  corecmpOrdInst.cmp a b

/-- [alloc::borrow::{impl core::hash::Hash for alloc::borrow::Cow<'_0, B, Clause1_Owned>}::hash]:
    Source: '/rustc/library/alloc/src/borrow.rs', lines 451:4-451:44
    Name pattern: [alloc::borrow::{core::hash::Hash<alloc::borrow::Cow<'0, @B, @Clause1_Owned>>}::hash]
    Visibility: public

**Model:** `Hash::hash(&**self, state)` (lines 446–454): the `Deref` model, then the `Hash`
instance of `B` on the hasher state; every failure propagates. Exact. The translation passes it as
the `Hash` instance of the keys of the tool map and the disabled set, which the `HashMap` and
`HashSet` models do not call (hashing is not modelled; `std.collections.hash.map.HashMap.get`). -/
@[rust_fun "alloc::borrow::{core::hash::Hash<alloc::borrow::Cow<'0, @B, @Clause1_Owned>>}::hash"]
def alloc.borrow.Cow.Insts.CoreHashHash.hash {B : Type _} {H : Type _} {Clause1_Owned : Type _}
    (corehashHashInst : core.hash.Hash B) (ToOwnedInst : alloc.borrow.ToOwned B Clause1_Owned)
    (corehashHasherInst : core.hash.Hasher H)
    (self : alloc.borrow.Cow B Clause1_Owned) (state : H) : Result H := do
  let b ← alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref ToOwnedInst self
  corehashHashInst.hash corehashHasherInst b state

namespace ExtModel

/-- Insert `x`, which precedes every element of the sorted list in the input, into it: `x` moves
past an element `y` exactly when `compare(y, x)` is `Less` (Rust's `is_less(y, x)`), so it stays
before every element that is not less than it (stability). The comparator closure is called
through its `FnMut` instance and its state is threaded; each failure propagates. -/
def sortByInsert {T F : Type} (inst : core.ops.function.FnMut F (T × T) Ordering) (f : F)
    (x : T) : List T → Result (List T × F)
  | [] => ok ([x], f)
  | y :: rest => do
    let (o, f1) ← inst.call_mut f (y, x)
    match o with
    | .lt => do
      let (r, f2) ← sortByInsert inst f1 x rest
      ok (y :: r, f2)
    | _ => ok (x :: y :: rest, f1)

/-- Stable insertion sort of `l` by the comparator closure: sort the tail, then insert the head
(`sortByInsert`). -/
def sortBy {T F : Type} (inst : core.ops.function.FnMut F (T × T) Ordering) (f : F) :
    List T → Result (List T × F)
  | [] => ok ([], f)
  | x :: rest => do
    let (s, f1) ← sortBy inst f rest
    sortByInsert inst f1 x s

/-- Remove the first entry of `entries` whose key `key` satisfies `k == key.borrow()` (as
`ExtModel.HashMap.find` compares); its value and the other entries in order. -/
def HashMap.removeFirst {K V Q : Type} (coreborrowBorrowInst : core.borrow.Borrow K Q)
    (corecmpEqInst : core.cmp.Eq Q) (k : Q) :
    List (K × V) → Result (Option V × List (K × V))
  | [] => ok (none, [])
  | (key, v) :: rest => do
    let kb ← coreborrowBorrowInst.borrow key
    let b ← corecmpEqInst.partialEqInst.eq k kb
    if b then ok (some v, rest)
    else do
      let (o, rest') ← HashMap.removeFirst coreborrowBorrowInst corecmpEqInst k rest
      ok (o, (key, v) :: rest')

/-- The bytes of a `Cow<'_, str>`: of the slice for `Borrowed`, of the string for `Owned` (what
`Deref` yields; `str` equality is byte equality, `core/src/str/traits.rs` lines 28–33). -/
def cowStrUtf8 : alloc.borrow.Cow Str String → List Std.U8
  | .Borrowed s => s.val
  | .Owned o => utf8 o

end ExtModel

/-- [alloc::slice::{[T]}::sort_by]:
    Source: '/rustc/library/alloc/src/slice.rs', lines 192:4-194:37
    Name pattern: [alloc::slice::{[@T]}::sort_by]
    Visibility: public

**Model: a stable sort by the comparator** (human decision TRRD4), the insertion sort
`ExtModel.sortBy`. The Rust function is `stable_sort(self, |a, b| compare(a, b) == Less)` (lines
192–197; `stable_sort`, lines 871–876, is the driftsort of `core::slice::sort::stable`): a stable
sort, which keeps two elements in input order unless the later one is less than the earlier one.
For a comparator that is a total preorder and does not fail, the stably sorted order is unique, so
the model's result is Rust's. Stated exceptions: (1) for a comparator that is not a total
preorder, Rust's order is unspecified and Rust may panic ("user-provided comparison function does
not correctly implement a total order"), while the model returns its insertion order; (2) the
model calls the comparator in its own order and number of times (the closure state it threads is
dropped, as Rust drops `compare`), so the effects of a stateful comparator are not Rust's; (3) the
scratch buffer that Rust may allocate is not modelled (memory convention). The translation has
two calls, both with a stateless comparator that does not fail and is a total order, so none of
the exceptions applies: `ToolRouter`'s `list_all`, `tools.sort_by(|a, b| a.name.cmp(&b.name))`
over `Cow<str>` names (`alloc.borrow.Cow.Insts.CoreCmpOrd.cmp`, byte order), where tools with
equal names (possible only with keys other than the names, `ToolRouter` observation O1, bug H87)
keep the order of `visible_tools`, which carries no meaning; and `PromptRouter`'s `list_all`
(patch 26), `prompts.sort_by(|a, b| a.name.cmp(&b.name))` over `String` names
(`alloc.string.String.Insts.CoreCmpOrd.cmp`, `String`'s `Ord`, byte order), where prompts with
equal names (possible only with keys other than the names, `PromptRouter` observation O3) keep
the order of `prim::all_prompts`, which carries no meaning (stability tested by
`prr_list_all_is_stable_for_equal_names`). -/
@[rust_fun "alloc::slice::{[@T]}::sort_by"]
def alloc.slice.Slice.sort_by {T : Type} {F : Type}
    (inst : core.ops.function.FnMut F (T × T) Ordering) (s : Slice T) (compare : F) :
    Result (Slice T) := do
  let (l, _) ← ExtModel.sortBy inst compare s.val
  if h : l.length ≤ Usize.max then ok (Std.Slice.from l h) else fail .panic

/-- [rmcp::handler::server::router::tool::prim::notifier]:
    Source: 'crates/rmcp/src/handler/server/router/tool.rs', lines 170:4-172:5
    (the module `prim` added by patch 25, hunk N1; lines of the patched copy)

**Model: a notifier with no call yet** (the ghost counter `calls := 0`; human decision TRRD3).
The Rust body is `Notifier(std::sync::Arc::new(f))`, the original `Arc::new(f)` of `set_notifier`
(upstream line 510); it does not call `f`. The callback is not kept (`prim::Notifier`). Exact for
the counter: building the notifier calls nothing. -/
def handler.server.router.tool.prim.notifier {T0 : Type}
    (_inst : core.ops.function.Fn T0 Unit Unit) (_f : T0) :
    Result handler.server.router.tool.prim.Notifier :=
  ok { calls := 0 }

/-- [rmcp::handler::server::router::tool::prim::notify]:
    Source: 'crates/rmcp/src/handler/server/router/tool.rs', lines 176:4-178:5
    (the module `prim` added by patch 25, hunk N2; lines of the patched copy)

**Model: one call** (the ghost counter plus one; human decision TRRD3). The Rust body is
`(notifier.0)()`, the original call `notifier()` of `notify_if_visible` (upstream line 556): it
calls the installed callback once. What the callback does is not modelled (the callbacks of
`bind_peer_notifier` and `deferred_peer_notifier`, upstream lines 519–529 and 532–550, spawn a task
that sends `notifications/tools/list_changed`, or do nothing while no peer is bound). Stated
exception: the model's `notify` is always `ok`; a callback that panics is not modelled, nor a
callback that does not return (TRRD14). The SDK's own callbacks can panic: both call `tokio::spawn`
(upstream lines 523 and 542, the second once the peer slot is filled), which panics when called
outside a Tokio runtime (tokio 1.54.2, as resolved on 2026-12-14 (not pinned; cited only for a
stated exception, no model relies on it), `src/task/spawn.rs` lines 101–103 and 211–214). In
`disable_route` the call precedes `self.disabled.insert(name)` (upstream lines 476–478), so such a
panic leaves the name not disabled (observation O5, bug H88); in `enable_route` it follows the
removal (lines 484–486). -/
def handler.server.router.tool.prim.notify (n : handler.server.router.tool.prim.Notifier) :
    Result handler.server.router.tool.prim.Notifier :=
  ok { calls := n.calls + 1 }

namespace ExtModel

/-- **The `attr` of a route** (opaque; human decision TRRD2): the field `attr` of the abstract
`handler.server.router.tool.ToolRoute`. An `opaque` constant (adds no axiom); its default value
only witnesses that the type is inhabited and cannot be unfolded. -/
opaque toolAttr {S : Type} : handler.server.router.tool.ToolRoute S → model.tool.Tool :=
  fun _ => ⟨.Owned "", none, none, ⟨⟨[]⟩⟩, none, none, none, none⟩

end ExtModel

/-- [rmcp::handler::server::router::tool::prim::tool_attr]:
    Source: 'crates/rmcp/src/handler/server/router/tool.rs', lines 182:4-184:5
    (the module `prim` added by patch 25, hunk A; lines of the patched copy)

**Model:** `ok (ExtModel.toolAttr route)`. The Rust body is the field read `&route.attr` (upstream
`&self.attr.name` of `ToolRoute::name`, line 212, `&item.attr.name` of `add_route`, line 437, and
`|r| &r.attr` of `get`, line 600); it does not fail. Exact for the abstract `ToolRoute`. -/
noncomputable def handler.server.router.tool.prim.tool_attr {S : Type}
    (route : handler.server.router.tool.ToolRoute S) : Result model.tool.Tool :=
  ok (ExtModel.toolAttr route)

/-- [rmcp::handler::server::router::tool::prim::visible_tools]:
    Source: 'crates/rmcp/src/handler/server/router/tool.rs', lines 188:4-196:5
    (the module `prim` added by patch 25, hunk L; lines of the patched copy)

**Model:** the `attr` (`ExtModel.toolAttr`) of every entry of `map` whose `attr.name` is equal to
no element of `disabled`, in the order of the entries. The Rust body is the original chain of
`list_all` (upstream lines 582–587): `map.values().filter(|item|
!disabled.contains(&item.attr.name)).map(|item| item.attr.clone()).collect()`. `contains` with a
`&Cow<str>` compares `Cow<str>` values, whose equality is the equality of the `str` they deref to
(`PartialEq for Cow`, `alloc/src/borrow.rs` lines 386–395, and `str`'s byte equality), so the model
compares the bytes (`ExtModel.cowStrUtf8`); hashing is not modelled, for the reason given at
`std.collections.hash.map.HashMap.get`. `Tool::clone` is derived, so the clone is equal to the
`attr`; it is recursive through the `serde_json` values of `_meta`, and a stack overflow on a deeply
nested `_meta` is not modelled (`TRUSTED_BASE.md`, bullet "`ToolRouter` registration and
visibility", item (6)). Exact up to the order and that clone: Rust's order is the table order of
`values()` (unspecified), the model's that of `entries`; `list_all` sorts the vector afterwards.
The length of the result is at
most that of `entries`; the `fail .panic` branch for more than `Usize.max` elements is the size
convention (no Rust vector is that long). -/
noncomputable def handler.server.router.tool.prim.visible_tools {S : Type}
    (map : std.collections.hash.map.HashMap (alloc.borrow.Cow Str String)
      (handler.server.router.tool.ToolRoute S) std.hash.random.RandomState alloc.alloc.Global)
    (disabled : std.collections.hash.set.HashSet (alloc.borrow.Cow Str String)
      std.hash.random.RandomState alloc.alloc.Global) :
    Result (alloc.vec.Vec model.tool.Tool) :=
  let l := (map.entries.map (fun e => ExtModel.toolAttr e.2)).filter
    (fun t => !(disabled.elements.any
      (fun d => decide (ExtModel.cowStrUtf8 d = ExtModel.cowStrUtf8 t.name))))
  if h : l.length ≤ Usize.max then ok (alloc.vec.Vec.from l h) else fail .panic

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::into_values]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 642:4-642:51
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::into_values]
    Visibility: public

**Model:** the values of the entries, in the order of `entries`, and the allocator. The Rust
function is `IntoValues { inner: self.into_iter() }` (lines 642–644), which yields every value once
and drops the keys. Exact up to the order: Rust's order is the table order (unspecified); no
statement may depend on it (the review rule of `std.collections.hash.map.HashMap`). In the
translation two `merge`s add the other router's routes in this order: `ToolRouter`'s, whose result
depends on the order only when two routes of the other router carry equal `attr` names (possible
only through the public `map` with keys other than the names, `ToolRouter` observation O1, bug
H87), and `PromptRouter`'s (PRR04, and through it `Add` PRR08 and `AddAssign` PRR09; patch 26),
likewise only when two routes of the other router carry equal `attr.name`s under different keys of
its public `map` (`PromptRouter` observation O3: the one yielded last wins). A statement about
either `merge` excludes that case or speaks only of what does not depend on the order. -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::into_values"]
def std.collections.hash.map.HashMap.into_values {K : Type} {V : Type} {S : Type} {A : Type}
    (self : std.collections.hash.map.HashMap K V S A) :
    Result (std.collections.hash.map.IntoValues K V A) :=
  ok { alloc := self.alloc, values := self.entries.map Prod.snd }

/-- [std::collections::hash::map::{impl core::iter::traits::iterator::Iterator<V> for std::collections::hash::map::IntoValues<K, V, A>}::next]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 2383:4-2383:35
    Name pattern: [std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::IntoValues<@K, @V, @A>, @V>}::next]
    Visibility: public

**Model:** the first remaining value and the iterator without it; `None` and the iterator
unchanged when no value remains. The Rust body is `self.inner.next().map(|(_, v)| v)` (lines
2383–2385); a finished `IntoIter` keeps returning `None` (hashbrown's `RawIntoIter`). Exact for the
order of the model. -/
@[rust_fun
  "std::collections::hash::map::{core::iter::traits::iterator::Iterator<std::collections::hash::map::IntoValues<@K, @V, @A>, @V>}::next"]
def std.collections.hash.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next {K : Type}
    {V : Type} {A : Type} (self : std.collections.hash.map.IntoValues K V A) :
    Result ((Option V) × (std.collections.hash.map.IntoValues K V A)) :=
  match self.values with
  | [] => ok (none, self)
  | v :: rest => ok (some v, { self with values := rest })

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::remove]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1390:4-1393:21
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::remove]
    Visibility: public

**Model:** the first entry whose key `key` satisfies `k == key.borrow()` is removed and its value
returned (`ExtModel.HashMap.removeFirst`); `None` and the map unchanged when there is none. The
Rust function is `self.base.remove(k)` (lines 1390–1396), i.e. hashbrown 0.17.1 `HashMap::remove`
(`src/map.rs` lines 1956–1965, through `remove_entry`), which removes the entry with an equivalent
key. Hashing is not modelled, for the reason given at `std.collections.hash.map.HashMap.get`
(faithful for `Hash`/`Eq` instances that agree and do not fail; here `K = Cow<'static, str>` with
`Q = str`, through `alloc.borrow.Cow.Insts.CoreBorrowBorrow.borrow`, byte equality). Exact when the
keys are pairwise distinct (the invariant of `std.collections.hash.map.HashMap`; with duplicates
Rust's map cannot exist and the model removes only the first). -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::remove"]
def std.collections.hash.map.HashMap.remove
    {K : Type} {V : Type} {S : Type} {A : Type} {Q : Type} {Clause2_Hasher : Type}
    (_corecmpEqInst : core.cmp.Eq K) (_corehashHashInst : core.hash.Hash K)
    (_corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher)
    (coreborrowBorrowInst : core.borrow.Borrow K Q) (_corehashHashInst1 : core.hash.Hash Q)
    (corecmpEqInst1 : core.cmp.Eq Q)
    (self : std.collections.hash.map.HashMap K V S A) (k : Q) :
    Result ((Option V) × (std.collections.hash.map.HashMap K V S A)) := do
  let (o, entries) ← ExtModel.HashMap.removeFirst coreborrowBorrowInst corecmpEqInst1 k
    self.entries
  ok (o, { self with entries })

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, std::hash::random::RandomState, alloc::alloc::Global>}::new]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 149:4-149:43
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, std::hash::random::RandomState, alloc::alloc::Global>}::new]
    Visibility: public

**Model:** the empty set with hash builder `ExtModel.randomState` and the `Global` allocator, as
`HashSet::with_capacity`. The Rust function is `Default::default()` (lines 149–151), i.e.
`HashSet::with_hasher(RandomState::new())`. Stated exceptions, as for `HashMap::new`: the
`RandomState` keys are random in Rust and an unknown constant here (`ExtModel.randomState`, whose
review rule applies), and the panic of the operating system's random source is not modelled. -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, std::hash::random::RandomState, alloc::alloc::Global>}::new"]
def std.collections.hash.set.HashSetTRandomStateGlobal.new (T : Type) :
    Result (std.collections.hash.set.HashSet T std.hash.random.RandomState alloc.alloc.Global) :=
  ok { hash_builder := ExtModel.randomState, alloc := alloc.alloc.Global.mk, elements := [] }

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::contains]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 806:4-809:21
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::contains]
    Visibility: public

**Model:** whether some element `x` satisfies `value == x.borrow()` (`ExtModel.HashMap.find` on the
elements paired with `()`). The Rust function is `self.base.contains(value)` (lines 806–812), i.e.
hashbrown 0.17.1 `HashSet::contains` (`src/set.rs` lines 850–855: `self.map.contains_key(value)`).
Hashing is not modelled, for the reason given at `std.collections.hash.map.HashMap.get`; here
`T = Cow<'static, str>` with `Q = str` (through the `Borrow` model of `Cow`) or
`Q = Cow<'static, str>` (the reflexive `Borrow`), both byte equality. Exact (with or without
duplicate elements). -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::contains"]
def std.collections.hash.set.HashSet.contains
    {T : Type} {S : Type} {A : Type} {Q : Type} {Clause2_Hasher : Type}
    (_corecmpEqInst : core.cmp.Eq T) (_corehashHashInst : core.hash.Hash T)
    (_corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher)
    (coreborrowBorrowInst : core.borrow.Borrow T Q) (_corehashHashInst1 : core.hash.Hash Q)
    (corecmpEqInst1 : core.cmp.Eq Q)
    (self : std.collections.hash.set.HashSet T S A) (value : Q) : Result Bool := do
  let r ← ExtModel.HashMap.find coreborrowBorrowInst corecmpEqInst1 value
    (self.elements.map (fun x => (x, ())))
  ok r.isSome

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::remove]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 1081:4-1084:21
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::remove]
    Visibility: public

**Model:** the first element `x` with `value == x.borrow()` is removed and `true` returned; `false`
and the set unchanged when there is none (`ExtModel.HashMap.removeFirst`). The Rust function is
`self.base.remove(value)` (lines 1081–1087), i.e. hashbrown 0.17.1 `HashSet::remove` (`src/set.rs`
lines 1161–1166: `self.map.remove(value).is_some()`). Hashing is not modelled, as for `contains`.
Exact when the elements are pairwise distinct (the invariant of
`std.collections.hash.set.HashSet`). -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::remove"]
def std.collections.hash.set.HashSet.remove
    {T : Type} {S : Type} {A : Type} {Q : Type} {Clause2_Hasher : Type}
    (_corecmpEqInst : core.cmp.Eq T) (_corehashHashInst : core.hash.Hash T)
    (_corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher)
    (coreborrowBorrowInst : core.borrow.Borrow T Q) (_corehashHashInst1 : core.hash.Hash Q)
    (corecmpEqInst1 : core.cmp.Eq Q)
    (self : std.collections.hash.set.HashSet T S A) (value : Q) :
    Result (Bool × (std.collections.hash.set.HashSet T S A)) := do
  let (o, entries) ← ExtModel.HashMap.removeFirst coreborrowBorrowInst corecmpEqInst1 value
    (self.elements.map (fun x => (x, ())))
  ok (o.isSome, { self with elements := entries.map Prod.fst })

/-- [rmcp::handler::server::router::tool::prim::extend_names]:
    Source: 'crates/rmcp/src/handler/server/router/tool.rs', lines 200:4-205:5
    (the module `prim` added by patch 25, hunk M; lines of the patched copy)

**Model:** each element of `other`, in the order of `other.elements`, is appended to `disabled`
unless an element with the same bytes is already there (the `HashSet::insert` model with the
equality of `Cow<str>`, byte equality). The Rust body is the original `disabled.extend(other)` of
`merge` (upstream line 443): `HashSet::extend` (`std/src/collections/hash/set.rs` lines
1232–1241) is hashbrown 0.17.1's `self.map.extend(iter.into_iter().map(|k| (k, ())))`
(`src/set.rs` lines 1291–1293), and `HashMap::extend` (`src/map.rs` lines 4867–4882) reserves room
and then calls `insert` on each pair, which keeps the stored key of an equal one. Exact up to the
order of the elements; the reservation is not modelled (memory convention). -/
def handler.server.router.tool.prim.extend_names
    (disabled other : std.collections.hash.set.HashSet (alloc.borrow.Cow Str String)
      std.hash.random.RandomState alloc.alloc.Global) :
    Result (std.collections.hash.set.HashSet (alloc.borrow.Cow Str String)
      std.hash.random.RandomState alloc.alloc.Global) :=
  let add := fun (l : List (alloc.borrow.Cow Str String)) (x : alloc.borrow.Cow Str String) =>
    if l.any (fun d => decide (ExtModel.cowStrUtf8 d = ExtModel.cowStrUtf8 x)) then l
    else l ++ [x]
  ok { disabled with elements := other.elements.foldl add disabled.elements }

/-! ## `PromptRouter` registration API (PRR01–PRR12, translation patch 26)

The models of the PromptRouter cycle (human decisions PRRD1–PRRD3 of 2026-12-15; accepted
finally on 2026-12-16, PRRD5):

* `From<String> for Cow<str>` (`Cow::Owned`), exact;
* the `prim` functions of patch 26: `prompt_attr` (the opaque projection `ExtModel.promptAttr` of
  the abstract `PromptRoute`, PRRD2), exact for the abstract type, and `all_prompts` (the original
  iterator chain of `list_all`), exact up to the order of the `HashMap` model and the clone of each
  `Prompt`.

The other externals the targets reach (the callees of the PRR blocks of `Funs.lean`:
`HashMap::new`, `insert`, `remove`, `contains_key`, `into_values`, `IntoValues::next`,
`slice::sort_by`, the `Cow` instances `Borrow`, `Hash` and `Eq`, the `Clone`, `Deref` and `Ord`
(`cmp`) of `String`, the `Eq`, `Hash` and `ToOwned` of `str`, the `BuildHasher` of `RandomState`)
are the models of earlier cycles (sections "`ToolRouter` registration and visibility" and before),
unchanged; `Vec::deref_mut` and `Into` through `From` (`core.convert.IntoFrom`) come from the
Aeneas library. `HashMap::get` is reached only by the async `get_prompt`, which is not covered.

Evidence: `formal/trusted/evidence/README.md`, "`PromptRouter` externals (translation patch 26,
targets PRR01–PRR12)"; the tests `prr_*` of `02-phase2-tests.patch`. -/

/-- [alloc::string::{impl core::convert::From<alloc::string::String> for alloc::borrow::Cow<'a, str, alloc::string::String>}::from]:
    Source: '/rustc/library/alloc/src/string.rs', lines 3486:4-3486:38
    Name pattern: [alloc::string::{core::convert::From<alloc::borrow::Cow<'a, str, alloc::string::String>, alloc::string::String>}::from]
    Visibility: public

**Model:** `Cow::Owned(s)`, the Rust body (`alloc/src/string.rs` lines 3486–3488 of `rust-src` of
`nightly-2026-11-25`: `fn from(s: String) -> Cow<'a, str> { Cow::Owned(s) }`; no allocation, no
copy). Exact; never fails. In the translation it turns the cloned `attr.name` of a route into the
map key of `PromptRouter::add_route` (upstream `prompt.rs` line 159, `.clone().into()`). Backed by
`prr_long_names_and_owned_keys` (the key is `Cow::Owned`) and
`prr_add_route_keys_by_name_and_replaces` (the key equals the name, byte for byte, also for `""`,
`" x "` and a non-ASCII name). -/
@[rust_fun
  "alloc::string::{core::convert::From<alloc::borrow::Cow<'a, str, alloc::string::String>, alloc::string::String>}::from"]
def alloc.borrow.CowAStrString.Insts.CoreConvertFromString.from (s : String) :
    Result (alloc.borrow.Cow Str String) :=
  ok (alloc.borrow.Cow.Owned s)

namespace ExtModel

/-- **The `attr` of a prompt route** (opaque; human decision PRRD2, as `ExtModel.toolAttr`,
TRRD2): the field `attr` of the abstract `handler.server.router.prompt.PromptRoute`. An `opaque`
constant (adds no axiom); its default value only witnesses that the type is inhabited and cannot be
unfolded. No statement may assume anything of it beyond what a route was built with; no target
builds a route (`PromptRoute::new`, `new_dyn` are not covered, PRRD1). -/
opaque promptAttr {S : Type} : handler.server.router.prompt.PromptRoute S → model.prompt.Prompt :=
  fun _ => ⟨"", none, none, none, none, none⟩

end ExtModel

/-- [rmcp::handler::server::router::prompt::prim::prompt_attr]:
    Source: 'crates/rmcp/src/handler/server/router/prompt.rs', lines 14:4-16:5
    (the module `prim` added by patch 26, hunk A; lines of the patched copy)

**Model:** `ok (ExtModel.promptAttr route)`. The Rust body is the field read `&route.attr`
(upstream `&self.attr.name` of `PromptRoute::name`, line 65, and `item.attr.name` of `add_route`,
line 159, at `7caec76`); it does not fail, allocate or copy. Exact for the abstract `PromptRoute`:
the result is the route's `attr`, which `ExtModel.promptAttr` denotes. Backed by
`prr_prompt_route_name` (`name` follows a written `attr.name`, also `""` and `" a b "`) and
`prr_add_route_keys_by_name_and_replaces`. -/
noncomputable def handler.server.router.prompt.prim.prompt_attr {S : Type}
    (route : handler.server.router.prompt.PromptRoute S) : Result model.prompt.Prompt :=
  ok (ExtModel.promptAttr route)

/-- [rmcp::handler::server::router::prompt::prim::all_prompts]:
    Source: 'crates/rmcp/src/handler/server/router/prompt.rs', lines 20:4-24:5
    (the module `prim` added by patch 26, hunk L; lines of the patched copy)

**Model:** the `attr` (`ExtModel.promptAttr`) of every entry of `map`, in the order of the
entries. The Rust body is the original chain of `list_all` (upstream line 192 at `7caec76`):
`map.values().map(|item| item.attr.clone()).collect()`; `HashMap::values` yields each value once
(`std/src/collections/hash/map.rs` lines 576–578 of `rust-src` of `nightly-2026-11-25`), `map`
applies the closure to each and `collect` gathers them in that order. `Prompt::clone` is derived
(`model/prompt.rs` line 10), so the clone is equal to the `attr`, field by field; it is recursive
through the `serde_json` values of `_meta`, and a stack overflow on a deeply nested `_meta` is not
modelled (as for `prim::visible_tools` of patch 25; `TRUSTED_BASE.md`, bullet "`PromptRouter`
registration"). Exact up to the order and that clone: Rust's order is the table order of
`values()` (unspecified), the model's that of `entries`; `list_all` sorts the vector by name
afterwards, so only the relative order of entries with equal names is left unspecified. The length
of the result is that of `entries`; the `fail .panic` branch for more than `Usize.max` elements is
the size convention (no Rust vector is that long). Backed by `prr_list_all_sorted_by_name_bytes`,
`prr_list_all_returns_the_whole_prompt` (every field, a nested `_meta`),
`prr_list_all_keeps_empty_values_and_element_order`, `prr_list_all_byte_order_and_many_routes`
(100 routes, all listed),
`prr_list_all_lists_routes_of_equal_names` and `prr_key_and_attr_name_differ` (the listed name is
the attr's, not the key). -/
noncomputable def handler.server.router.prompt.prim.all_prompts {S : Type}
    (map : std.collections.hash.map.HashMap (alloc.borrow.Cow Str String)
      (handler.server.router.prompt.PromptRoute S) std.hash.random.RandomState
      alloc.alloc.Global) :
    Result (alloc.vec.Vec model.prompt.Prompt) :=
  let l := map.entries.map (fun e => ExtModel.promptAttr e.2)
  if h : l.length ≤ Usize.max then ok (alloc.vec.Vec.from l h) else fail .panic

/-! ## HTTP `Host` and `Origin` checks (HV01–HV11, translation patch 27)

The models of the HTTP checks cycle (targets HV01–HV11 of
`crates/rmcp/src/transport/streamable_http_server/tower.rs`; human decisions HVD1–HVD3 of
2026-12-17, signed off by HVD6):

* exact: `Result::inspect_err`, `Vec::clear`, `From<InvalidHeaderValue> for http::Error`, the
  constants `CONTENT_TYPE` and `StatusCode::FORBIDDEN`, and `TryFrom<&str> for HeaderValue`;
* exact up to a stated exception: `http::response::Builder::header` (the error `MaxSizeReached`),
  and the seven `prim::warn_*` functions of patch 27 (`ok ()`: the `tracing` event is not
  modelled, as for the other moved events);
* `ok` of an opaque constant: `CancellationToken::new` (`ExtModel.newCancellationToken`).

The other externals the targets reach (the callees of the HV blocks of `Funs.lean`) are the models
of earlier cycles, unchanged: `HeaderValue::to_str`, `Response::builder`, `Builder::status`,
`Builder::body`, `prim::text_body`, `prim::get_header` (which HV03 and HV04 call with the names
`host` and `origin`: patch 27, hunks H1 and V2), the `http` URI functions, `Vec` and `Option`
functions. The types `CancellationToken` and `prim::SharedSessionStore` are abstract
(`Rmcp.TypesExternal`). One `opaque` constant is added here; no axiom.

Evidence: `formal/trusted/evidence/README.md`, "HTTP `Host` and `Origin` check externals
(translation patch 27, targets HV01–HV11)"; the tests `hv_*` of `02-phase2-tests.patch`. -/

/-- [core::result::{core::result::Result<T, E>}::inspect_err]:
    Source: '/rustc/library/core/src/result.rs', lines 1015:4-1017:49
    Name pattern: [core::result::{core::result::Result<@T, @E>}::inspect_err]
    Visibility: public

**Model:** on `Err e` calls the closure on `e`, whose failure propagates, and returns the result
unchanged; on `Ok` only returns it (the Rust body, lines 1015–1024: `if let Err(ref e) = self {
f(e); } self`). Exact. Backed by `hv_parse_host_header_cases` and
`hv_origin_absent_null_and_not_text` (the error is kept) and `hv_tracing_events` (the closure runs
once on an error and not otherwise). -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::inspect_err"]
def core.result.Result.inspect_err {T : Type _} {E : Type _} {F : Type _}
    (opsfunctionFnOnceFTupleSharedETupleInst : core.ops.function.FnOnce F E Unit)
    (self : core.result.Result T E) (f : F) : Result (core.result.Result T E) :=
  match self with
  | core.result.Result.Ok _ => Aeneas.Std.Result.ok self
  | core.result.Result.Err e => do
    opsfunctionFnOnceFTupleSharedETupleInst.call_once f e
    Aeneas.Std.Result.ok self

/-- [alloc::vec::{alloc::vec::Vec<T>}::clear]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3133:4-3133:27
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::clear]
    Visibility: public

**Model:** the empty vector. The Rust body (lines 3133–3150) sets the length to 0 and drops the
elements in place; the capacity is kept and is not observable in the model, and dropping the
`String`s of the targets has no effect. Exact for the content. Backed by
`hv_setters_change_their_own_fields`. -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::clear"]
def alloc.vec.Vec.clear {T : Type _} (_A : Type _) (_self : alloc.vec.Vec T) :
    Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)

/-- [http::error::{impl core::convert::From<http::header::value::InvalidHeaderValue> for http::error::Error}::from]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/error.rs', lines 135:4-135:53
    Name pattern: [http::error::{core::convert::From<http::error::Error, http::header::value::InvalidHeaderValue>}::from]
    Visibility: public

**Model:** the error of kind `HeaderValue`, the Rust body (lines 134–140: `Error { inner:
ErrorKind::HeaderValue(err) }`; `InvalidHeaderValue` has no content). Exact. The targets reach it
only through `Builder::header` with the value `text/plain; charset=utf-8`, which converts without
error, so this branch is not taken. -/
@[rust_fun
  "http::error::{core::convert::From<http::error::Error, http::header::value::InvalidHeaderValue>}::from"]
def http.error.Error.Insts.CoreConvertFromInvalidHeaderValue.from
    (_err : http.header.value.InvalidHeaderValue) : Result http.error.Error :=
  ok http.error.Error.HeaderValue

/-- [http::header::name::CONTENT_TYPE]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/name.rs', lines
    81:12-81:41 (expanded at lines 156:0-990:1)
    Name pattern: [http::header::name::CONTENT_TYPE]
    Visibility: public

**Model:** the name `content-type` (line 470 of the macro's table; the constant is
`Repr::Standard(StandardHeader::ContentType)`, lines 81–83, whose `as_str` is that text). Exact.
Backed by `hv_response_builders`. -/
@[rust_const "http::header::name::CONTENT_TYPE"]
def http.header.name.CONTENT_TYPE : Result http.header.name.HeaderName :=
  ok { text := toStr "content-type" }

/-- [http::header::value::{impl core::convert::TryFrom<&'_0 str, http::header::value::InvalidHeaderValue> for http::header::value::HeaderValue}::try_from]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/value.rs', lines 489:4-489:53
    Name pattern: [http::header::value::{core::convert::TryFrom<http::header::value::HeaderValue, &'0 str, http::header::value::InvalidHeaderValue>}::try_from]
    Visibility: public

**Model:** `HeaderValue::from_str` (the Rust body, lines 489–491, is `t.parse()`, and `FromStr for
HeaderValue` calls `HeaderValue::from_str`). Exact, as the model of `from_str`. Backed by
`hv_response_builders` (the value `text/plain; charset=utf-8`). -/
@[rust_fun
  "http::header::value::{core::convert::TryFrom<http::header::value::HeaderValue, &'0 str, http::header::value::InvalidHeaderValue>}::try_from"]
def http.header.value.HeaderValue.Insts.CoreConvertTryFromShared0StrInvalidHeaderValue.try_from
    (t : Str) :
    Result (core.result.Result http.header.value.HeaderValue
      http.header.value.InvalidHeaderValue) :=
  http.header.value.HeaderValue.from_str t

/-- The entries of a header map, in the order of the model, after `HeaderMap::try_append(key,
value)`: the new value after the last value of the name, or the new pair at the end for a new name.
`try_append2` (`http-1.6.0/src/header/map.rs` lines 1528–1566) pushes a new name at the end of the
entries, and for a name that is present links the value after its last one (`append_value`, lines
2434–2465); the iterator yields the names in entry order and the values of a name together. -/
def ExtModel.appendHeader {T : Type} (key : http.header.name.HeaderName) (value : T) :
    List (http.header.name.HeaderName × T) → List (http.header.name.HeaderName × T)
  | [] => [(key, value)]
  | e :: l =>
    if e.1.text.val = key.text.val ∧ l.all (fun e' => decide (e'.1.text.val ≠ key.text.val)) then
      e :: (key, value) :: l
    else e :: ExtModel.appendHeader key value l

/-- [http::response::{http::response::Builder}::header]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/response.rs', lines 605:4-610:63
    Name pattern: [http::response::{http::response::Builder}::header]
    Visibility: public

**Model:** the Rust body (lines 605–618). A builder that holds an error is returned unchanged
(`and_then`); otherwise the key is converted, then the value, the first error being converted to
`http::Error` by its `Into` instance, and the pair is appended (`ExtModel.appendHeader`). **Stated
exception** (human decision HVD2): the error `MaxSizeReached` of `try_append` is not modelled. It
arises only when the map has to grow beyond `MAX_SIZE` = 2^15 slots (`try_reserve_one`, `try_grow`,
`map.rs` lines 1900–1945): with 24 576 names (the limit of the crate's documentation), or with
fewer, but at least 6554, names after the map has seen many hash collisions (the "yellow" danger
state). The only target that appends a header, HV01, appends one to the empty map of
`Response::builder()`.
Exact otherwise. Backed by `hv_response_builders` (one header on an empty map, the only use the
targets make). -/
@[rust_fun "http::response::{http::response::Builder}::header"]
def http.response.Builder.header
    {K : Type _} {V : Type _} {Clause0_Error : Type _} {Clause2_Error : Type _}
    (coreconvertTryIntoKHeaderNameClause0_ErrorInst : core.convert.TryInto K
      http.header.name.HeaderName Clause0_Error)
    (coreconvertIntoClause0_ErrorErrorInst : core.convert.Into Clause0_Error http.error.Error)
    (coreconvertTryIntoVHeaderValueClause2_ErrorInst :
      core.convert.TryInto V http.header.value.HeaderValue Clause2_Error)
    (coreconvertIntoClause2_ErrorErrorInst : core.convert.Into Clause2_Error http.error.Error)
    (self : http.response.Builder) (key : K) (value : V) : Result http.response.Builder :=
  match self.inner with
  | core.result.Result.Err _ => ok self
  | core.result.Result.Ok head => do
    let k ← coreconvertTryIntoKHeaderNameClause0_ErrorInst.try_into key
    match k with
    | core.result.Result.Err e => do
      let e' ← coreconvertIntoClause0_ErrorErrorInst.into e
      ok { inner := core.result.Result.Err e' }
    | core.result.Result.Ok hn => do
      let v ← coreconvertTryIntoVHeaderValueClause2_ErrorInst.try_into value
      match v with
      | core.result.Result.Err e => do
        let e' ← coreconvertIntoClause2_ErrorErrorInst.into e
        ok { inner := core.result.Result.Err e' }
      | core.result.Result.Ok val =>
        let entries := ExtModel.appendHeader hn val head.headers.entries
        ok { inner := core.result.Result.Ok { head with headers := { entries := entries } } }

/-- [http::status::{http::status::StatusCode}::FORBIDDEN]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/status.rs', lines
    310:12-310:40 (expanded at lines 326:0-525:1)
    Name pattern: [http::status::{http::status::StatusCode}::FORBIDDEN]
    Visibility: public

**Model:** the code `403` (line 408 of the macro's table). Exact. Backed by `hv_response_builders`
and `hv_decision_table`. -/
@[rust_const "http::status::{http::status::StatusCode}::FORBIDDEN"]
def http.status.StatusCode.FORBIDDEN : Result http.status.StatusCode :=
  ok { code := 403#u16, code_range := by decide }

/-- **A fresh cancellation token** (opaque; human decision HVD2): the value of
`CancellationToken::new()`. An `opaque` constant (adds no axiom). The model gives one fixed value;
Rust allocates a new node per call, so the tokens of two configurations are independent, which this
model cannot express. Under the no-content rule no statement states or relies on a particular
value, and none relates the tokens of two calls. -/
noncomputable opaque ExtModel.newCancellationToken :
    tokio_util.sync.cancellation_token.CancellationToken :=
  Classical.choice inferInstance

/-- [tokio_util::sync::cancellation_token::{tokio_util::sync::cancellation_token::CancellationToken}::new]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/tokio-util-0.7.20/src/sync/cancellation_token.rs', lines 159:4-159:37
    Name pattern: [tokio_util::sync::cancellation_token::{tokio_util::sync::cancellation_token::CancellationToken}::new]
    Visibility: public

**Model:** `ok` of the opaque `ExtModel.newCancellationToken`. The Rust body (lines 159–163)
allocates an `Arc` of a new tree node and does not fail; the allocation is not modelled (memory
convention). Reached by HV06, the `Default` of `StreamableHttpServerConfig`. Backed by
`hv_default_configuration` (the token is not cancelled, and cancelling the token of one default
configuration leaves that of another alone). -/
@[rust_fun
  "tokio_util::sync::cancellation_token::{tokio_util::sync::cancellation_token::CancellationToken}::new"]
noncomputable def tokio_util.sync.cancellation_token.CancellationToken.new :
    Result tokio_util.sync.cancellation_token.CancellationToken :=
  ok ExtModel.newCancellationToken

/-- [rmcp::transport::streamable_http_server::tower::prim::warn_non_utf8_host]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 300:4-302:5
    (added to the module `prim` by patch 27, hunk H1; lines of the patched copy)

**Model:** `ok ()`. **Stated exception:** the side effect of the Rust body, one `tracing` event at
level `WARN` with the target `rmcp::transport::streamable_http_server::tower`, the field `host` and
the message "rejected request with non-UTF-8 Host header", is not modelled; `parse_host_header`
reports a `Host` value that `to_str` rejects with it. Backed by `hv_tracing_events`. -/
def transport.streamable_http_server.tower.prim.warn_non_utf8_host
    (_value : http.header.value.HeaderValue) : Result Unit :=
  ok ()

/-- [rmcp::transport::streamable_http_server::tower::prim::warn_malformed_host]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 305:4-311:5
    (added to the module `prim` by patch 27, hunk H1; lines of the patched copy)

**Model:** `ok ()`. **Stated exception:** the side effect of the Rust body, one `tracing` event at
level `WARN` with the target `rmcp::transport::streamable_http_server::tower`, the field `host` and
the message "rejected request with malformed Host header", is not modelled; `parse_host_header`
reports a `Host` text that is not an authority with it. Backed by `hv_tracing_events`. -/
def transport.streamable_http_server.tower.prim.warn_malformed_host
    (_value : Str) : Result Unit :=
  ok ()

/-- [rmcp::transport::streamable_http_server::tower::prim::warn_missing_host]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 314:4-319:5
    (added to the module `prim` by patch 27, hunk H1; lines of the patched copy)

**Model:** `ok ()`. **Stated exception:** the side effect of the Rust body, one `tracing` event at
level `WARN` with the target `rmcp::transport::streamable_http_server::tower`, no field and the
message "rejected request with missing Host header and no :authority", is not modelled;
`parse_host_header` reports a request with neither `Host` nor `:authority` with it. Backed by
`hv_tracing_events`. -/
def transport.streamable_http_server.tower.prim.warn_missing_host : Result Unit :=
  ok ()

/-- [rmcp::transport::streamable_http_server::tower::prim::warn_disallowed_host]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 322:4-328:5
    (added to the module `prim` by patch 27, hunk V1; lines of the patched copy)

**Model:** `ok ()`. **Stated exception:** the side effect of the Rust body, one `tracing` event at
level `WARN` with the target `rmcp::transport::streamable_http_server::tower`, the field `host` and
the message "rejected request with disallowed Host header (possible DNS rebinding attempt)", is not
modelled; `validate_dns_rebinding_headers` reports a host that is not on the allowlist with it.
Backed by `hv_tracing_events`. -/
def transport.streamable_http_server.tower.prim.warn_disallowed_host
    (_value : transport.streamable_http_server.tower.NormalizedAuthority) : Result Unit :=
  ok ()

/-- [rmcp::transport::streamable_http_server::tower::prim::warn_non_utf8_origin]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 331:4-337:5
    (added to the module `prim` by patch 27, hunk V2; lines of the patched copy)

**Model:** `ok ()`. **Stated exception:** the side effect of the Rust body, one `tracing` event at
level `WARN` with the target `rmcp::transport::streamable_http_server::tower`, the field `origin`
and the message "rejected request with non-UTF-8 Origin header", is not modelled;
`validate_origin_header` reports an `Origin` value that `to_str` rejects with it. Backed by
`hv_tracing_events`. -/
def transport.streamable_http_server.tower.prim.warn_non_utf8_origin
    (_value : http.header.value.HeaderValue) : Result Unit :=
  ok ()

/-- [rmcp::transport::streamable_http_server::tower::prim::warn_malformed_origin]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 340:4-346:5
    (added to the module `prim` by patch 27, hunk V2; lines of the patched copy)

**Model:** `ok ()`. **Stated exception:** the side effect of the Rust body, one `tracing` event at
level `WARN` with the target `rmcp::transport::streamable_http_server::tower`, the field `origin`
and the message "rejected request with malformed Origin header", is not modelled;
`validate_origin_header` reports an `Origin` text that does not parse with it. Backed by
`hv_tracing_events`. -/
def transport.streamable_http_server.tower.prim.warn_malformed_origin
    (_value : Str) : Result Unit :=
  ok ()

/-- [rmcp::transport::streamable_http_server::tower::prim::warn_disallowed_origin]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 349:4-355:5
    (added to the module `prim` by patch 27, hunk V2; lines of the patched copy)

**Model:** `ok ()`. **Stated exception:** the side effect of the Rust body, one `tracing` event at
level `WARN` with the target `rmcp::transport::streamable_http_server::tower`, the field `origin`
and the message "rejected request with disallowed Origin header (possible cross-origin attack)", is
not modelled; `validate_origin_header` reports an origin that is not on the allowlist with it.
Backed by `hv_tracing_events`. -/
def transport.streamable_http_server.tower.prim.warn_disallowed_origin
    (_value : transport.streamable_http_server.tower.NormalizedOrigin) : Result Unit :=
  ok ()

/-! ## Protocol-header checks of the Streamable HTTP server (PH01–PH11, translation patch 27)

Models of the library instances and constants that the protocol-header checks reach (PH01–PH11,
human decision PHD1 of 2026-12-18) and of the `prim` functions that hunks W, M, H, A, F, J and T of
translation patch 27 add to `transport/streamable_http_server/tower.rs` (PHD3; signed off on
2026-12-19, PHD15). Four opaque constants (PHD2, PHD15): `ExtModel.extensionsRequestMeta` (the
`_meta` stored in an `Extensions`, an abstract type since MHD2), `ExtModel.jsonRpcErrorBody` (the
serialized body of a JSON-RPC error response, TRD2 extended to these bodies),
`ExtModel.toolsCallName` and `ExtModel.standardHeadersOutcome` (the serialization of the message and
the `mcp_headers` checks, which are not translated). The source lines of std are those of the
toolchain nightly-2026-11-25, of `http` those of 1.6.0, of `serde_json` those of 1.0.157; the lines
of the `prim` functions are those of the patched copy. The models are backed by the `ph_*` tests of
patch 02 (module `protocol_header_boundary_tests` of `tower.rs`). -/

/-- [alloc::rcs::arc::{impl core::clone::Clone for alloc::rcs::arc::Arc<T>}::clone]:
    Source: '/rustc/library/alloc/src/rcs/arc.rs', lines 2514:4-2514:32

**Model:** the same value (the model of `Arc` is its shared value; a clone shares it). Exact up to
the reference count, which the model does not have: the abort when the count passes `isize::MAX`
(the test at line 2543 and `abort_immediate` at line 2544 of the `clone` of lines 2514–2549) is
outside the memory convention. Backed by the text ids of the `ph_*` tests: PH02, PH03, PH04, PH08
(for PH01) and PH11 clone a `RequestId::String`, which holds an `Arc<str>`, into their errors. -/
@[rust_fun "alloc::rcs::arc::{core::clone::Clone<alloc::rcs::arc::Arc<@T>>}::clone"]
def alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone {T : Type} {A : Type}
    (_inst : core.alloc.AllocatorClone A) (self : alloc.rcs.arc.Arc T) :
    Result (alloc.rcs.arc.Arc T) :=
  ok self

/-- [http::header::name::ALLOW]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/header/name.rs', lines
    81:12-81:41 (expanded at lines 156:0-990:1)

**Model:** the name `allow` (`http-1.6.0/src/header/name.rs` line 329: `(Allow, ALLOW, b"allow")` in
the table of `standard_headers!`). Exact. Backed by `ph_responses` (the `allow` header of the 405
response). -/
@[rust_const "http::header::name::ALLOW"]
def http.header.name.ALLOW : Result http.header.name.HeaderName :=
  ok { text := toStr "allow" }

/-- [http::status::{http::status::StatusCode}::METHOD_NOT_ALLOWED]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/http-1.6.0/src/status.rs', lines
    310:12-310:40 (expanded at lines 326:0-525:1)

**Model:** the code `405` (`http-1.6.0/src/status.rs` line 414: `(405, METHOD_NOT_ALLOWED, "Method
Not Allowed")`). Exact. Backed by `ph_responses`. -/
@[rust_const "http::status::{http::status::StatusCode}::METHOD_NOT_ALLOWED"]
def http.status.StatusCode.METHOD_NOT_ALLOWED : Result http.status.StatusCode :=
  ok { code := 405#u16, code_range := by decide }

namespace ExtModel

/-- The `Extensions` of a client request: the field `extensions` of its variant's envelope (the
`GetExtensions` impl of `variant_extension!`, `model/meta.rs` lines 139–152, for the 22 variants of
`ClientRequest`). -/
def clientRequestExtensions : model.ClientRequest → model.extension.Extensions
  | .PingRequest r => r.extensions
  | .InitializeRequest r => r.extensions
  | .DiscoverRequest r => r.extensions
  | .CompleteRequest r => r.extensions
  | .SetLevelRequest r => r.extensions
  | .GetPromptRequest r => r.extensions
  | .ListPromptsRequest r => r.extensions
  | .ListResourcesRequest r => r.extensions
  | .ListResourceTemplatesRequest r => r.extensions
  | .ReadResourceRequest r => r.extensions
  | .SubscriptionsListenRequest r => r.extensions
  | .SubscribeRequest r => r.extensions
  | .UnsubscribeRequest r => r.extensions
  | .CallToolRequest r => r.extensions
  | .ListToolsRequest r => r.extensions
  | .CustomRequest r => r.extensions
  | .GetTaskRequest r => r.extensions
  | .UpdateTaskRequest r => r.extensions
  | .CancelTaskRequest r => r.extensions
  | .ListSkillsRequest r => r.extensions
  | .GetSkillRequest r => r.extensions
  | .ReadResourceDirectoryRequest r => r.extensions

/-- **The request `_meta` stored in an `Extensions`** (opaque, human decisions PHD2, PHD15):
`extensions.get::<RequestMetaObject>()` (`model/extension.rs` lines 89–94), the value inserted under
the type `RequestMetaObject`, `none` if there is none. Why opaque: `Extensions` is an abstract type
(MHD2; its map holds `Box<dyn AnyClone + Send + Sync>` values keyed by `TypeId`, which Aeneas does
not translate). What a statement can rely on: `prim::request_meta` returns this value or the empty
map, nothing else. -/
opaque extensionsRequestMeta : model.extension.Extensions → Option model.meta.RequestMetaObject

/-- **The serialized body of a JSON-RPC error response** (opaque, human decisions PHD2, PHD15:
the rule TRD2 for response bodies, extended to these bodies): the `BoxBody` of
`Full::new(Bytes::from(serde_json::to_vec(err).expect(..))).boxed()`, a function of the error
value only. Its bytes are not modelled (serde is not translated); the `ph_*` tests compare them
with the JSON of the error. -/
noncomputable opaque jsonRpcErrorBody (err : model.JsonRpcError) :
    http_body_util.combinators.box_body.BoxBody bytes.bytes.Bytes Never

/-- **The tool name the body checks look up** (opaque, human decisions PHD2, PHD15): `some
name` if `serde_json::to_value(message)` succeeds, its member `method` is the text `tools/call`
and its member `params.name` is a text, `none` otherwise (`prim::body_headers_check`, the chain of
`Value::get`, `as_str` and `filter`). Opaque because the serialization of the message is not
translated. The calls of the schema closure in `ph_standard_headers` show these cases: the method
compared exactly (no call for `tools/callx`, `xtools/call` or `TOOLS/CALL`), the name passed as it
is (also empty, or with spaces and capitals), no call for a `params.name` that is not text, and a
call for a notification with the method `tools/call`. It has no case for the stack overflow of that
serialization or of the drop of its value on a deeply nested message (stated exception of
`prim::body_headers_check`). -/
opaque toolsCallName : model.JsonRpcMessage model.ClientRequest model.ClientResult
    model.ClientNotification → Option Str

/-- **The outcome of `mcp_headers::validate_request_headers`** on the serialized message (opaque,
human decisions PHD2, PHD15): `none` for `Ok(())`, `some reason` for `Err(reason)`, and `none`
if `serde_json::to_value(message)` fails (`let Ok(value) = .. else { return Ok(()) }`). A function
of the headers, the message and the tool schema. Opaque because neither the serialization nor
`mcp_headers.rs` is translated (PHD1: `validate_request_headers` is not covered). It has no case
for a stack overflow on a deeply nested message or tool schema (stated exceptions of
`prim::body_headers_check`). -/
opaque standardHeadersOutcome : http.header.map.HeaderMap http.header.value.HeaderValue →
    model.JsonRpcMessage model.ClientRequest model.ClientResult model.ClientNotification →
    Option (serde_json.map.Map String serde_json.value.Value) → Option String

/-- The MCP method name of the handshake request (`InitializeResultMethod::VALUE`), spelled by its
characters because the whole word is banned in Lean sources (`scripts/lean_guard.py`; human
decision PHD4). -/
def handshakeMethod : String := String.ofList ['i', 'n', 'i', 't', 'i', 'a', 'l', 'i', 'z', 'e']

/-- The values of the header whose name is the bytes `n` (after `headerNameOf?`, `[]` if they are
not a header name), in `get_all` order: the values of the pairs with that lowercased name, in the
order of the pairs (the model of `HeaderMap` keeps the pairs in `iter` order, where the values of a
name follow each other in insertion order). -/
def headerValuesOf (h : http.header.map.HeaderMap http.header.value.HeaderValue)
    (n : List Std.U8) : List http.header.value.HeaderValue :=
  match headerNameOf? n with
  | none => []
  | some l => (h.entries.filter (fun e => decide (e.1.text.val = l))).map Prod.snd

end ExtModel

/-- [rmcp::transport::streamable_http_server::tower::prim::warn_init_version_mismatch]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 363:4-370:5
    (added to the module `prim` by patch 27, hunk W; lines of the patched copy)

**Model:** `ok ()`. **Stated exception:** the side effect of the Rust body, one `tracing` event at
level `WARN` with the target `rmcp::transport::streamable_http_server::tower`, the fields `header`
and `body` and the message of upstream lines 655–659 (it names the header and
`params.protocolVersion`), is not modelled; `validate_header_matches_init_body` reports with it a
header that differs from the version of the handshake body. Backed by `ph_init_mismatch_event`
(also the order of the field names: `message`, `header`, `body`). -/
def transport.streamable_http_server.tower.prim.warn_init_version_mismatch
    (_header _body : Str) : Result Unit :=
  ok ()

/-- [rmcp::transport::streamable_http_server::tower::prim::request_meta]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 373:4-378:5
    (added to the module `prim` by patch 27, hunk M; lines of the patched copy)

**Model:** the `RequestMetaObject` stored in the request's `Extensions`
(`ExtModel.extensionsRequestMeta` of `ExtModel.clientRequestExtensions`), else the empty map. The
body is `request.get_meta()`, which is `self.extensions().get::<RequestMetaObject>()
.unwrap_or(RequestMetaObject::static_empty())` (`variant_extension!`, `model/meta.rs` lines
166–168); `static_empty` is a `OnceLock` initialised with `Default::default` (lines 433–436), the
empty map (`RequestMetaObject` is a transparent newtype of `MetaObject`, lines 390–393). Exact
relative to the opaque `ExtModel.extensionsRequestMeta`. Never fails. Backed by `ph_request_meta`,
`ph_required_header_and_meta` and `ph_legacy_classification` (requests with and without a stored
`_meta`, also a handshake request with one). -/
noncomputable def transport.streamable_http_server.tower.prim.request_meta
    (request : model.ClientRequest) : Result model.meta.RequestMetaObject :=
  match ExtModel.extensionsRequestMeta (ExtModel.clientRequestExtensions request) with
  | some m => ok m
  | none => ok ({ entries := [] } : serde_json.map.Map String serde_json.value.Value)

/-- [rmcp::transport::streamable_http_server::tower::prim::contains_header]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 381:4-383:5
    (added to the module `prim` by patch 27, hunk H; lines of the patched copy)

**Model:** whether `prim::get_header` finds a value. The body is `headers.contains_key(name)`,
which is `key.find(self).is_some()` (`http-1.6.0/src/header/map.rs` lines 963–968), the same
`find` through the `Sealed for &str` impl that `HeaderMap::get` uses (the model of `get_header`);
an entry found always has its first value. Exact. Backed by `ph_required_header_and_meta` (any
value, also not text or empty; the name in any case). -/
def transport.streamable_http_server.tower.prim.contains_header
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (headerName : Str) :
    Result Bool := do
  let v ← transport.streamable_http_server.tower.prim.get_header headers headerName
  ok v.isSome

/-- [rmcp::transport::streamable_http_server::tower::prim::header_protocol_version]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 386:4-393:5
    (added to the module `prim` by patch 27, hunk H; lines of the patched copy)

**Model:** the first `MCP-Protocol-Version` value (`prim::get_header` of the constant's text,
`HEADER_MCP_PROTOCOL_VERSION`, `transport/common/http_header.rs` line 3), its text
(`ExtModel.headerValueText?`, the model of `HeaderValue::to_str`), decoded by
`model.meta.prim.decode_protocol_version` of `Value::String`. The body is
`headers.get(..).and_then(|value| value.to_str().ok()).and_then(|s|
serde_json::from_value(Value::String(s.to_owned())).ok())`. `from_value` is `T::deserialize(value)`
(`serde_json-1.0.157/src/value/mod.rs` lines 1064–1069) with the owned `Value` as deserializer
(`value/de.rs` line 282); `ProtocolVersion::deserialize` (`model.rs` lines 281–298) asks for a
`String`, whose `deserialize_string` (lines 396 ff.) gives the visitor the owned text of a
`Value::String`: the same result as for the borrowed `Value` of `decode_protocol_version` (one of
the five known versions as its constant, any other text as `Cow::Owned`). The text of a
`HeaderValue` that passes `to_str` is visible ASCII, so `ExtModel.strOfBytes?` never returns
`none` on it. Exact. Backed by `ph_legacy_classification` (the fallback of PH08 with a known
version, two values, no header). Within PH08 an unknown or non-text header never reaches it:
`validate_protocol_version_header` (TR14) refuses it first unless the request has a `_meta`
version, which then wins. -/
def transport.streamable_http_server.tower.prim.header_protocol_version
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    Result (Option model.ProtocolVersion) := do
  let v ← transport.streamable_http_server.tower.prim.get_header headers
    (toStr "MCP-Protocol-Version")
  match v.bind ExtModel.headerValueText? with
  | none => ok none
  | some t =>
    match ExtModel.strOfBytes? t.val with
    | none => ok none
    | some s => model.meta.prim.decode_protocol_version (.String s)

/-- [rmcp::transport::streamable_http_server::tower::prim::header_values]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 396:4-398:5
    (added to the module `prim` by patch 27, hunk A; lines of the patched copy)

**Model:** the first two values of the name in `get_all` order (`ExtModel.headerValuesOf`, then
`List.take 2`), collected by `ExtModel.collectVec` with 8-byte elements. The body is
`headers.get_all(name).iter().take(2).collect()` (hunk A, human decision PHD7: the original calls
`next` at most twice, lines 1014–1018): `get_all` (`http-1.6.0/src/header/map.rs` lines 940–948)
keeps the index that `key.find(self)` gives, the same `find` as `get`, and its iterator yields the
entry's first value and then its extra values in insertion order; `take(2)` stops after two.
Exact; with at most two elements `collectVec` never fails. Backed by `ph_standard_headers` (no
value, one, two equal, two different in both orders, three). -/
def transport.streamable_http_server.tower.prim.header_values
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue) (headerName : Str) :
    Result (alloc.vec.Vec http.header.value.HeaderValue) :=
  -- `&HeaderValue` is 8 bytes (the `collect` into a `Vec` reserves `len * 8`).
  ExtModel.collectVec 8 ((ExtModel.headerValuesOf headers headerName.val).take 2)

/-- [rmcp::transport::streamable_http_server::tower::prim::is_initialize_value]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 401:4-403:5
    (added to the module `prim` by patch 27, hunk A; lines of the patched copy)

**Model:** whether the bytes of the value are the UTF-8 bytes of `ExtModel.handshakeMethod`. The
body is `value == HeaderValue::from_static(..)` of the method name: `PartialEq<HeaderValue> for
&HeaderValue` is `**self == *other` (`http-1.6.0/src/header/value.rs` lines 694–699),
`PartialEq for HeaderValue` compares the field `inner` only, not `is_sensitive` (lines 587–592),
and `PartialEq for Bytes` compares the bytes (`bytes-1.12.2/src/bytes.rs` lines 773–777);
`from_static` of the visible-ASCII name does not panic (lines 61–75). Exact. Backed by
`ph_standard_headers` (the name, also in a value marked sensitive, a trailing space, another case,
another method). -/
def transport.streamable_http_server.tower.prim.is_initialize_value
    (value : http.header.value.HeaderValue) : Result Bool :=
  ok (decide (value.inner.data.val = ExtModel.utf8 ExtModel.handshakeMethod))

/-- [rmcp::transport::streamable_http_server::tower::prim::method_mismatch_message]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 406:4-411:5
    (added to the module `prim` by patch 27, hunk A; lines of the patched copy)

**Model:** the text "Mcp-Method header `", then `String::from_utf8_lossy` of the value's bytes
(the text itself if they are UTF-8, else `ExtModel.utf8LossyChars`, one `U+FFFD` per maximal
invalid subpart, decision TRD4), then "` does not match body method `" and the method name and a
closing backquote: the `format!` of the original lines 1028–1031 with no width or precision, so
`Display` of the `Cow<str>` writes its text unchanged. Exact (allocation failure is outside the
memory convention). Backed by `ph_standard_headers` (text, non-UTF-8 and partly invalid values). -/
def transport.streamable_http_server.tower.prim.method_mismatch_message
    (value : http.header.value.HeaderValue) : Result String :=
  let text := match ExtModel.strOfBytes? value.inner.data.val with
    | some s => s
    | none => String.ofList (ExtModel.utf8LossyChars value.inner.data.val)
  ok ("Mcp-Method header `" ++ text ++ "` does not match body method `" ++
    ExtModel.handshakeMethod ++ "`")

/-- [rmcp::transport::streamable_http_server::tower::prim::init_mismatch_message]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 414:4-418:5
    (added to the module `prim` by patch 27, hunk F; lines of the patched copy)

**Model:** the text "Invalid Request: MCP-Protocol-Version header (", the header text, ") does not
match ", the method name, " params.protocolVersion (", the body's version and ")": the `format!`
of the original lines 662–664 with two inline `str` arguments without width or precision, which
`Display` of `str` writes unchanged. Exact (allocation failure is outside the memory convention).
Backed by `ph_init_body_header` and `ph_legacy_classification`. -/
def transport.streamable_http_server.tower.prim.init_mismatch_message
    (header body : Str) : Result String := do
  let h ← Str.Insts.AllocBorrowToOwnedString.to_owned header
  let b ← Str.Insts.AllocBorrowToOwnedString.to_owned body
  ok ("Invalid Request: MCP-Protocol-Version header (" ++ h ++
    ") does not match " ++ ExtModel.handshakeMethod ++ " params.protocolVersion (" ++ b ++ ")")

/-- [rmcp::transport::streamable_http_server::tower::prim::missing_meta_message]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 421:4-426:5
    (added to the module `prim` by patch 27, hunk F; lines of the patched copy)

**Model:** the text "Invalid params: request _meta is missing or has malformed required fields: "
followed by the keys joined with ", " (`[&str]::join`, `alloc/src/str.rs` line 75, and
`join_generic_copy`, lines 148–219, with the macros of lines 83–121: the separator between
consecutive elements, none before the first or after the last; the empty text for no key): the
`format!` of the original lines 694–697. Exact. **Stated exception:** `join` panics when the total
length overflows `usize` ("attempt to join into collection with len > usize::MAX"); the model does
not have this case, which the callers cannot reach (at most the two keys of
`missing_required_keys`, `model/meta.rs` lines 521–533). Backed by `ph_request_meta` and
`ph_legacy_classification` (one and two keys). -/
def transport.streamable_http_server.tower.prim.missing_meta_message
    (missing : Slice Str) : Result String := do
  let parts ← missing.val.mapM Str.Insts.AllocBorrowToOwnedString.to_owned
  ok ("Invalid params: request _meta is missing or has malformed required fields: " ++
    ", ".intercalate parts)

/-- [rmcp::transport::streamable_http_server::tower::prim::meta_mismatch_message]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 429:4-436:5
    (added to the module `prim` by patch 27, hunk F; lines of the patched copy)

**Model:** the text "MCP-Protocol-Version header (", the header text, ") does not match request
_meta protocolVersion (", the text of the `_meta` version and ")": the `format!` of the original
lines 713–715. `Display for ProtocolVersion` is `self.0.fmt(f)` (`model.rs` lines 162–166), the
`Display` of its `Cow<str>`, which writes the text unchanged without width or precision. Exact.
Backed by `ph_request_meta` and `ph_legacy_classification`. -/
def transport.streamable_http_server.tower.prim.meta_mismatch_message
    (header : Str) (metaVersion : model.ProtocolVersion) : Result String := do
  let h ← Str.Insts.AllocBorrowToOwnedString.to_owned header
  let m ← match metaVersion with
    | .Borrowed t => Str.Insts.AllocBorrowToOwnedString.to_owned t
    | .Owned t => ok t
  ok ("MCP-Protocol-Version header (" ++ h ++ ") does not match request _meta protocolVersion (" ++
    m ++ ")")

/-- [rmcp::transport::streamable_http_server::tower::prim::jsonrpc_error_body]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 439:4-444:5
    (added to the module `prim` by patch 27, hunk J; lines of the patched copy)

**Model:** `ok` of the opaque `ExtModel.jsonRpcErrorBody err` (TRD2 extended, PHD2). The body is
`serde_json::to_vec(err).expect("serialize JsonRpcError")` and the boxed `Full` of its bytes, as
in the three original responses (lines 618–623, 631–636, 973–978). No panic: `to_vec`
(`serde_json-1.0.157/src/ser.rs` lines 2213–2220) writes into a `Vec`, whose writes do not fail, and
fails only if a `Serialize` impl fails or a map has non-string keys; the derived `Serialize` of
`JsonRpcError`, `ErrorData` and `ErrorCode` (`model.rs` lines 591, 652, 628), the hand-written one
of `NumberOrString` (lines 349–359: an `i64` or a `str`) and the `const_string!` one of
`JsonRpcVersion2_0` (lines 95–102, 142: the text `2.0`) do neither, and the optional `data` is a
`serde_json::Value`, whose maps have `String` keys. Exact relative to the opaque body. Backed
by `ph_responses` and the other `ph_*` tests, which compare the bytes with `serde_json::to_vec` of
the expected error and its JSON. -/
noncomputable def transport.streamable_http_server.tower.prim.jsonrpc_error_body
    (err : model.JsonRpcError) :
    Result (http_body_util.combinators.box_body.BoxBody bytes.bytes.Bytes Never) :=
  ok (ExtModel.jsonRpcErrorBody err)

/-- [rmcp::transport::streamable_http_server::tower::prim::body_headers_check]:
    Source: 'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 447:4-465:5
    (added to the module `prim` by patch 27, hunk T; lines of the patched copy)

**Model:** the closure `tool_schema` is called once, on the tool name `ExtModel.toolsCallName
message`, if there is one, and not at all otherwise, through `FnOnce::call_once`
(`inst.FnMutInst.FnOnceInst.call_once`), the method Rust calls: `.and_then(tool_schema)` (line
1054) is `Option::and_then`, whose `Some(x) => f(x)` (`core/src/option.rs` lines 1539–1547) is a
call of `FnOnce` (modelled with `call_once` above); the result is `Ok ()` or `Err reason` as the
opaque `ExtModel.standardHeadersOutcome` of the headers, the message and the schema says (`none` if
no name). The body is the tail of the original `validate_standard_headers` after its
handshake branch (lines 1043–1058): `serde_json::to_value(message)` (on failure `Ok(())`), the
`tools/call` lookup ending in `.and_then(tool_schema)`, and
`mcp_headers::validate_request_headers(headers, &value, schema.as_deref())`, whose `Err(reason)`
the caller turns into the 400 response. Exact relative to the two opaque functions, with
**stated exceptions:** the recursion of `serde_json::to_value(message)`
(`serde_json-1.0.157/src/value/mod.rs` lines 1022–1027, the `Serialize` of `Value` in
`src/value/ser.rs` lines 11–31) and of the drop of the serialized `value` over a deeply nested
message (its `_meta`, `params` or tool `arguments`), and the recursion of
`collect_property_annotations` (`mcp_headers.rs` lines 118–138) over a deeply nested tool schema,
can overflow the stack (an abort), which the opaque functions do not have. A message parsed by
`expect_json` (`serde_json::from_slice`, `server_side_http.rs` line 256, nesting limit 128,
`serde_json` `src/de.rs` line 63) is not deep enough for the first. Backed by `ph_standard_headers`
(the closure's calls: once with the tool's name as it is for `tools/call`, also an empty name and
one with spaces and capitals, also for a notification with that method; none for `prompts/get`, for
a `params.name` that is not text or for a custom method `tools/callx`, `xtools/call` or
`TOOLS/CALL` whose params have a name; a schema that the checks use, for a request and for a
notification with the method `tools/call`; the request's id, also a text id, in the error, none for
the notification; rejected and accepted `tools/call`, notifications, `server/discover`). -/
noncomputable def transport.streamable_http_server.tower.prim.body_headers_check {T0 : Type}
    (inst : core.ops.function.Fn T0 Str
      (Option (alloc.rcs.arc.Arc (serde_json.map.Map String serde_json.value.Value))))
    (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (message : model.JsonRpcMessage model.ClientRequest model.ClientResult
      model.ClientNotification)
    (toolSchema : T0) : Result (core.result.Result Unit String) :=
  match ExtModel.toolsCallName message with
  | none => ok (outcome (ExtModel.standardHeadersOutcome headers message none))
  | some toolName => do
    let schema ← inst.FnMutInst.FnOnceInst.call_once toolSchema toolName
    ok (outcome (ExtModel.standardHeadersOutcome headers message (schema.map (·.data))))
where
  /-- `None` is `Ok ()`, `Some reason` is `Err reason`. -/
  outcome : Option String → core.result.Result Unit String
    | none => .Ok ()
    | some reason => .Err reason

/-! ## Synchronous checks of `transport/auth/enterprise.rs` (EM01–EM04, translation patch 28)

Models of the library functions that EM01 `validate_endpoint` and EM04 `Resource::is_exact` reach
beyond those of earlier sections (`Url::parse`, `Url::host`, `Url::scheme`, `Url::fragment`, the
loopback tests of `Ipv4Addr` and `Ipv6Addr`, `str::eq_ignore_ascii_case`, string equality), and of
the three functions of the module `prim` that hunk S1 of translation patch 28 adds to
`transport/auth/enterprise.rs` for EM03 `parse_scope` (human decisions EMD1–EMD4 of 2026-12-21:
EMD1 the scope EM01–EM04, EMD3 the patch and EMD4 this trust base, accepted for translation
review; signed off on 2026-12-22, EMD12). Two opaque constants (EMD4), `ExtModel.urlUsername` and
`ExtModel.urlPassword`, as `urlScheme` and `urlFragment` of patch 06 (AD4): `url.Url` is abstract.
EM02 `is_scope_token` needs no model. The source lines of std are those of the toolchain
nightly-2026-11-25, of `url` those of 2.5.9, of `hashbrown` (the `HashSet` of std) those of
0.17.1; the lines of the `prim` functions are those of the patched copy. The models are backed by
the `em_*` tests of patch 02 (module `enterprise_boundary_tests` of `enterprise.rs`). -/

namespace ExtModel

/-- **Username of a URL** (opaque, human decision EMD4 2026-12-21): `urlUsername u` is the value of
`url::Url::username` on `u` (`url-2.5.9/src/lib.rs` lines 1053–1060: the slice of the
serialization from the end of the scheme plus `://` up to `username_end` when the URL has an
authority and that range is not empty, otherwise `""`). Opaque because `url.Url` is abstract; its
relation to `urlSerialization` and the other components is not stated. Placeholder for compiled
evaluation: the empty string (see `urlParse`). -/
opaque urlUsername : url.Url → Str :=
  fun _ => Slice.new Std.U8

/-- **Password of a URL** (opaque, human decision EMD4 2026-12-21): `urlPassword u` is the value of
`url::Url::password` on `u` (`url-2.5.9/src/lib.rs` lines 1086–1098: `Some` of the slice from just
after `username_end` up to the `@` before the host when the URL has an authority, `username_end` is
not the end of the serialization and the byte at `username_end` is `:`, otherwise `None`; the
`debug_assert!` of line 1093, that the byte before the host is `@`, holds for every URL the parser
builds, `src/parser.rs` lines 904–930). The parser writes no `:` for an empty password
(`src/parser.rs` lines 908–914), so for a parsed URL the value is never `some ""`; the model does
not state this. Opaque because `url.Url` is abstract. Placeholder for compiled evaluation: `None`
(see `urlParse`). -/
opaque urlPassword : url.Url → Option Str :=
  fun _ => none

/-- A byte of a scope token: the bytes that `is_scope_token` accepts (`enterprise.rs` line 742 of
upstream `7caec76`: `b'!' | b'#'..=b'[' | b']'..=b'~'`, i.e. 0x21, 0x23–0x5B and 0x5D–0x7E, the
`NQCHAR` of RFC 6749 section 3.3). -/
def isScopeTokenByte (b : Std.U8) : Bool :=
  b.val = 33 || (35 ≤ b.val && b.val ≤ 91) || (93 ≤ b.val && b.val ≤ 126)

/-- A scope token: non-empty, every byte a scope-token byte: the predicate of `is_scope_token`
(`enterprise.rs` lines 738–743 of upstream `7caec76`), restated on bytes for the model of
`prim::all_scope_tokens`, which calls the translated `is_scope_token` (EM02) in Rust. A model
cannot call a translated function (`FunsExternal` comes before `Funs`), so the restatement is part
of this model; its agreement with the translation of `is_scope_token` is proved
(`Proofs.External.Enterprise.is_scope_token_eq_isScopeToken`, no premise; human decision EMD6), so
it adds no trust. -/
def isScopeToken (l : List Std.U8) : Bool :=
  !l.isEmpty && l.all isScopeTokenByte

/-- The parts as `Str` slices, in order; `fail undef` for a part longer than `Usize.max` bytes,
which no part of a Rust `&str` is (the size convention). -/
def strsOfParts : List (List Std.U8) → Result (List Str)
  | [] => ok []
  | p :: ps =>
    if h : p.length ≤ Usize.max then do
      let rest ← strsOfParts ps
      ok (Slice.from p h :: rest)
    else fail .undef

end ExtModel

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for &'_0 [T]}::eq]:
    Source: '/rustc/library/core/src/array/equality.rs', lines 86:4-86:40
    Name pattern: [core::array::equality::{core::cmp::PartialEq<&'0 [@T], [@U; @N]>}::eq]
    Visibility: public

**Model:** `**self == *other` (lines 81–88), the impl for `[T]`
(`Slice.Insts.CoreCmpPartialEqArray.eq`, the `eq` of lines 43–53 of the same file). Exact.
Reached by EM04 `Resource::is_exact` (`values.as_slice() == [expected]`, `enterprise.rs` line 593
of upstream `7caec76`); backed by `em_resource_is_exact`. -/
@[rust_fun "core::array::equality::{core::cmp::PartialEq<&'0 [@T], [@U; @N]>}::eq"]
def Shared0Slice.Insts.CoreCmpPartialEqArray.eq {T : Type} {U : Type} {N : Std.Usize}
    (cmpPartialEqInst : core.cmp.PartialEq T U) (self : Slice T) (other : Array U N) :
    Result Bool :=
  Slice.Insts.CoreCmpPartialEqArray.eq cmpPartialEqInst self other

/-- [alloc::vec::{alloc::vec::Vec<T>}::as_slice]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1773:4-1773:40
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::as_slice]
    Visibility: public

**Model:** the same elements (lines 1773–1792: the slice of `self.len` elements from
`self.as_ptr()`; `alloc.vec.Vec.deref` of the Aeneas library). Exact. Reached by EM04; backed by
`em_resource_is_exact`. -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::as_slice"]
def alloc.vec.Vec.as_slice {T : Type} (_A : Type) (self : alloc.vec.Vec T) : Result (Slice T) :=
  ok (alloc.vec.Vec.deref self)

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::len]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 406:4-406:30
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::len]
    Visibility: public

**Model:** the number of elements (`self.base.len()`, lines 406–408; hashbrown counts the stored
keys). Exact for a set without two equal elements, which every set that the models build is
(`HashSet::insert` adds only a new element; `prim::split_space_set` removes repeated parts); the
model does not check it. `fail undef` above `Usize.max` elements, which no Rust set has (the size
convention). Reached by EM03 `parse_scope`; backed by `em_parse_scope`. -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::len"]
def std.collections.hash.set.HashSet.len {T : Type} {S : Type} {A : Type}
    (self : std.collections.hash.set.HashSet T S A) : Result Std.Usize :=
  if h : self.elements.length ≤ Usize.max then ok (Slice.from self.elements h).len
  else fail .undef

/-- [url::{url::Url}::username]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/url-2.5.9/src/lib.rs', lines 1053:4-1053:34
    Name pattern: [url::{url::Url}::username]
    Visibility: public

**Model:** `ok (urlUsername self)`, an opaque value (lines 1053–1060; the function does not
panic: `slice` of a range within the serialization). Reached by EM01; backed by
`em_endpoint_userinfo_and_fragment`. -/
@[rust_fun "url::{url::Url}::username"]
def url.Url.username (self : url.Url) : Result Str :=
  ok (ExtModel.urlUsername self)

/-- [url::{url::Url}::password]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/url-2.5.9/src/lib.rs', lines 1086:4-1086:42
    Name pattern: [url::{url::Url}::password]
    Visibility: public

**Model:** `ok (urlPassword self)`, an opaque value (lines 1086–1098; the `debug_assert!` of line
1093 holds for every `Url` the parser builds, so the function does not panic). Reached by EM01;
backed by `em_endpoint_userinfo_and_fragment`. -/
@[rust_fun "url::{url::Url}::password"]
def url.Url.password (self : url.Url) : Result (Option Str) :=
  ok (ExtModel.urlPassword self)

/-- [rmcp::transport::auth::enterprise::prim::split_space_set]:
    Source: 'crates/rmcp/src/transport/auth/enterprise.rs', lines 829:4-831:5
    (the module `prim` added by patch 28, hunk S1; lines of the patched copy)

**Model:** the set of the parts of `scope` between the space bytes (32) (`ExtModel.splitBytes`, the
`str::split` model with a one-byte ASCII pattern), each kept once, at its first position
(`List.eraseDups`), with hash builder `ExtModel.randomState` and the `Global` allocator. The Rust
body is the original expression of `parse_scope` (upstream line 733 at `7caec76`):
`scope.split(' ').collect()` into a `HashSet<&str>`; `FromIterator for HashSet`
(`std/src/collections/hash/set.rs` lines 1182–1193) builds
`HashSet::with_hasher(Default::default())` and extends it (lines 1232–1241), and hashbrown's
`extend` inserts each part in order (`hashbrown-0.17.1/src/map.rs` lines 4867–4882, `src/set.rs`
lines 1291–1293), keeping the stored key of an equal one, as the model of `HashSet::insert`.
Each part is a slice of `scope`. Stated exceptions, as for `HashSet::new`: the `RandomState` keys
are random in Rust and an unknown constant here, and the panic of the operating system's random
source is not modelled (review rule of `ExtModel.randomState`); the table growth is not modelled
(memory convention). Exact up to the order of `elements`, which in Rust is the table order
(unspecified); the callers use only the length, `all` and the set as a whole. Backed by
`em_parse_scope`. -/
def transport.auth.enterprise.prim.split_space_set (scope : Str) :
    Result
      (std.collections.hash.set.HashSet Str std.hash.random.RandomState alloc.alloc.Global) := do
  let parts ← ExtModel.strsOfParts (ExtModel.splitBytes (ExtModel.byte 32) scope.val)
  ok { hash_builder := ExtModel.randomState, alloc := alloc.alloc.Global.mk,
       elements := parts.eraseDups }

/-- [rmcp::transport::auth::enterprise::prim::all_scope_tokens]:
    Source: 'crates/rmcp/src/transport/auth/enterprise.rs', lines 834:4-836:5
    (the module `prim` added by patch 28, hunk S1; lines of the patched copy)

**Model:** whether every element is a scope token (`ExtModel.isScopeToken`). The Rust body is the
original expression of `parse_scope` (upstream line 734 at `7caec76`):
`scopes.iter().all(|s| is_scope_token(s))`, which calls the translated `is_scope_token` (EM02) on
each element until one is not a token; `is_scope_token` returns for every input and has no side
effect, so the result does not depend on the order of the elements or on where `all` stops. Exact:
`ExtModel.isScopeToken` agrees with the translated `is_scope_token`
(`Proofs.External.Enterprise.is_scope_token_eq_isScopeToken`, EMD6). Backed by
`em_parse_scope` and `em_scope_token_bytes`. -/
def transport.auth.enterprise.prim.all_scope_tokens
    (scopes : std.collections.hash.set.HashSet Str std.hash.random.RandomState alloc.alloc.Global) :
    Result Bool :=
  ok (scopes.elements.all (fun s => ExtModel.isScopeToken s.val))

/-- [rmcp::transport::auth::enterprise::prim::split_space_count]:
    Source: 'crates/rmcp/src/transport/auth/enterprise.rs', lines 839:4-841:5
    (the module `prim` added by patch 28, hunk S1; lines of the patched copy)

**Model:** the number of parts of `scope` between the space bytes (`ExtModel.splitBytes`), one
more than the number of spaces. The Rust body is the original expression of `parse_scope`
(upstream line 734 at `7caec76`): `scope.split(' ').count()`. The count is at most the length of
`scope` plus one; the `fail undef` branch above `Usize.max` parts is the size convention (a
`&str` has at most `isize::MAX` bytes). Exact. Backed by `em_parse_scope`. -/
def transport.auth.enterprise.prim.split_space_count (scope : Str) : Result Std.Usize := do
  let parts := ExtModel.splitBytes (ExtModel.byte 32) scope.val
  if h : parts.length ≤ Usize.max then ok (Slice.from parts h).len else fail .undef

/-! ## Synchronous helpers of `handler/server/skill_catalog.rs` (SC01–SC08, translation patch 29)

Models of the nine functions of the module `prim` that translation patch 29 adds to
`crates/rmcp/src/handler/server/skill_catalog.rs` (behind the cargo feature `skills-fs`) for SC01
`parent`, SC02 `file_name`, SC03 `uri_of`, SC04 `is_textual`, SC05 `mime_type_of`, SC06
`is_manifest`, SC07 `check_walked` and SC08 `directory_child` (human decisions SCD1–SCD4 of
2026-12-23: SCD1 the scope, SCD2 the feature `skills-fs` in the translated feature set, SCD4 the
patch, the Charon `opaque` entry `rmcp::handler::server::skill_catalog::prim` and these models,
accepted for translation review; SCD5 and SCD6 of 2026-12-24: hunk D1 is a closure with no `prim`
function, and the module has nine functions; signed off on 2026-12-24, SCD9). Each `prim` function
holds an original expression of the file; every model is exact, with no `opaque` constant and no
axiom. The models of `rsplit_once_slash` and `rsplit_once_dot` are written over the helper
`ExtModel.rsplitOnceByte` below. The other externals the targets reach are earlier models of this
file or definitions of the Aeneas library (`trusted/evidence/README.md`, "Skill-catalog helpers").
The source lines of std are those of the toolchain nightly-2026-11-25; the lines of the `prim`
functions are those of the patched copy (patches 01–29), the lines of the original expressions those
of upstream `7caec76`. The models are backed by the `sc_*` tests of patch 02 (module
`skill_catalog_boundary_tests` of `skill_catalog.rs`). -/

namespace ExtModel

/-- `Some` of the bytes before and after the last occurrence of the byte `sep`, `none` if there is
none: `str::rsplit_once` with an ASCII `char` pattern (`core/src/str/mod.rs` lines 2024–2031:
`next_match_back` of the searcher, then `(&self[..start], &self[end..])`; `Pattern for char`,
`core/src/str/pattern.rs` lines 609–629, a `CharSearcher` over the whole haystack; its
`next_match_back`, lines 548–595, finds with `memrchr` the last byte equal to the last byte of the
UTF-8 encoding of the char, which for an ASCII char is the char itself, so `start` is the index of
the last `sep` and `end = start + 1`). `ExtModel.lastSegmentStart` is that `end`. -/
def rsplitOnceByte (sep : Std.U8) (s : Str) : Option (Str × Str) :=
  if sep ∈ s.val then
    let i := lastSegmentStart sep s.val
    some (Slice.from (s.val.take (i - 1)) (length_take_le_max s _),
      Slice.from (s.val.drop i) (length_drop_le_max s _))
  else none

end ExtModel

/-- [rmcp::handler::server::skill_catalog::prim::rsplit_once_slash]:
    Source: 'crates/rmcp/src/handler/server/skill_catalog.rs', lines 786:4-788:5
    (the module `prim` added by patch 29, hunk P1; lines of the patched copy)

**Model:** `ExtModel.rsplitOnceByte` at `/` (47). The Rust body is the original expression
`path.rsplit_once('/')` of `parent` and `file_name` (upstream lines 711 and 715 at `7caec76`).
Defined on every `Str`; exact. Backed by `sc_parent_and_file_name`. -/
def handler.server.skill_catalog.prim.rsplit_once_slash (path : Str) :
    Result (Option (Str × Str)) :=
  ok (ExtModel.rsplitOnceByte (ExtModel.byte 47) path)

/-- [rmcp::handler::server::skill_catalog::prim::rsplit_once_dot]:
    Source: 'crates/rmcp/src/handler/server/skill_catalog.rs', lines 791:4-793:5
    (the module `prim` added by patch 29, hunk M1; lines of the patched copy)

**Model:** `ExtModel.rsplitOnceByte` at `.` (46). The Rust body is the original expression
`file_name(path).rsplit_once('.')` of `mime_type_of` (upstream lines 746–747 at `7caec76`), with
the file name as the argument. Defined on every `Str`; exact. Backed by `sc_mime_type_of`. -/
def handler.server.skill_catalog.prim.rsplit_once_dot (fileName : Str) :
    Result (Option (Str × Str)) :=
  ok (ExtModel.rsplitOnceByte (ExtModel.byte 46) fileName)

/-- [rmcp::handler::server::skill_catalog::prim::starts_with]:
    Source: 'crates/rmcp/src/handler/server/skill_catalog.rs', lines 796:4-798:5
    (the module `prim` added by patch 29, hunk T1; lines of the patched copy)

**Model:** whether the bytes of `pre` are a prefix of the bytes of `value`. The Rust body is the
original `mime_type.starts_with("text/")` of `is_textual` (upstream line 732 at `7caec76`) with
the prefix as an argument: `str::starts_with` (`core/src/str/mod.rs` lines 1440–1442,
`pat.is_prefix_of(self)`), for a `&str` pattern `haystack.as_bytes().starts_with(self.as_bytes())`
(`core/src/str/pattern.rs` lines 1030–1032), and `<[T]>::starts_with` (`core/src/slice/mod.rs`
lines 2650–2656: `self.len() >= n && needle == &self[..n]`); as
`handler.server.router.tool.prim.starts_with` (patch 22). Defined on every `Str`; exact. Backed
by `sc_is_textual`. -/
def handler.server.skill_catalog.prim.starts_with (value : Str) (pre : Str) : Result Bool :=
  ok (decide (pre.val <+: value.val))

/-- [rmcp::handler::server::skill_catalog::prim::uri_scheme]:
    Source: 'crates/rmcp/src/handler/server/skill_catalog.rs', lines 801:4-803:5
    (the module `prim` added by patch 29, hunk U1; lines of the patched copy)

**Model:** the `String` `skill://`. The Rust body is the original `String::from(URI_SCHEME)` of
`uri_of` (upstream line 719 at `7caec76`; `URI_SCHEME` is `"skill://"`, line 118;
`From<&str> for String`, `alloc/src/string.rs` lines 3350–3358). Exact. Backed by
`sc_uri_of_bytes`. -/
def handler.server.skill_catalog.prim.uri_scheme : Result String :=
  ok "skill://"

/-- [rmcp::handler::server::skill_catalog::prim::percent_byte]:
    Source: 'crates/rmcp/src/handler/server/skill_catalog.rs', lines 806:4-808:5
    (the module `prim` added by patch 29, hunk U1; lines of the patched copy)

**Model:** `%` and the two upper-case hexadecimal digits of the byte (`ExtModel.percentEncodeByte`),
as a `String`. The Rust body is the original `format!("%{byte:02X}")` of `uri_of` (upstream line
724 at `7caec76`): `UpperHex for u8` writes the digits of the byte from the table
`0123456789ABCDEF` without a prefix (`core/src/fmt/num.rs` lines 8–75, `radix_integer!`), and
`Formatter::pad_integral` (`core/src/fmt/mod.rs`, from line 1893) pads them with `0` to the width
2 of the `0` flag; a byte has at most two digits, so the result is always three ASCII characters.
Exact. Backed by `sc_uri_of_bytes`. -/
def handler.server.skill_catalog.prim.percent_byte (byte : Std.U8) : Result String :=
  ok (String.ofList ((ExtModel.percentEncodeByte byte).map (fun b => Char.ofNat b.val)))

/-- [rmcp::handler::server::skill_catalog::prim::first_unsupported]:
    Source: 'crates/rmcp/src/handler/server/skill_catalog.rs', lines 812:4-817:5
    (the module `prim` added by patch 29, hunk C1; lines of the patched copy)

**Model:** the first entry of kind `Unsupported`, `none` if there is none. The Rust body is the
original `entries.iter().find(|entry| entry.kind == Kind::Unsupported)` of `check_walked`
(upstream line 421 at `7caec76`), followed by `.copied()`: the `find` of `slice::Iter`
(`core/src/slice/iter/macros.rs` lines 338–349, the items in order, the first for which the
predicate holds), the derived `PartialEq` of `Kind` (line 271), `Option::copied`
(`core/src/option.rs` lines 2135–2145). Exact. Backed by `sc_check_walked_unsupported`. -/
def handler.server.skill_catalog.prim.first_unsupported
    (entries : Slice handler.server.skill_catalog.Entry) :
    Result (Option handler.server.skill_catalog.Entry) :=
  ok (entries.val.find? (fun e => match e.kind with
    | .Unsupported => true
    | _ => false))

/-- [rmcp::handler::server::skill_catalog::prim::file_count_and_bytes]:
    Source: 'crates/rmcp/src/handler/server/skill_catalog.rs', lines 820:4-826:5
    (the module `prim` added by patch 29, hunk C1; lines of the patched copy)

**Model:** the number of `File` entries and the sum of their sizes; `fail integerOverflow` when
the sum exceeds `u64::MAX`. The Rust body is the original pair `(files.clone().count(),
files.map(|entry| entry.size).sum::<u64>())` of `check_walked` (upstream lines 427–431 at
`7caec76`), `files` the entries of kind `File` (`Filter`): `Filter::count` sums `1` for each
item the predicate keeps (`core/src/iter/adapters/filter.rs` lines 135–148), at most the length
of the slice, so it never overflows; `Sum for u64` is a `fold` with `a + b` under
`#[rustc_inherit_overflow_checks]` (`core/src/iter/traits/accum.rs` lines 47–60), checked in the
translated configuration (overflow checks on), and as the sizes are not negative some partial sum
overflows exactly when the total does. The count is computed before the sum, as in the original;
it cannot fail. The `fail undef` branch above `Usize.max` entries is the size convention (a slice
has at most `isize::MAX` elements). Exact. Backed by `sc_check_walked_limits` and
`sc_check_walked_byte_sum_overflow`. -/
def handler.server.skill_catalog.prim.file_count_and_bytes
    (entries : Slice handler.server.skill_catalog.Entry) : Result (Std.Usize × Std.U64) :=
  let files := entries.val.filter (fun e => match e.kind with
    | .File => true
    | _ => false)
  let total := (files.map (fun e => e.size.val)).sum
  if total ≤ U64.max then
    if files.length ≤ Usize.max then
      ok (⟨BitVec.ofNat _ files.length⟩, ⟨BitVec.ofNat _ total⟩)
    else fail .undef
  else fail .integerOverflow

/-- [rmcp::handler::server::skill_catalog::prim::unsupported_message]:
    Source: 'crates/rmcp/src/handler/server/skill_catalog.rs', lines 829:4-831:5
    (the module `prim` added by patch 29, hunk C1; lines of the patched copy)

**Model:** the path followed by the literal text ` is unavailable, is a symlink or special file,
or has a non-UTF-8 name`; `fail undef` off UTF-8 (the `Str` convention), the "capacity overflow"
panic above `isize::MAX` bytes (`ExtModel.growString`). The Rust body is the first `format!` of
`check_walked` (upstream lines 422–425 at `7caec76`) with the path as an inline argument (the
`Display` of `str` writes it as it is). Exact. Backed by `sc_check_walked_unsupported`. -/
def handler.server.skill_catalog.prim.unsupported_message (path : Str) : Result String :=
  match ExtModel.strOfBytes? path.val with
  | some p => ExtModel.growString
      (p ++ " is unavailable, is a symlink or special file, or has a non-UTF-8 name")
  | none => fail undef

/-- [rmcp::handler::server::skill_catalog::prim::over_limit_message]:
    Source: 'crates/rmcp/src/handler/server/skill_catalog.rs', lines 834:4-839:5
    (the module `prim` added by patch 29, hunk C1; lines of the patched copy)

**Model:** the literal text with both counts and both limits (512 and 16777216) in decimal. The Rust
body is the second `format!` of `check_walked` (upstream lines 433–436 at `7caec76`; the limits
are `SKILL_FILE_LIMIT` and `SKILL_BYTE_LIMIT`, lines 113 and 116; `Display` of `usize` and `u64`,
`core/src/fmt/num.rs` lines 121–170, the decimal digits without padding). Exact. Backed by
`sc_check_walked_limits`. -/
def handler.server.skill_catalog.prim.over_limit_message (files : Std.Usize) (bytes : Std.U64) :
    Result String :=
  ok (toString files.val ++ " files and " ++ toString bytes.val ++
    " bytes exceed the limit of 512 files or 16777216 bytes, so hosts need not load it")

/-! ## `mcp_headers.rs` x-mcp-header annotation checks (PA01–PA10, translation patch 30)

External functions reached by the targets PA01–PA10 of `crates/rmcp/src/transport/common/mcp_headers.rs`
with translation patch 30 (human decisions PAD1, PAD2 and PAD5 of 2026-12-25: PAD1 the scope, PAD2
the patch, its nine `prim` functions under the existing Charon `opaque` entry of the module `prim`
of patch 07 and these models, accepted for translation review; PAD5 the model law of
`prim::all_tchar`; signed off on 2026-12-28, PAD12): four accessors of `serde_json::Value`, three
functions of `serde_json::Map` and the `next` of its two iterators (`serde_json 1.0.157`, opaque in
the Charon settings; exact models over the mirror of `Value` of patch 09 and the sorted-entries
model of `Map`), and the nine `prim` functions that patch 30 adds to the module `prim` of patch 07
(one-line wrappers of `ToString`, `[&str]::join`, `str::chars().all` and five `format!` messages;
exact models, the float text through the existing `ExtModel.f64JsonText` and the `Debug` text of a
`str` through the existing `ExtModel.strDebug`). No axiom, no new `opaque` constant. The source
lines of std are those of the toolchain nightly-2026-11-25; the lines of the `prim` functions are
those of the patched copy (patches 01–30), the lines of the original expressions those of upstream
`7caec76`. The models are backed by the `pa_*` tests of patch 02 (module
`param_header_boundary_tests` of `mcp_headers.rs`). -/

/-- [serde_json::value::{serde_json::value::Value}::as_object]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/value/mod.rs', lines 393:4-393:58

**Model:** the body (lines 393–398): the map of `Value::Object`, `None` for every other variant.
Exact. Backed by `pa_off_chain_flags`, `pa_value_at` and `pa_extract_name`. -/
@[rust_fun "serde_json::value::{serde_json::value::Value}::as_object"]
def serde_json.value.Value.as_object (self : serde_json.value.Value) :
    Result (Option (serde_json.map.Map _root_.String serde_json.value.Value)) :=
  match self with
  | .Object m => ok (some m)
  | _ => ok none

/-- [serde_json::value::{serde_json::value::Value}::as_array]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/value/mod.rs', lines 452:4-452:49

**Model:** the body (lines 452–457): the vector of `Value::Array`, `None` for every other variant.
Exact. Backed by `pa_off_chain_keyword_classes` and `pa_off_chain_flags`. -/
@[rust_fun "serde_json::value::{serde_json::value::Value}::as_array"]
def serde_json.value.Value.as_array (self : serde_json.value.Value) :
    Result (Option (alloc.vec.Vec serde_json.value.Value)) :=
  match self with
  | .Array v => ok (some v)
  | _ => ok none

/-- [serde_json::value::{serde_json::value::Value}::as_number]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/value/mod.rs', lines 560:4-560:46

**Model:** the body (lines 560–565): the number of `Value::Number`, `None` for every other variant.
Exact. Backed by `pa_primitive_to_string`. -/
@[rust_fun "serde_json::value::{serde_json::value::Value}::as_number"]
def serde_json.value.Value.as_number (self : serde_json.value.Value) :
    Result (Option serde_json.number.Number) :=
  match self with
  | .Number n => ok (some n)
  | _ => ok none

/-- [serde_json::value::{serde_json::value::Value}::as_bool]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/value/mod.rs', lines 735:4-735:41

**Model:** the body (lines 735–740): the boolean of `Value::Bool`, `None` for every other variant.
Exact. Backed by `pa_primitive_to_string`. -/
@[rust_fun "serde_json::value::{serde_json::value::Value}::as_bool"]
def serde_json.value.Value.as_bool (self : serde_json.value.Value) : Result (Option _root_.Bool) :=
  match self with
  | .Bool b => ok (some b)
  | _ => ok none

/-- [serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::contains_key]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/map.rs', lines 96:4-99:36

**Model:** `true` exactly when `ExtModel.HashMap.find` (the lookup of the `Map::get` model) returns
`some`. The Rust function is `self.map.contains_key(key)` (lines 96–102), a `BTreeMap` search by
`Ord::cmp`; for sorted entries with distinct keys and an `Ord` that agrees with `Eq` (`Q = str`, the
only instance: byte order and byte equality) it finds the key exactly when some entry has it. As
for `HashMap::contains_key`, the result does not depend on which of several equal keys is found.
Never fails for `Q = str` and keys of at most `Usize.max` bytes. Exact. Backed by
`pa_validate_root_annotation`. -/
@[rust_fun
  "serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::contains_key"]
def serde_json.map.MapStringValue.contains_key {Q : Type}
    (coreborrowBorrowStringQInst : core.borrow.Borrow String Q)
    (_corecmpOrdInst : core.cmp.Ord Q) (corecmpEqInst : core.cmp.Eq Q)
    (_corehashHashInst : core.hash.Hash Q)
    (self : serde_json.map.Map String serde_json.value.Value) (key : Q) : Result Bool := do
  let r ← ExtModel.HashMap.find coreborrowBorrowStringQInst corecmpEqInst key self.entries
  ok r.isSome

/-- [serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::iter]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/map.rs', lines 313:4-313:30

**Model:** an iterator over all entries, in key order (`Iter { iter: self.map.iter() }`, lines
313–317; the model of `serde_json.map.Iter`). Exact. Backed by `pa_property_annotations_paths`
and `pa_validate_duplicates` (the key order). -/
@[rust_fun
  "serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::iter"]
def serde_json.map.MapStringValue.iter
    (self : serde_json.map.Map String serde_json.value.Value) : Result serde_json.map.Iter :=
  ok { rest := self.entries }

/-- [serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::values]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/map.rs', lines 337:4-337:34

**Model:** an iterator over the values of all entries, in key order (`Values { iter:
self.map.values() }`, lines 337–341; the model of `serde_json.map.Values`). Exact. Backed by
`pa_off_chain_keyword_classes` and `pa_off_chain_flags`. -/
@[rust_fun
  "serde_json::map::{serde_json::map::Map<alloc::string::String, serde_json::value::Value>}::values"]
def serde_json.map.MapStringValue.values
    (self : serde_json.map.Map String serde_json.value.Value) : Result serde_json.map.Values :=
  ok { rest := self.entries.map Prod.snd }

/-- [serde_json::map::{impl core::iter::traits::iterator::Iterator<(&'a alloc::string::String, &'a serde_json::value::Value)> for serde_json::map::Iter<'a>}::next]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/map.rs', lines 582:12-582:52 (the `delegate_iterator!` expansion invoked at line 1077)

**Model:** the first entry not yet returned and the iterator past it; `None` and the same iterator
when none is left (`self.iter.next()`, lines 582–584, `btree_map::Iter::next`, which returns the
entries in ascending key order and then `None`, also on every later call: it is a
`FusedIterator`). Exact. Backed by `pa_property_annotations_paths`. -/
@[rust_fun
  "serde_json::map::{core::iter::traits::iterator::Iterator<serde_json::map::Iter<'a>, (&'a alloc::string::String, &'a serde_json::value::Value)>}::next"]
def serde_json.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAStringSharedAValue.next
    (self : serde_json.map.Iter) :
    Result ((Option (String × serde_json.value.Value)) × serde_json.map.Iter) :=
  match self.rest with
  | [] => ok (none, self)
  | e :: rest => ok (some e, { rest := rest })

/-- [serde_json::map::{impl core::iter::traits::iterator::Iterator<&'a serde_json::value::Value> for serde_json::map::Values<'a>}::next]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/serde_json-1.0.157/src/map.rs', lines 582:12-582:52 (the `delegate_iterator!` expansion invoked at line 1159)

**Model:** the first value not yet returned and the iterator past it; `None` and the same iterator
when none is left (`self.iter.next()`, lines 582–584, `btree_map::Values::next`, a
`FusedIterator` as well). Exact. Backed by `pa_off_chain_keyword_classes`. -/
@[rust_fun
  "serde_json::map::{core::iter::traits::iterator::Iterator<serde_json::map::Values<'a>, &'a serde_json::value::Value>}::next"]
def serde_json.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAValue.next
    (self : serde_json.map.Values) :
    Result ((Option serde_json.value.Value) × serde_json.map.Values) :=
  match self.rest with
  | [] => ok (none, self)
  | v :: rest => ok (some v, { rest := rest })

/-- [rmcp::transport::common::mcp_headers::prim::bool_to_string]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 585:4-587:5
    (the module `prim` of patch 07, function added by patch 30, hunk P; lines of the patched copy)

**Model:** `"true"` or `"false"`. The Rust body is the original `b.to_string()` of
`primitive_to_string` (upstream line 52 at `7caec76`): `SpecToString for bool`,
`alloc/src/string.rs` lines 3060–3065, `String::from(if *self { "true" } else { "false" })`, the
text of `Display for bool` (`core/src/fmt/mod.rs` lines 2910–2914). Exact. Backed by
`pa_primitive_to_string`. -/
def transport.common.mcp_headers.prim.bool_to_string (b : Bool) : Result String :=
  ok (if b then "true" else "false")

/-- [rmcp::transport::common::mcp_headers::prim::number_to_string]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 589:4-591:5
    (the module `prim` of patch 07, function added by patch 30, hunk P; lines of the patched copy)

**Model:** `ExtModel.jsonNumberText`. The Rust body is the original `n.to_string()` of
`primitive_to_string` (upstream line 53 at `7caec76`): the blanket `ToString` through `Display
for Number`, which without `arbitrary_precision` (`number.rs` lines 356–364) writes the `itoa`
decimal text of `N::PosInt` and `N::NegInt` and the `zmij` `format_finite` text of `N::Float`,
with no padding: the texts of `ExtModel.jsonNumberText` (the decimal integers, and the float text
`ExtModel.f64JsonText`, opaque, the text that `write_f64` writes, `ser.rs` lines 1716–1723). Exact
for the integers; a float's text is that opaque value. The test builds differ: rmcp's
dev-dependencies enable `serde_json/arbitrary_precision`, where `Display` writes the number's
stored text (see `serde_json.number.Number`); for a number built from a `u64`, an `i64` or a
finite `f64`, as the tests build them, that text is the same `itoa` or `zmij` text
(`Number::from_f64`, `number.rs` lines 183–199, and the integer `From` instances, lines
746–797). Backed by `pa_primitive_to_string`. -/
def transport.common.mcp_headers.prim.number_to_string (n : serde_json.number.Number) :
    Result String :=
  ok (ExtModel.jsonNumberText n)

/-- [rmcp::transport::common::mcp_headers::prim::join_dot]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 593:4-595:5
    (the module `prim` of patch 07, function added by patch 30, hunk A; lines of the patched copy)

**Model:** the parts joined with `.`, subject to the `String` length limit (`ExtModel.growString`,
as `model.skill.prim.join_slash`). The Rust body is the original `annotation.path.join(".")` of
`validate_param_header_annotations` (upstream line 172 at `7caec76`) with the path as the
argument: `Join<&str> for [S]` (`alloc/src/str.rs` lines 72–80) and `join_generic_copy` (lines
148–219), which reserves the exact total length, panicking above `usize::MAX` ("attempt to join
into collection with len > usize::MAX") or, through `Vec::with_capacity`, above `isize::MAX`
bytes, then copies the parts with `.` between consecutive ones; `""` for no part. `fail undef` if
a part is not UTF-8, which no Rust `&str` is (convention `Str` above). Exact. Backed by
`pa_property_annotations_paths` and `pa_validate_annotation_values`. -/
def transport.common.mcp_headers.prim.join_dot (path : Slice Str) : Result String :=
  match path.val.mapM (fun s => ExtModel.strOfBytes? s.val) with
  | some parts => ExtModel.growString (String.intercalate "." parts)
  | none => fail undef

/-- [rmcp::transport::common::mcp_headers::prim::all_tchar]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 598:4-600:5
    (the module `prim` of patch 07, function added by patch 30, hunk A; lines of the patched copy)

**Model:** whether every byte of `header` is a `tchar` byte (`ExtModel.isHeaderTchar`). The Rust
body is the original `header.chars().all(is_tchar)` of `validate_param_header_annotations`
(upstream line 179 at `7caec76`) with the header as the argument (`super::is_tchar`): `str::chars`
(`core/src/str/mod.rs` lines 1099–1101) and `Iterator::all` (`core/src/iter/traits/iterator.rs`
lines 2848–2863, stops at the first `false`) over `is_tchar` (upstream lines 81–100, the target
G02). Defined on every `Str`; on valid UTF-8 (every Rust `&str`) it equals the char-level test:
an ASCII character is one byte, and `is_tchar` and `isHeaderTchar` accept the same 77 ASCII
characters; a non-ASCII character is rejected by `is_tchar` and has only bytes `≥ 0x80`, which
`isHeaderTchar` rejects. Exact on every `&str`: proved as the model law
`Proofs.External.Base64Std.all_tchar_eq_all_isTchar` (human decision PAD5; restated in
`proofs/Proofs/Internal/External.lean`), which ties this model on the UTF-8 bytes of a string to
the signed-off G02 definition `Defs.McpHeaders.isTchar` on its chars, as
`Proofs.External.Base64Std.any_isControlOrNonAsciiByte_utf8` does for `has_control_or_non_ascii`.
Backed by `pa_validate_annotation_values`. -/
def transport.common.mcp_headers.prim.all_tchar (header : Str) : Result Bool :=
  ok (header.val.all ExtModel.isHeaderTchar)

/-- [rmcp::transport::common::mcp_headers::prim::not_string_message]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 602:4-604:5
    (the module `prim` of patch 07, function added by patch 30, hunk A; lines of the patched copy)

**Model:** the text ``property `<prop>`: x-mcp-header must be a string``, subject to the `String`
length limit; `fail undef` off UTF-8. The Rust body is the original `format!` of upstream line 174
at `7caec76`, with the same format string (`prop` an inline argument, written by `Display for
str`). Exact. Backed by `pa_validate_annotation_values`. -/
def transport.common.mcp_headers.prim.not_string_message (prop : Str) : Result String :=
  match ExtModel.strOfBytes? prop.val with
  | some p => ExtModel.growString ("property `" ++ p ++ "`: x-mcp-header must be a string")
  | none => fail undef

/-- [rmcp::transport::common::mcp_headers::prim::empty_message]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 606:4-608:5
    (the module `prim` of patch 07, function added by patch 30, hunk A; lines of the patched copy)

**Model:** the text ``property `<prop>`: x-mcp-header must not be empty``, subject to the `String`
length limit; `fail undef` off UTF-8. The Rust body is the original `format!` of upstream line 177
at `7caec76`. Exact. Backed by `pa_validate_annotation_values`. -/
def transport.common.mcp_headers.prim.empty_message (prop : Str) : Result String :=
  match ExtModel.strOfBytes? prop.val with
  | some p => ExtModel.growString ("property `" ++ p ++ "`: x-mcp-header must not be empty")
  | none => fail undef

/-- [rmcp::transport::common::mcp_headers::prim::not_token_message]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 610:4-612:5
    (the module `prim` of patch 07, function added by patch 30, hunk A; lines of the patched copy)

**Model:** the text ``property `<prop>`: x-mcp-header `<header>` is not a valid HTTP token``,
subject to the `String` length limit; `fail undef` off UTF-8. The Rust body is the original
`format!` of upstream lines 180–182 at `7caec76`. Exact. Backed by
`pa_validate_annotation_values`. -/
def transport.common.mcp_headers.prim.not_token_message (prop : Str) (header : Str) :
    Result String :=
  match ExtModel.strOfBytes? prop.val, ExtModel.strOfBytes? header.val with
  | some p, some h => ExtModel.growString
      ("property `" ++ p ++ "`: x-mcp-header `" ++ h ++ "` is not a valid HTTP token")
  | _, _ => fail undef

/-- [rmcp::transport::common::mcp_headers::prim::duplicate_message]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 614:4-616:5
    (the module `prim` of patch 07, function added by patch 30, hunk A; lines of the patched copy)

**Model:** the text ``property `<prop>`: duplicate x-mcp-header `<header>` (case-insensitive)``,
subject to the `String` length limit; `fail undef` off UTF-8. The Rust body is the original
`format!` of upstream lines 185–187 at `7caec76`. Exact. Backed by `pa_validate_duplicates`. -/
def transport.common.mcp_headers.prim.duplicate_message (prop : Str) (header : Str) :
    Result String :=
  match ExtModel.strOfBytes? prop.val, ExtModel.strOfBytes? header.val with
  | some p, some h => ExtModel.growString
      ("property `" ++ p ++ "`: duplicate x-mcp-header `" ++ h ++ "` (case-insensitive)")
  | _, _ => fail undef

/-- The `Debug` text of an `Option<&str>` whose `Some` holds the string `t`: `None`, or `Some(`, the
`Debug` text of `t` (`ExtModel.strDebug`) and `)` (the derived `Debug` of `Option`,
`core/src/option.rs` line 592, writes `debug_tuple("Some").field(..)`; without the alternate flag
that is `Some(`, the field's `Debug` text and `)`). `none` if the string is not UTF-8. -/
def ExtModel.optionStrDebug? : Option Str → Option String
  | none => some "None"
  | some s => (ExtModel.strOfBytes? s.val).map (fun t => "Some(" ++ ExtModel.strDebug t ++ ")")

/-- [rmcp::transport::common::mcp_headers::prim::type_message]:
    Source: 'crates/rmcp/src/transport/common/mcp_headers.rs', lines 618:4-623:5
    (the module `prim` of patch 07, function added by patch 30, hunk A; lines of the patched copy)

**Model:** the text ``property `<prop>`: x-mcp-header requires a primitive type
(string/integer/boolean), got <other:?>`` with the `Debug` text of `other`
(`ExtModel.optionStrDebug?`: `None` or `Some("…")` with `ExtModel.strDebug`, whose non-ASCII
escapes depend on the existing opaque predicate `ExtModel.nonAsciiDebugEscaped`), subject to the
`String` length limit; `fail undef` off UTF-8. The Rust body is the original `format!` of upstream
lines 192–195 at `7caec76`, with the same format string (the `\` at the end of its first line
removes the line break and the next line's indentation). Exact up to that predicate. Backed by
`pa_validate_annotation_values` and `pa_validate_check_order`. -/
def transport.common.mcp_headers.prim.type_message (prop : Str) (other : Option Str) :
    Result String :=
  match ExtModel.strOfBytes? prop.val, ExtModel.optionStrDebug? other with
  | some p, some o => ExtModel.growString
      ("property `" ++ p ++
        "`: x-mcp-header requires a primitive type (string/integer/boolean), got " ++ o)
  | _, _ => fail undef
