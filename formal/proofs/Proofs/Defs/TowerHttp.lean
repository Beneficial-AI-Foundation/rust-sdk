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
public import Proofs.Defs.AuthMetadata
public import Proofs.Defs.Text
public import Proofs.Defs.HttpHeader

@[expose] public section

/-!
# Definitions for the internal `tower.rs` statements TR11–TR14 and TR19

Drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) on 2026-12-10 for the specification stage
of the `transport/` cycle (drafter A, round 1 and its fixes; moved here in the round-3 fixes, lead
decision under human decision TRD14, accepted (TRD17)). Spec owner: Hoang Le Truong. Signed off by
the spec owner on 2026-12-10 (TRD16). Imported from the `Proofs` root since the sign-off. The
statements are proved in `formal/proofs/Proofs/Transport/TransportServer.lean` and restated in
`formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`.

The module is named for the HTTP-level checks of `tower.rs` that it describes, which span more than
the `Accept` header: the `Accept` media types (TR11–TR13c), the `MCP-Protocol-Version` header
(TR14) and the HTTP status of a JSON-RPC reply (TR19). Its namespace is `Defs.Tower`, that of
`Proofs.Defs.Tower` (T07, T08, signed off) and `Proofs.Defs.TowerAllowlist` (TR20–TR26), so the
statements name these definitions unqualified under `open Defs.Tower` wherever they live.

Written from `tower.rs` (upstream `7caec76`; for the patch-23 targets the copy with translation
patches 01–23, whose lines are marked "patched"; patch 27 moves those after line 266) and the
sources of the crates it calls (`rust-src` of `nightly-2026-11-25`, `http-1.6.0`), not copied from
the trusted models of `formal/trusted/Rmcp/FunsExternal.lean`. They use the trusted names only where
the statement must name a trusted value or bound: `ExtModel.maxStringBytes` (the largest Rust
`String`, `isize::MAX` bytes), the response head `ExtModel.ResponseParts` and the header-map types
of `Rmcp.TypesExternal`. The text helpers are those of `Defs.Text`, the header facts those of
`Defs.HttpHeader`, and `str::trim` is the signed-off `Defs.AuthMetadata.trimUnicodeWhitespace`
(A07). -/

namespace Defs.Tower

open Aeneas Aeneas.Std Defs.Text Defs.HttpHeader

/-! ## Media-type quality (TR11) -/

/-- **The quality values that exclude a media range**: `0`, and `0.` followed by at most three
`0`s (`tower.rs` lines 97–107 upstream, patched 165–177: a fraction of more than three bytes or
with a byte that is not an ASCII digit is ignored, lines 103–105; otherwise the value excludes the
range exactly when the whole part is `"0"` and every fractional digit is `0`, line 106). -/
def zeroQualities : List String := ["0", "0.", "0.0", "0.00", "0.000"]

/-- **`quality_is_acceptable`** on the bytes of the trimmed `q` value: `false` exactly for the
texts of `zeroQualities`. Any other text, including a malformed weight such as `0.0000`, `00`,
`-0`, `+0` or `0e0`, is acceptable (the comment of lines 97–100; recorded behaviour TRSR-A6). -/
def qualityIsAcceptable (q : List U8) : Bool :=
  !((zeroQualities.map utf8Bytes).contains q)

/-! ## Splitting outside quotes (TR12, TR12a, TR12b) -/

/-- **One step of the quoting state** of `split_unquoted` (the closure of upstream `tower.rs`
lines 60–73; patched `unquoted_step`, lines 90–105): from the flags `quoted`, `escaped` and a
character, the new flags and whether the character splits. An escaped character clears `escaped`
(lines 63–64); a backslash inside quotes sets it (65–66); a `"` flips `quoted` (67–68); any other
character splits exactly when it is the delimiter outside quotes (69–70). The triple is
`(quoted, escaped, split)`. -/
def unquotedStep (quoted escaped : Bool) (c delimiter : Char) : Bool × Bool × Bool :=
  if escaped then (quoted, false, false)
  else if quoted && c == '\\' then (quoted, true, false)
  else if c == '"' then (!quoted, false, false)
  else (quoted, false, !quoted && c == delimiter)

/-- The pieces of a character list split at the characters for which `unquotedStep` says split,
the splitting characters removed, from the flags `quoted` and `escaped` and the reversed current
piece `cur`; the rest after the last split is the last piece, also when it is empty. -/
def splitUnquotedChars (delimiter : Char) : Bool → Bool → List Char → List Char → List (List Char)
  | _, _, cur, [] => [cur.reverse]
  | q, e, cur, c :: cs =>
    match unquotedStep q e c delimiter with
    | (q', e', true) => cur.reverse :: splitUnquotedChars delimiter q' e' [] cs
    | (q', e', false) => splitUnquotedChars delimiter q' e' (c :: cur) cs

/-- **The pieces of `split_unquoted(value, delimiter)`** (upstream lines 59–74: `str::split` with
the stateful closure, `core/src/str/mod.rs` lines 1690–1698, and the iterator
`SplitInternal::next`, `core/src/str/iter.rs` lines 657–674, which yields the text between
consecutive splitting characters, and `get_end`, lines 642–654, which then yields the rest, also
when empty, `allow_trailing_empty` being set by `split`): the string split at every delimiter
outside double quotes, a quote preceded by a backslash inside quotes not counting as a quote.
There is always at least one piece: `""` gives `[""]`, and a trailing delimiter gives a trailing
empty piece. -/
def splitUnquoted (delimiter : Char) (s : String) : List String :=
  (splitUnquotedChars delimiter false false [] s.toList).map String.ofList

/-- The byte ranges of consecutive pieces separated by a splitting character of `w` bytes,
starting at the byte offset `start`. -/
def rangesOfPieces (w : Nat) : Nat → List String → List (Nat × Nat)
  | _, [] => []
  | start, p :: ps =>
    (start, start + byteLength p) :: rangesOfPieces w (start + byteLength p + w) ps

/-- **The byte ranges of the pieces of `splitUnquoted`** (patched `split_unquoted_ranges`, lines
68–88): the `k`-th range `(start, end)` is where the `k`-th piece lies in the UTF-8 bytes of the
string. Each splitting character is the delimiter, so consecutive ranges are separated by its
UTF-8 length. -/
def splitUnquotedRanges (delimiter : Char) (s : String) : List (Nat × Nat) :=
  rangesOfPieces (byteLength (String.singleton delimiter)) 0 (splitUnquoted delimiter s)

/-- **`str::is_char_boundary`** on bytes (`core/src/str/mod.rs` lines 377–400: `true` at 0, from
the length on exactly when `index == len`, otherwise when the byte at `index` is not a
continuation byte `0x80`–`0xBF`, `is_utf8_char_boundary`). -/
def isCharBoundary (l : List U8) (i : Nat) : Bool :=
  i == 0 || match l[i]? with
    | none => i == l.length
    | some b => decide (b.val < 128 ∨ 192 ≤ b.val)

/-- **The text of the byte range `a..b`** of `l` (`&value[a..b]`, for UTF-8 bytes and char
boundaries `a ≤ b`). -/
def sliceText (l : List U8) (a b : Nat) : String := textOf ((l.drop a).take (b - a))

/-! ## `Accept` media types (TR13, TR13a–TR13c) -/

/-- **`str::split_once` with a `char`** (`core/src/str/mod.rs` lines 2005–2009): the text before
and after the first occurrence of `c`, `none` if `c` does not occur. -/
def splitOnceChar (c : Char) (s : String) : Option (String × String) :=
  let cs := s.toList
  (cs.findIdx? (· == c)).map (fun i => (String.ofList (cs.take i), String.ofList (cs.drop (i + 1))))

/-- **An acceptable media-type parameter** (the closure of upstream lines 87–92; patched
`parameter_is_acceptable`, lines 158–163): a parameter without `=` is acceptable (line 89);
otherwise, split at the first `=`, it is acceptable unless the trimmed name (`str::trim`,
`Defs.AuthMetadata.trimUnicodeWhitespace`) is `q` up to ASCII case and the trimmed value is a zero
quality (`qualityIsAcceptable`, line 91). -/
def parameterIsAcceptable (p : String) : Bool :=
  match splitOnceChar '=' p with
  | none => true
  | some (key, weight) =>
    let k := Defs.AuthMetadata.trimUnicodeWhitespace key
    !(k == "q" || k == "Q") ||
      qualityIsAcceptable (utf8Bytes (Defs.AuthMetadata.trimUnicodeWhitespace weight))

/-- **The essence of one `Accept` entry**, if it is kept (the `filter_map` closure of upstream
lines 83–94): the entry is split at `;` outside quotes; the essence is the trimmed first part
(line 85, `Defs.AuthMetadata.trimUnicodeWhitespace`), kept when every further part is an
acceptable parameter (lines 86–93). The essence is not lowercased or checked to be a media type. -/
def essenceOf (entry : String) : Option String :=
  match splitUnquoted ';' entry with
  | [] => none
  | first :: params =>
    if params.all parameterIsAcceptable then some (Defs.AuthMetadata.trimUnicodeWhitespace first)
    else none

/-- **The byte range of the essence within the entry**, if it is kept (patched
`accepted_essence_range`, lines 141–156): from the end of the leading white space of the first
part to that plus the length of the trimmed first part (the first part starts at offset 0). For a
first part of white space only this is the empty range at its end. -/
def essenceRange (entry : String) : Option (Nat × Nat) :=
  match splitUnquoted ';' entry with
  | [] => none
  | first :: params =>
    if params.all parameterIsAcceptable then
      some (byteLength (leadingWhitespace first),
        byteLength (leadingWhitespace first) +
          byteLength (Defs.AuthMetadata.trimUnicodeWhitespace first))
    else none

/-- **The byte ranges of the kept essences of one `Accept` value** (patched
`push_accepted_essences`, lines 125–139): for each entry of the value split at `,` outside quotes,
in order, its essence range shifted by the entry's start. -/
def acceptedRanges (value : String) : List (Nat × Nat) :=
  ((splitUnquotedRanges ',' value).zip (splitUnquoted ',' value)).filterMap
    (fun (r, entry) => (essenceRange entry).map (fun (a, b) => (r.1 + a, r.1 + b)))

/-- **The kept essences of one `Accept` value**, in order (upstream lines 82–94). -/
def acceptedEssences (value : String) : List String :=
  (splitUnquoted ',' value).filterMap essenceOf

/-- **The media types of `accepted_media_types`** for the texts of the `Accept` values, in order
(upstream lines 77–95: `flat_map` over the values of the kept essences of each). -/
def acceptedMediaTypes (values : List String) : List String :=
  values.flatMap acceptedEssences

/-- **The texts of the `Accept` values that `to_str` accepts**, in `get_all` order (upstream lines
78–81: `headers.get_all(ACCEPT).iter().filter_map(|value| value.to_str().ok())`;
`HeaderMap::get_all`, `http-1.6.0/src/header/map.rs` lines 940–948; the name `ACCEPT` is
`accept`, `http-1.6.0/src/header/name.rs` line 167; `HeaderValue::to_str`,
`http-1.6.0/src/header/value.rs` lines 248–261, accepts exactly the values whose every byte passes
`is_valid_ascii`, `Defs.HttpHeader.isValidHeaderByte`). A value with another byte is skipped. -/
def acceptTexts (headers : http.header.map.HeaderMap http.header.value.HeaderValue) :
    List String :=
  headers.entries.filterMap (fun e =>
    if e.1.text.val = utf8Bytes "accept" ∧ e.2.inner.data.val.all isValidHeaderByte = true then
      some (textOf e.2.inner.data.val)
    else none)

/-- **The `Accept` values fit the patched collections** (premise (F) of TR13): (1) the `Vec<&str>`
of the kept essences, 16 bytes per `&str`, stays within `isize::MAX` bytes
(`ExtModel.maxStringBytes`; `prim::essence_slices`, patched lines 219–230, collects it through
`ExtModel.collectVec`); (2) every `Accept` text that `to_str` accepts has fewer than `usize::MAX`
bytes (so the Aeneas `Vec`s of ranges of `split_unquoted_ranges` never reach `usize::MAX`
elements); (3) there are at most `usize::MAX` `Accept` values (the count of `prim::accept_count`,
patched lines 207–209, is a `usize`).

Clause (1) is a premise induced by patch 23, unreachable in practice (human decision TRD12 of
2026-12-10, the precedent of patch 04 `hlen`): it fails only from `2^59`
kept essences (`16 · 2^59 = 2^63 > isize::MAX`), that is, from `2^59` entries across the `Accept`
values; each entry is a whole value or follows a `,` byte, so the values and their `,` bytes
together number at least `2^59` (for instance `2^59` empty values, or one value of `2^59 − 1`
commas, which no `&str` can hold on x86_64: its virtual addresses have at most 57 bits, so a
`&str` has fewer than `2^57` bytes). Upstream (`tower.rs` lines 59–95 at `7caec76`) chains lazy
`split` iterators with `flat_map` and `filter_map` and collects nothing, so it has no such panic;
the panic belongs to the patched copy's collection in `prim::essence_slices`. The patched Rust
panics earlier, every time: before `prim::essence_slices` runs, a `Vec<(usize, usize)>` of TR12a
(of one value's entries, called at patched line 130, or of one entry's parameters, called at
patched line 143) or the `Vec<(usize, usize, usize)>` of TR13a (patched line 135) reaches
`2^58 + 1` elements, and the push that takes it there requests `16 · 2^59` or `24 · 2^59` bytes,
more than `isize::MAX` (`RawVec::grow_amortized`, `alloc/src/raw_vec/mod.rs` lines 524–555, the
doubled capacity at line 544, from a power-of-two capacity): the first for one value of
`2^59 − 1` commas, the last for `2^59` empty values. Clauses (2) and (3) hold for every Rust header
map (a value has at most `isize::MAX` bytes; a map holds fewer than `usize::MAX` values). -/
def AcceptFits (headers : http.header.map.HeaderMap http.header.value.HeaderValue) : Prop :=
  16 * (acceptedMediaTypes (acceptTexts headers)).length ≤ ExtModel.maxStringBytes ∧
    (∀ v ∈ acceptTexts headers, byteLength v < Usize.max) ∧
    (headers.entries.filter (fun e => decide (e.1.text.val = utf8Bytes "accept"))).length ≤
      Usize.max

/-! ## `MCP-Protocol-Version` (TR14) -/

/-- **The value that `HeaderMap::get(name)` returns** for a lowercase name: the first value of the
name (`http-1.6.0/src/header/map.rs` lines 865–870, `HeaderMap::get`, documented at lines 846–848:
"If there are multiple values associated with the key, then the first one is returned"). -/
def firstHeaderValue (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (n : List U8) : Option http.header.value.HeaderValue :=
  (headers.entries.find? (fun e => decide (e.1.text.val = n))).map Prod.snd

/-- **The protocol versions known to the SDK**, `ProtocolVersion::KNOWN_VERSIONS` (`model.rs` lines
204–210, the constants of lines 169–173), oldest first. -/
def knownVersions : List String :=
  ["2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25", "2026-07-28"]

/-- The body text of the response for a header value that is not valid header text (a byte
failing `Defs.HttpHeader.isValidHeaderByte`: not visible ASCII, space or tab; `tower.rs` line 444;
patched line 605). -/
def invalidEncodingBody : String := "Bad Request: Invalid MCP-Protocol-Version header encoding"

/-- The prefix of the body text of the response for an unsupported version (`tower.rs` line 458;
patched `prim::unsupported_version_message`, line 257). -/
def unsupportedVersionPrefix : String := "Bad Request: Unsupported MCP-Protocol-Version: "

/-- **The body text of the rejection of `validate_protocol_version_header`**, `none` if the request
passes (`tower.rs` lines 434–467; patched 594–624): no `MCP-Protocol-Version` header
(`Defs.HttpHeader.protocolVersionKey`) passes (line 438); a first value that `to_str` rejects (a
byte failing `Defs.HttpHeader.isValidHeaderByte`) is rejected with `invalidEncodingBody` (lines
439–449), whatever `allow_unknown`; otherwise the value passes when `allow_unknown` is set or it is
one of `knownVersions` byte for byte (lines 450–453), and is rejected with
`unsupportedVersionPrefix` followed by the value (lines 453–463). -/
def protocolVersionRejection (headers : http.header.map.HeaderMap http.header.value.HeaderValue)
    (allowUnknown : Bool) : Option (List U8) :=
  match firstHeaderValue headers protocolVersionKey with
  | none => none
  | some v =>
    let b := v.inner.data.val
    if !(b.all isValidHeaderByte) then some (utf8Bytes invalidEncodingBody)
    else if allowUnknown || (knownVersions.map utf8Bytes).contains b then none
    else some (utf8Bytes unsupportedVersionPrefix ++ b)

/-- **The head of the `400 Bad Request` responses of TR14**: status 400 (`StatusCode::BAD_REQUEST`,
`http-1.6.0/src/status.rs` line 399), and the defaults of `Response::builder()`
(`http-1.6.0/src/response.rs` lines 226–228) for the rest: `Parts::new`, lines 498–506, takes
`Version::default()`, `HTTP/1.1` (`src/version.rs` lines 55–60), an empty `HeaderMap` and empty
`Extensions`. In particular no `Content-Type` (recorded behaviour TRSR-A9). -/
def badRequestHead : ExtModel.ResponseParts :=
  { status := { code := 400#u16, code_range := by decide }, version := .Http11,
    headers := { entries := [] }, extensions := { map := none } }

/-! ## HTTP status of a JSON-RPC reply (TR19) -/

/-- **The HTTP status code for a JSON-RPC error code** (`tower.rs` lines 797–803; patched
954–960): 400 for `UNSUPPORTED_PROTOCOL_VERSION` (-32022), `MISSING_REQUIRED_CLIENT_CAPABILITY`
(-32021) and `HEADER_MISMATCH` (-32020) (`model.rs` lines 636–639); 400 for `INVALID_PARAMS`
(-32602, line 643) when the request `_meta` was malformed; 404 for `METHOD_NOT_FOUND` (-32601,
line 642); 200 otherwise. -/
def statusOfErrorCode (code : Int) (requestMetaMalformed : Bool) : Nat :=
  if code = -32022 ∨ code = -32021 ∨ code = -32020 then 400
  else if code = -32602 ∧ requestMetaMalformed then 400
  else if code = -32601 then 404
  else 200

end Defs.Tower
