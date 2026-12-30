/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Proofs.Transport.McpHeaders
public import Proofs.Defs.ParamHeaders
public import Proofs.Transport.McpHeaders.ParamHeaders

@[expose] public section

/-!
# Internal spec file for `mcp_headers.rs` (G01–G04; PA01–PA10, PAC1–PAC5)

These are guarantees about private and crate-internal (`pub(crate)`, PA01) functions of
`crates/rmcp/src/transport/common/mcp_headers.rs`, kept out of `formal/specs/`, which holds only the
public API (human decision 2026-11-24; precedent `Proofs.Internal.Transport.Auth.AuthMetadata`).
Index of all guarantees: `formal/specs/README.md`. The first section, G01–G04 (the SEP-2243
header-value encoding): drafted by AI (Claude Code, model `claude-opus-5-5`) on 2026-11-27, revised
in spec cycle rounds 2–5 (2026-11-27 to 2026-11-28); signed off by the human spec owner (Hoang Le
Truong) on 2026-11-28. The second section holds PA01–PA10 with the companions PAC1–PAC5, the
x-mcp-header annotation checks and request helpers of the same file (translation patch 30; signed
off by the spec owner on 2026-12-28, decision PAD18), with its own account of the targets, premises,
exceptions and observations in its section docstring below.

The targets are private functions of `crates/rmcp/src/transport/common/mcp_headers.rs`, made
translatable by translation patch 07 (human decisions GD1–GD3, `formal/docs/DECISIONS.md`): G01
`requires_base64`, G02 `is_tchar`, G03 `encode_header_value`, G04 `decode_header_value` (Rust
source order). One row per theorem below; the theorem is `Theorems.mcp_headers.<Theorem>`, both
for the spec theorems with their companions and for the laws of `Defs.McpHeaders` (statements
about the definitions only, with no Rust call). Linkage `patch-07` for all four. The rows PA01–PA10
and PAC1–PAC5 are the statements of the second section (linkage `patch-30`; PAC5 none, a statement
about the definitions alone), in its order; their keys are the premises of that section.

| ID | Function | Theorem | Guarantee | Assumptions |
|---|---|---|---|---|
| G01 | `requires_base64` | `requires_base64` | never fails; `requiresBase64` | none |
| G02 | `is_tchar` | `is_tchar` | never fails; `isTchar` (RFC 9110 `tchar`) | none |
| G03 | `encode_header_value` | `encode_header_value` | never fails; `encodeHeaderValue` | (E) |
| G03 | same | `encode_header_value_fail` | wrapped value over `isize::MAX` bytes: `panic` | none |
| G03 | same | `encode_header_value_spec_of_length_le` | as the spec | (E') |
| G04 | `decode_header_value` | `decode_header_value` | never fails; `decodeHeaderValue` | (U), (D) |
| G04 | same | `decode_header_value_fail_undef` | non-sentinel, not UTF-8: `undef` | none |
| G04 | same | `decode_header_value_fail` | decode buffer over `isize::MAX`: `panic` | none |
| G04 | same | `decode_header_value_spec_of_isUtf8` | as the spec | (U*), (D') |
| law | G02 | `isTchar_eq_true_iff_isVchar_and_not_isDelimiter` | `tchar` = VCHAR minus the 17 delimiters | none |
| law | G02 | `isTchar_eq_true_iff_mem_tchars` | `tchar` = the 77 listed chars | none |
| law | G02 | `length_tchars`, `nodup_tchars` | the list has 77 distinct chars | none |
| law | G01 | `requiresBase64_utf8Bytes` | on UTF-8: the char-level test of the Rust doc | none |
| law | G01 | `isUtf8_of_requiresBase64_eq_false` | a bare value is ASCII, hence UTF-8 | none |
| law | G01/G04 | `sentinelInner?_eq_none_of_requiresBase64_eq_false` | a bare value is no sentinel for G04 | none |
| law | G01/G04 | `prefix_and_suffix_and_sentinelInner?_eq_none_iff` | G01's sentinel test and G04's disagree only on `=?base64?=` | none |
| law | G04 | `sentinelInner?_eq_some_iff` | G04's sentinel is `=?base64?` ++ inner ++ `?=` | none |
| law | G04 | `decodeHeaderValue_eq_some_iff` | what G04 accepts, and returns | none |
| law | G04 | `decodeHeaderValue_eq_none_iff` | G04 rejects exactly a sentinel with no UTF-8 preimage | none |
| law | G03 | `encodeHeaderValue_eq_self_iff` | unchanged exactly when not wrapped | none |
| law | G03 | `isBareHeaderValue_encodeHeaderValue` | bytes `0x20`–`0x7E`, no SP/HTAB at either end | none |
| law | G03 | `encodeHeaderValue_eq_wrapSentinel_of_requiresBase64_eq_true` | the wrapped form is the sentinel around the Base64 | wrapped |
| law | G03 | `encodeHeaderValue_eq_self_of_requiresBase64_eq_false` | a bare value is sent unchanged | bare |
| law | G03 | `isVisibleAscii_encodeHeaderValue_of_requiresBase64_eq_true` | a wrapped value has only bytes `0x21`–`0x7E` | wrapped |
| law | — | `isFieldValue_of_isBareHeaderValue` | such a value is an RFC 9110 field value | none |
| law | G03/G04 | `decodeHeaderValue_encodeHeaderValue` | round trip on UTF-8 | UTF-8 |
| law | G03 | `encodeHeaderValue_injective` | distinct values give distinct header values | none |
| law | G04 | `decodeHeaderValue_wrapSentinel_b64StdPad` | every wrapped UTF-8 value decodes, also an unneeded wrap (CD1) | UTF-8 |
| law | G03/G04 | `decodeHeaderValue_eq_some_iff_encodeHeaderValue` | G04 accepts exactly the G03 output and two lenient forms (CD1, CD2) | UTF-8 |
| (a) | G03, G04 | `decode_header_value_encode_header_value` | round trip of the translated functions | (E) |
| (b) | G03 | `isBareHeaderValue_encode_header_value` | header safety, bytes `0x20`–`0x7E` form | (E) |
| (b) | G01, G03 | `encode_header_value_eq_wrapSentinel_of_requires_base64_eq_true` | wrapped form: sentinel around the Base64 | (E), wrapped |
| (b) | G01, G03 | `isVisibleAscii_encode_header_value_of_requires_base64_eq_true` | header safety, wrapped form `0x21`–`0x7E` | (E), wrapped |
| (c) | G01, G03 | `encode_header_value_eq_self_iff` | unchanged exactly when `requires_base64` is `false` | (E) |
| (d) | G02 | `is_tchar_eq_true_iff_mem_tchars` | `true` exactly for the 77 chars of `tchars` | none |
| (d) | G02 | `is_tchar_eq_true_iff_isVchar_and_not_isDelimiter` | `true` exactly for VCHAR minus the 17 RFC 9110 delimiters | none |
| (e) | G04 | `decode_header_value_eq_some_iff` | accepts exactly: non-sentinel unchanged, canonical Base64 of UTF-8 | (U), (D) |
| (e) | G04 | `decode_header_value_eq_none_iff` | `None` exactly for a sentinel with no canonical UTF-8 preimage | (U), (D) |
| PA08 | `extract_name` | `extract_name` | `extractName`: `None` without `params`; else the member `name`, `uri` or `taskId` chosen by the exact method (the three tables, `nameKey`), returned as it is when it is a string; `None` for every other method, a missing member and a member that is not a string | (K1), (S1) |
| PA09 | `primitive_to_string` | `primitive_to_string` | `primitiveText`: a string as it is, `true`/`false`, a number as `ExtModel.jsonNumberText` (the model of `Display for Number`), `None` for `null`, arrays and objects | (S2) |
| PA02 | `property_annotations` | `property_annotations` | `annotations`: every property reached from the root through `properties` members alone that has the key `x-mcp-header`, with its path, schema and header, in pre-order (entries in the order of the `Map` model) | (K), (C) |
| PA03 | `collect_property_annotations` | `collect_property_annotations` | the path returned unchanged; `out` extended by `annotationsUnder` of the path and `properties` | (K), (C) |
| PA04 | `param_header_annotations` | `param_header_annotations` | `headerAnnotations`: the (path, header) pairs of exactly the annotations of PA02 whose header is a non-empty string, in the same order | (T), (C) |
| PA10 | `value_at` | `value_at` | `valueAt`: the member lookup of each key in turn, by exact bytes; `None` at the first missing key or value that is not an object | (K) |
| PA01 | `validate_param_header_annotations` | `validate_param_header_annotations` | `validationResult`: the root message, else the off-chain message, else the message of the first failing annotation of PA02 (string, non-empty, token, duplicate up to ASCII case, primitive type), else `Ok(())` | (T), (C), (J), (M) |
| PA05 | `has_off_chain_annotation` | `has_off_chain_annotation` | `offChainInSchema`: the scan of upstream lines 207–218 | (K) |
| PA06 | `schema_map_has_off_chain_annotation` | `schema_map_has_off_chain_annotation` | `offChainInMap`: lines 222–227 | (K) |
| PA07 | `subschema_has_off_chain_annotation` | `subschema_has_off_chain_annotation` | `offChainInValue`: lines 230–238 | (K) |
| PAC1 | PA10 | `value_at_eq_ok_some_of_val_eq_nil` | the empty path gives `Some(arguments)` | none |
| PAC2 | PA10 | `value_at_append` | a path `p ++ q`: the call on `p`, then on `q` from its result, failures included | none |
| PAC3 | PA05 | `has_off_chain_annotation_eq_true_iff_scanReaches` | `true` exactly when the scan reaches, with the chain flag cleared, an object that has the key `x-mcp-header` | (K) |
| PAC4 | PA01 | `validate_param_header_annotations_eq_ok_iff` | `Ok(())` exactly when `ValidAnnotations`: no root key, no off-chain annotation, every annotation a non-empty token string on a primitive type, the lower-cased headers pairwise distinct | as PA01 |
| PAC5 | PA04, PA01 (definitions only) | `headerAnnotations_eq_map_and_nodup_of_validAnnotations` | for a schema that PA01 accepts (`ValidAnnotations`), the pairs of PA04 are every annotation of PA02, in order, each as its path and the bytes of its header as written, and their headers are pairwise distinct up to ASCII case | none beyond `ValidAnnotations` |

Keys. (E) `EncodeFits value.val`: if the value is wrapped, its encoding plus the 11 sentinel
bytes fits in `isize::MAX` bytes (exact, `encode_header_value_fail`); (E') `value.val.length ≤
isize::MAX / 2`, which implies (E); (U) if the value is not a sentinel for G04
(`sentinelInner? value.val = none`), it is UTF-8 (`ExtModel.IsUtf8`, rule (ii)(a); exact,
`decode_header_value_fail_undef`, so this conditional form is the weakest premise under which G04
never fails; the spec owner approved this form of the UTF-8 rule on 2026-11-27); (U*) the value
is UTF-8 (rule (ii)(a); implies (U)); (D)
`DecodeFits value.val`: the decode buffer of a sentinel's inner text fits in `isize::MAX` bytes
(exact, `decode_header_value_fail`); (D') `value.val.length ≤ isize::MAX`, which implies (D).
"wrapped": `requiresBase64 value.val = true`; "bare": `requiresBase64 value.val = false`;
"UTF-8": the bytes are UTF-8 (premise of a law
about the model, not about a Rust value).

What the premises restrict. (U), (U*), (D) and (D') hold for every Rust `&str` (UTF-8, at most
`isize::MAX` bytes), so `decode_header_value_fail_undef` and `decode_header_value_fail` describe
the Lean model only. (E) and (E') are domain restrictions: a Rust `&str` of more than about
`3/4 · isize::MAX` bytes that must be wrapped makes Rust panic too (capacity overflow), as
`encode_header_value_fail` states. G03 needs no UTF-8 premise: a value that is not UTF-8 has a
byte of at least `0x80`, so it is wrapped, and the wrapping branch reads only bytes
(`isUtf8_of_requiresBase64_eq_false`). G01 and G02 have no premise.

**Candidate disagreements** (what the code does, for the human to judge; scratch Rust probe on the
patched copy, 2026-11-27, `cargo test --lib --no-default-features --features request-state,server,
client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,
macros`; each value below is also kernel-checked in `Proofs.Defs.McpHeaders`):
- CD1 (non-canonical wrapping accepted; decode not injective): G04 decodes the Base64 form of
  every UTF-8 value, also one that G03 sends bare: `decode_header_value("=?base64?dXMtd2VzdDE=?=")
  = Some("us-west1")` and `decode_header_value("us-west1") = Some("us-west1")`;
  `decode_header_value("=?base64??=") = Some("")`. A server therefore accepts two header values
  for the same body value. An intermediary that routes or filters on the raw `Mcp-Name` /
  `Mcp-Param-*` value without decoding sees a different string from the one the server
  validates (the concern the doc of `header_str`, upstream lines 396–399, raises for
  duplicates). SEP-2243 does not say whether a sender may wrap a value that needs no wrapping,
  nor whether a receiver must accept it. Spec owner (2026-11-27): recorded as low-severity
  upstream candidate "H17", together with CD2, which also makes G04 not injective
  (`decode_header_value("a\tb") = decode_header_value("=?base64?YQli?=") = Some("a\tb")`;
  `decode_header_value("=?base64?=") = decode_header_value("=?base64?PT9iYXNlNjQ/PQ==?=") =
  Some("=?base64?=")`; kernel-checked). Making G04 the exact inverse of G03 needs both: reject a
  sentinel whose decoded value has `requires_base64 = false` (CD1), and reject a non-sentinel
  value with `requires_base64 = true` (CD2); and the two together suffice: for a UTF-8 header
  value `s`, the fixed decoder gives `Some(y)` exactly when `s = encode_header_value(y)`, for
  UTF-8 `y` (a Rust `String`). This follows from `decodeHeaderValue_eq_some_iff`,
  `sentinelInner?_eq_some_iff`,
  `sentinelInner?_eq_none_of_requiresBase64_eq_false` and the two G03 forms
  `encodeHeaderValue_eq_wrapSentinel_of_requiresBase64_eq_true` and
  `encodeHeaderValue_eq_self_of_requiresBase64_eq_false`; a Rust probe on the patched copy agreed
  on all strings of up to 6 characters over SP, HTAB, `a`, `=`, `?`, `é`, DEL and LF, on their
  encodings and on their unneeded Base64 wraps; each rejection alone leaves CD1 or CD2 witnesses.
  `requires_base64` is compiled only with feature
  `client-side-sse` (upstream line 61) and `decode_header_value` with `server-side-http` (line
  255), so such a fix would also have to compile `requires_base64` for the server. The
  statements stay exact (they describe the code).
- CD2 (bare values the encoder would wrap are accepted): G04 returns every non-sentinel value
  unchanged, also one that G01 says must be wrapped: `decode_header_value("a\tb") =
  Some("a\tb")` (interior HTAB passes `HeaderValue::to_str`, `http-1.5.0/src/header/value.rs`
  lines 243–256, which applies `is_visible_ascii`, lines 558–560, to every byte at line 249; and
  RFC 9110 §5.5 allows it), and `decode_header_value("=?base64?=") =
  Some("=?base64?=")` (G01 wraps it: the encoder's sentinel test lets prefix and suffix
  overlap, line 76; the decoder's does not, lines 259–260). The G03 encodings of these values
  decode to the same results, so G04 is not injective (part of "H17", see CD1). Values with
  control bytes other than HTAB, non-ASCII bytes or leading/trailing SP/HTAB cannot reach G04
  through `header_str` (`to_str` rejects the first two); leading/trailing SP/HTAB are stripped
  by hyper's HTTP/1 parser (`httparse-1.10.1/src/lib.rs` lines 1173–1195 skip leading
  whitespace, lines 1228–1239 trim trailing whitespace), which was checked; HTTP/2 (`h2`) and
  other server stacks were not checked. Spec owner (2026-11-27): note only. The round trip is
  not affected (`decodeHeaderValue_encodeHeaderValue`: no value decodes differently from how
  it was encoded).
- CD3 (stricter than RFC 9110, not a defect of the round trip): G01 wraps a value with an
  interior HTAB (`encode_header_value("a\tb") = "=?base64?YQli?="`) or `obs-text` bytes
  (`0x80`–`0xFF`, every non-ASCII char), both allowed in a field value by RFC 9110 §5.5;
  this matches the rmcp doc (upstream lines 58–60, "control/non-ASCII characters"). Spec owner
  (2026-11-27): intended; it matches the SEP-2243 sender rule (wrap leading/trailing SP/HTAB,
  non-ASCII, control `0x00`–`0x1F`/`0x7F`, and plain values matching the sentinel pattern).
- CD4 (sentinel form): the sentinel is case-sensitive and is not an RFC 2047 encoded word
  (`=?charset?B?text?=`): `decode_header_value("=?BASE64?dXM=?=")` returns the value unchanged,
  and an RFC 2047 word such as `=?utf-8?B?w6k=?=` is a bare value. Unpadded Base64
  (`=?base64?dXM?=`), the URL-safe alphabet (`=?base64?-_8=?=`) and non-zero trailing bits
  (`=?base64?Zh==?=`) give `None` (strict `BASE64_STANDARD`, `RequireCanonical`). Spec owner
  (2026-11-27): intended; SEP-2243 markers are lowercase and case-sensitive. SEP-2243 does not
  specify the Base64 alphabet or padding; the code uses the standard alphabet, padded.
- CD5 (error text): a sentinel whose Base64 is valid but whose bytes are not UTF-8
  (`=?base64?/w==?=`) gives `None`, which `validate_request_headers` reports as "… is not valid
  Base64" (upstream lines 347–348, 380–381); the doc of G04 (line 254) says "invalid
  Base64/UTF-8". The caller maps the error to JSON-RPC `-32020` with HTTP 400 (doc, upstream
  lines 320–321): `validate_standard_headers` (`transport/streamable_http_server/tower.rs`,
  upstream lines 1055–1056) returns `header_mismatch_jsonrpc_response(request_id, reason)`
  (`tower.rs` lines 968–979; error built at line 972 with `ErrorData::header_mismatch`,
  upstream `model.rs` lines 688–690 (patched 690–692), code `ErrorCode::HEADER_MISMATCH` =
  `-32020` at upstream `model.rs` line 639 (patched 641); HTTP 400 set at `tower.rs` line 975;
  `tower.rs` lines are the same in both copies), the code of the SEP-2243 spec page. SEP-2243
  does not specify non-UTF-8 payloads.
  Spec owner (2026-11-27): note only.
- CD6 (empty value): `encode_header_value("") = ""` (G01, lines 63–65): an empty header value,
  which RFC 9110 allows (`*field-content`) but some intermediaries drop; the server would then
  report a missing header. SEP-2243 does not specify empty values. Spec owner (2026-11-27): note
  only.
- CD7 (list delimiters travel bare): `,` and `"` are printable ASCII, so G01 does not wrap them:
  `requires_base64("a, b") = false` and `encode_header_value("a, b") = "a, b"` (kernel-checked).
  Under RFC 9110 §5.3 a recipient or proxy may combine duplicate field lines into one value
  joined by `, `, and a merged duplicate pair cannot be told apart from a single bare value that
  contains `, `. `header_str` rejects a duplicated field (upstream lines 394–413) but cannot see
  one an intermediary already merged. Spec owner (2026-11-27): low-severity upstream candidate
  "H18".
No value `v` was found with `decode(encode v) ≠ Some(v)`: the round trip holds for every UTF-8
string (`decode_header_value_encode_header_value`).

**Translated configuration** (the statements are about it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features of Phase 2 (plan Section 15), `overflow-checks=true`,
`debug-assertions=true`, through translation patch 07. "upstream" line numbers refer to
`mcp_headers.rs` at `7caec76`; "patched" to the copy with patches 01–07 (blob `a8f6185`).
Other rmcp files are cited the same way: `model.rs` as "upstream lines … (patched …)", since the
patches shift its lines; the cited `tower.rs` lines are the same in both copies (patch 02 only
appends tests after line 2613), so they are given once.

**Definitions used:** `Defs.McpHeaders` (`proofs/Proofs/Defs/McpHeaders.lean`) and
`Defs.utf8Bytes`. External models: section "`mcp_headers.rs` header-value encoding" of
`trusted/Rmcp/FunsExternal.lean` (`ExtModel.b64StdPad`, `ExtModel.b64StdPadDecode`,
`ExtModel.b64StdDecodedLenEstimate`, the byte-level `prim` models) and the string models
(`str::to_owned`, `String::from_utf8`, `ExtModel.strOfBytes?`, `ExtModel.IsUtf8`). Laws of the
models used by the proofs: `Proofs.External.Base64Std`.

Each statement is restated as a theorem proved by the theorem of the same name (with `_spec`
for the spec theorems) in `Proofs/Transport/McpHeaders.lean` (namespaces
`rmcp.transport.common.mcp_headers` and, for the laws, `Defs.McpHeaders`), and followed by the
assumptions its proof depends on, checked by `#print axioms` under `#guard_msgs`. The statement
text is the signed-off text, with one difference of form: the translated functions are written
with their full names `rmcp.transport.common.mcp_headers.…` (inside
`theorem Theorems.mcp_headers.…` a short name would resolve to the restated theorem of that
name), and some long lines are wrapped differently; each restated type was checked equal, as a
kernel term, to the signed-off one.
-/

open Aeneas Aeneas.Std Result
open rmcp
open Defs (utf8Bytes)
open Defs.McpHeaders

/-! ## G01–G04 (upstream lines 62–268, patched 62–261), in Rust source order -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::requires_base64`** (G01; upstream
lines 62–77, patched 62–76)

Never fails, on every `Str` (all checks read bytes; the control/non-ASCII test is the byte-level
model, equal to Rust's char-level test on UTF-8, law `requiresBase64_utf8Bytes`). `true` exactly
when the value is non-empty and its first or last byte is SP or HTAB (lines 66–69), or some byte
is outside `0x20`–`0x7E` (lines 70–75), or it starts with `=?base64?` and ends with `?=` (line 76,
possibly overlapping) (`Defs.McpHeaders.requiresBase64`; the empty value gives `false`, lines
63–65). No premise. -/
theorem Theorems.mcp_headers.requires_base64 (value : Str) :
    rmcp.transport.common.mcp_headers.requires_base64 value ⦃ (result : Bool) =>
      result = requiresBase64 value.val ⦄ :=
  @rmcp.transport.common.mcp_headers.requires_base64_spec value

/--
info: 'Theorems.mcp_headers.requires_base64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.requires_base64

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::is_tchar`** (G02; upstream lines
81–100, patched 80–98)

Never fails. `true` exactly for an RFC 9110 §5.6.2 token character: an ASCII letter or digit
(`is_ascii_alphanumeric`, line 82) or one of `` !#$%&'*+-.^_`|~ `` (lines 83–99; patched 82–97, the
quote compared as `char::from(b'\'')`) (`Defs.McpHeaders.isTchar`). No premise. -/
theorem Theorems.mcp_headers.is_tchar (c : Char) :
    rmcp.transport.common.mcp_headers.is_tchar c ⦃ (result : Bool) =>
      result = isTchar c ⦄ :=
  @rmcp.transport.common.mcp_headers.is_tchar_spec c

/--
info: 'Theorems.mcp_headers.is_tchar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.is_tchar

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::encode_header_value`** (G03;
upstream lines 242–252, patched 240–246)

Never fails under (E). The bytes of the result are `Defs.McpHeaders.encodeHeaderValue value.val`:
if `requires_base64(value)` (line 244), `=?base64?` ++ the padded standard Base64 encoding of the
bytes of `value` ++ `?=` (lines 245–248); otherwise the bytes of `value` (`value.to_owned()`,
line 250). Premise (E) `EncodeFits value.val`: a wrapped value fits in `isize::MAX` bytes;
exact (`encode_header_value_fail`). No UTF-8 premise: a value that is not UTF-8 is wrapped
(`Defs.McpHeaders.isUtf8_of_requiresBase64_eq_false`), and the wrapping branch reads only bytes;
for such a value the result is the wrapped Base64 of its bytes. -/
theorem Theorems.mcp_headers.encode_header_value (value : Str)
    (h_fits : EncodeFits value.val) :
    rmcp.transport.common.mcp_headers.encode_header_value value ⦃ (result : String) =>
      utf8Bytes result = encodeHeaderValue value.val ⦄ :=
  @rmcp.transport.common.mcp_headers.encode_header_value_spec value h_fits

/--
info: 'Theorems.mcp_headers.encode_header_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.encode_header_value

/-- G03 without (E): a value that must be wrapped and whose wrapped form exceeds `isize::MAX`
bytes makes the call panic (in `base64_encode` if the Base64 text alone is too long, otherwise in
`wrap_sentinel`; Rust panics there too, "capacity overflow"). -/
theorem Theorems.mcp_headers.encode_header_value_fail (value : Str)
    (h_req : requiresBase64 value.val = true)
    (h_len : ExtModel.maxStringBytes < (value.val.length + 2) / 3 * 4 + 11) :
    rmcp.transport.common.mcp_headers.encode_header_value value = fail Error.panic :=
  @rmcp.transport.common.mcp_headers.encode_header_value_fail value h_req h_len

/--
info: 'Theorems.mcp_headers.encode_header_value_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.encode_header_value_fail

/-- G03 for a value of at most `isize::MAX / 2` bytes (E'), which implies (E)
(`Proofs.External.Base64Std.add_two_div_three_mul_four_add_eleven_le`). -/
theorem Theorems.mcp_headers.encode_header_value_spec_of_length_le (value : Str)
    (h_len : value.val.length ≤ ExtModel.maxStringBytes / 2) :
    rmcp.transport.common.mcp_headers.encode_header_value value ⦃ (result : String) =>
      utf8Bytes result = encodeHeaderValue value.val ⦄ :=
  @rmcp.transport.common.mcp_headers.encode_header_value_spec_of_length_le value h_len

/--
info: 'Theorems.mcp_headers.encode_header_value_spec_of_length_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.encode_header_value_spec_of_length_le

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::decode_header_value`** (G04;
upstream lines 256–268, patched 250–261)

Never fails under (U) and (D). `result.map utf8Bytes = Defs.McpHeaders.decodeHeaderValue value.val`
(the bytes determine the `String`): if `value` is `=?base64?` ++ `inner` ++ `?=` (lines 258–261),
`Some` of the string whose bytes `inner` encodes in strict padded standard Base64 (line 263),
`None` if `inner` is not such an encoding (`.ok()?`, line 263) or the decoded bytes are not UTF-8
(`String::from_utf8(bytes).ok()`, line 264); otherwise `Some(value.to_owned())` (line 266).
Premises: (U) a value that is no sentinel is UTF-8 (rule (ii)(a); a sentinel needs none, its
path reads only bytes). (U) is the exact, weakest form of the UTF-8 premise:
`decode_header_value_fail_undef` shows that without it the model fails. The spec owner approved
this conditional form of the UTF-8 rule on 2026-11-27. (D)
`DecodeFits value.val` (exact, `decode_header_value_fail`). -/
theorem Theorems.mcp_headers.decode_header_value (value : Str)
    (h_utf8 : sentinelInner? value.val = none → ExtModel.IsUtf8 value.val)
    (h_fits : DecodeFits value.val) :
    rmcp.transport.common.mcp_headers.decode_header_value value ⦃ (result : Option String) =>
      result.map utf8Bytes = decodeHeaderValue value.val ⦄ :=
  @rmcp.transport.common.mcp_headers.decode_header_value_spec value h_utf8 h_fits

/--
info: 'Theorems.mcp_headers.decode_header_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.decode_header_value

/-- G04 without (U): a value that is no sentinel and not UTF-8 (no Rust `&str`) reaches the
`fail undef` of the `str::to_owned` model. -/
theorem Theorems.mcp_headers.decode_header_value_fail_undef (value : Str)
    (h_sentinel : sentinelInner? value.val = none)
    (h_utf8 : ¬ ExtModel.IsUtf8 value.val) :
    rmcp.transport.common.mcp_headers.decode_header_value value = fail Error.undef :=
  @rmcp.transport.common.mcp_headers.decode_header_value_fail_undef value h_sentinel h_utf8

/--
info: 'Theorems.mcp_headers.decode_header_value_fail_undef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.decode_header_value_fail_undef

/-- G04 without (D): for a sentinel whose decode buffer exceeds `isize::MAX` bytes, the model of
`BASE64_STANDARD.decode` panics before reading (`vec![0; estimate]`, "capacity overflow"). No
Rust `&str` is that long (it would need more than `4/3 · isize::MAX` bytes), so this describes
the Lean model only. -/
theorem Theorems.mcp_headers.decode_header_value_fail (value : Str) (inner : List U8)
    (h_sentinel : sentinelInner? value.val = some inner)
    (h_len : ExtModel.maxStringBytes < ExtModel.b64StdDecodedLenEstimate inner.length) :
    rmcp.transport.common.mcp_headers.decode_header_value value = fail Error.panic :=
  @rmcp.transport.common.mcp_headers.decode_header_value_fail value inner h_sentinel h_len

/--
info: 'Theorems.mcp_headers.decode_header_value_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.decode_header_value_fail

/-- G04 under the invariants of every Rust `&str`: UTF-8 (U*, implies (U)) and at most
`isize::MAX` bytes (D', implies (D) by
`Proofs.External.Base64Std.b64StdDecodedLenEstimate_le_of_le`, the inner text being shorter). -/
theorem Theorems.mcp_headers.decode_header_value_spec_of_isUtf8 (value : Str)
    (h_utf8 : ExtModel.IsUtf8 value.val)
    (h_len : value.val.length ≤ ExtModel.maxStringBytes) :
    rmcp.transport.common.mcp_headers.decode_header_value value ⦃ (result : Option String) =>
      result.map utf8Bytes = decodeHeaderValue value.val ⦄ :=
  @rmcp.transport.common.mcp_headers.decode_header_value_spec_of_isUtf8 value h_utf8 h_len

/--
info: 'Theorems.mcp_headers.decode_header_value_spec_of_isUtf8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.decode_header_value_spec_of_isUtf8

/-! ## Laws of `Defs.McpHeaders` -/

/-- **`tchar` is VCHAR except the delimiters** (RFC 9110 §5.6.2: "any VCHAR, except
delimiters"): the ABNF list and the prose of the RFC agree. In particular every token character
is visible ASCII (`0x21`–`0x7E`): no SP, no control, nothing non-ASCII. -/
theorem Theorems.mcp_headers.isTchar_eq_true_iff_isVchar_and_not_isDelimiter (c : Char) :
    isTchar c = true ↔ isVchar c = true ∧ isDelimiter c = false :=
  @Defs.McpHeaders.isTchar_eq_true_iff_isVchar_and_not_isDelimiter c

/--
info: 'Theorems.mcp_headers.isTchar_eq_true_iff_isVchar_and_not_isDelimiter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.isTchar_eq_true_iff_isVchar_and_not_isDelimiter

/-- **The token characters are the 77 chars of `tchars`.** -/
theorem Theorems.mcp_headers.isTchar_eq_true_iff_mem_tchars
    (c : Char) : isTchar c = true ↔ c ∈ tchars :=
  @Defs.McpHeaders.isTchar_eq_true_iff_mem_tchars c

/--
info: 'Theorems.mcp_headers.isTchar_eq_true_iff_mem_tchars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.isTchar_eq_true_iff_mem_tchars

/-- `tchars` has 77 elements (94 VCHAR minus 17 delimiters). -/
theorem Theorems.mcp_headers.length_tchars : tchars.length = 77 :=
  Defs.McpHeaders.length_tchars

/--
info: 'Theorems.mcp_headers.length_tchars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.length_tchars

/-- `tchars` has no repetition, so it lists 77 distinct characters. -/
theorem Theorems.mcp_headers.nodup_tchars : tchars.Nodup :=
  Defs.McpHeaders.nodup_tchars

/--
info: 'Theorems.mcp_headers.nodup_tchars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.nodup_tchars

/-- **G01 at the char level, on UTF-8** (the reading of the Rust doc, upstream lines 58–60 and
the code of lines 63–76): for the bytes of a string `v`, wrapping is required exactly when the
first or the last char is SP or HTAB, or some char has a code point below `0x20` or above
`0x7E` (`(c as u32) < 0x20 || (c as u32) > 0x7E`, lines 70–75), or `v` starts with `=?base64?`
and ends with `?=`. (The first byte of a UTF-8 string is SP or HTAB exactly when its first char
is, and likewise for the last; `Proofs.External.Base64Std.any_isControlOrNonAsciiByte_utf8` for
the middle test.) -/
theorem Theorems.mcp_headers.requiresBase64_utf8Bytes (v : String) :
    requiresBase64 (utf8Bytes v) =
      (v.toList.head?.any (fun c => decide (c = ' ' ∨ c = '\t')) ||
        v.toList.getLast?.any (fun c => decide (c = ' ' ∨ c = '\t')) ||
        v.toList.any (fun c => decide (c.toNat < 0x20 ∨ 0x7E < c.toNat)) ||
        (decide ("=?base64?".toList <+: v.toList) && decide ("?=".toList <:+ v.toList))) :=
  @Defs.McpHeaders.requiresBase64_utf8Bytes v

/--
info: 'Theorems.mcp_headers.requiresBase64_utf8Bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.requiresBase64_utf8Bytes

/-- **A value that is not wrapped is UTF-8**: its bytes are printable ASCII. So G03 never reaches
the `fail undef` of the `str::to_owned` model, and needs no UTF-8 premise. -/
theorem Theorems.mcp_headers.isUtf8_of_requiresBase64_eq_false
    (s : List U8) (h : requiresBase64 s = false) :
    ExtModel.IsUtf8 s :=
  @Defs.McpHeaders.isUtf8_of_requiresBase64_eq_false s h

/--
info: 'Theorems.mcp_headers.isUtf8_of_requiresBase64_eq_false' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.isUtf8_of_requiresBase64_eq_false

/-- **A value that is not wrapped is no sentinel for G04**: G01's sentinel test (prefix and
suffix, line 76) is implied by G04's (prefix, then suffix of the rest, lines 259–260). This is
why the round trip has no gap. -/
theorem Theorems.mcp_headers.sentinelInner?_eq_none_of_requiresBase64_eq_false (s : List U8)
    (h : requiresBase64 s = false) : sentinelInner? s = none :=
  @Defs.McpHeaders.sentinelInner?_eq_none_of_requiresBase64_eq_false s h

/--
info: 'Theorems.mcp_headers.sentinelInner?_eq_none_of_requiresBase64_eq_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.sentinelInner?_eq_none_of_requiresBase64_eq_false

/-- **G01's sentinel-shape test and G04's sentinel test disagree only on `=?base64?=`**: a value
that starts with `=?base64?` and ends with `?=` (G01, line 76; the fourth disjunct of
`requiresBase64`) and yet is no sentinel for G04 (lines 258–261: the suffix is looked for after
the prefix) is exactly the 10-byte `=?base64?=`, where prefix and suffix overlap in one `=`.
Every other value passing G01's test is `=?base64?` ++ `inner` ++ `?=` (CD2). -/
theorem Theorems.mcp_headers.prefix_and_suffix_and_sentinelInner?_eq_none_iff (s : List U8) :
    base64Prefix <+: s ∧ base64Suffix <:+ s ∧ sentinelInner? s = none ↔
      s = utf8Bytes "=?base64?=" :=
  @Defs.McpHeaders.prefix_and_suffix_and_sentinelInner?_eq_none_iff s

/--
info: 'Theorems.mcp_headers.prefix_and_suffix_and_sentinelInner?_eq_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.prefix_and_suffix_and_sentinelInner?_eq_none_iff

/-- **G04's sentinel**: `sentinelInner? s = some inner` exactly when `s` is `=?base64?` ++
`inner` ++ `?=` (`strip_prefix` then `strip_suffix`, upstream lines 258–261). -/
theorem Theorems.mcp_headers.sentinelInner?_eq_some_iff (s inner : List U8) :
    sentinelInner? s = some inner ↔ s = wrapSentinel inner :=
  @Defs.McpHeaders.sentinelInner?_eq_some_iff s inner

/--
info: 'Theorems.mcp_headers.sentinelInner?_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.sentinelInner?_eq_some_iff

/-- **What G04 accepts** (property (e), on the model): `decodeHeaderValue s = some y` exactly when
`s` is no sentinel and `y = s` (returned unchanged, upstream line 266, patched lines 257 and
259), or `s` is the sentinel around the canonical padded standard Base64 encoding of `y` and `y`
is UTF-8
(`Proofs.External.Base64Std.b64StdPadDecode_eq_some_iff`: the strict decoder accepts exactly the
outputs of the encoder). -/
theorem Theorems.mcp_headers.decodeHeaderValue_eq_some_iff (s y : List U8) :
    decodeHeaderValue s = some y ↔
      (sentinelInner? s = none ∧ y = s) ∨
        (s = wrapSentinel (ExtModel.b64StdPad y) ∧ ExtModel.IsUtf8 y) :=
  @Defs.McpHeaders.decodeHeaderValue_eq_some_iff s y

/--
info: 'Theorems.mcp_headers.decodeHeaderValue_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.decodeHeaderValue_eq_some_iff

/-- **What G04 rejects**: `none` exactly for a sentinel whose inner text is the padded standard
Base64 encoding of no UTF-8 byte string (invalid Base64, non-canonical padding or trailing bits,
or decoded bytes that are not UTF-8; "Returns `None` if the sentinel wraps invalid
Base64/UTF-8", line 254). -/
theorem Theorems.mcp_headers.decodeHeaderValue_eq_none_iff (s : List U8) :
    decodeHeaderValue s = none ↔
      ∃ inner, s = wrapSentinel inner ∧
        ∀ y, ExtModel.IsUtf8 y → ExtModel.b64StdPad y ≠ inner :=
  @Defs.McpHeaders.decodeHeaderValue_eq_none_iff s

/--
info: 'Theorems.mcp_headers.decodeHeaderValue_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.decodeHeaderValue_eq_none_iff

/-- **G03 leaves a value unchanged exactly when it does not wrap it** (property (c), on the
model; the wrapped form is longer than the value: `4 ⌈n / 3⌉ + 11 > n`). -/
theorem Theorems.mcp_headers.encodeHeaderValue_eq_self_iff (s : List U8) :
    encodeHeaderValue s = s ↔ requiresBase64 s = false :=
  @Defs.McpHeaders.encodeHeaderValue_eq_self_iff s

/--
info: 'Theorems.mcp_headers.encodeHeaderValue_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.encodeHeaderValue_eq_self_iff

/-- **Header safety, `0x20`–`0x7E` form** (property (b), on the model): every byte of the encoded
value is printable ASCII and it neither starts nor ends with SP or HTAB. So it contains no CR,
LF, NUL or other control byte (no header injection, no response splitting) and no `obs-text`. -/
theorem Theorems.mcp_headers.isBareHeaderValue_encodeHeaderValue (s : List U8) :
    IsBareHeaderValue (encodeHeaderValue s) :=
  @Defs.McpHeaders.isBareHeaderValue_encodeHeaderValue s

/--
info: 'Theorems.mcp_headers.isBareHeaderValue_encodeHeaderValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.isBareHeaderValue_encodeHeaderValue

/-- **The wrapped form** (G03, upstream lines 244–248): a value that must be wrapped is sent as
`=?base64?` ++ the padded standard Base64 of its bytes ++ `?=`. -/
theorem Theorems.mcp_headers.encodeHeaderValue_eq_wrapSentinel_of_requiresBase64_eq_true
    (s : List U8)
    (h : requiresBase64 s = true) :
    encodeHeaderValue s = wrapSentinel (ExtModel.b64StdPad s) :=
  @Defs.McpHeaders.encodeHeaderValue_eq_wrapSentinel_of_requiresBase64_eq_true s h

/--
info: 'Theorems.mcp_headers.encodeHeaderValue_eq_wrapSentinel_of_requiresBase64_eq_true' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.encodeHeaderValue_eq_wrapSentinel_of_requiresBase64_eq_true

/-- **The bare form** (G03, upstream line 250): a value that need not be wrapped is sent
unchanged. -/
theorem Theorems.mcp_headers.encodeHeaderValue_eq_self_of_requiresBase64_eq_false (s : List U8)
    (h : requiresBase64 s = false) : encodeHeaderValue s = s :=
  @Defs.McpHeaders.encodeHeaderValue_eq_self_of_requiresBase64_eq_false s h

/--
info: 'Theorems.mcp_headers.encodeHeaderValue_eq_self_of_requiresBase64_eq_false' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.encodeHeaderValue_eq_self_of_requiresBase64_eq_false

/-- **Header safety, wrapped form** (property (b)): a wrapped value is `=?base64?`, the padded
Base64 symbols and `?=`, all visible ASCII `0x21`–`0x7E` (no SP either;
`Proofs.External.Base64Std.visible_of_mem_b64StdPad`). -/
theorem Theorems.mcp_headers.isVisibleAscii_encodeHeaderValue_of_requiresBase64_eq_true
    (s : List U8)
    (h : requiresBase64 s = true) : IsVisibleAscii (encodeHeaderValue s) :=
  @Defs.McpHeaders.isVisibleAscii_encodeHeaderValue_of_requiresBase64_eq_true s h

/--
info: 'Theorems.mcp_headers.isVisibleAscii_encodeHeaderValue_of_requiresBase64_eq_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.isVisibleAscii_encodeHeaderValue_of_requiresBase64_eq_true

/-- **A bare header value is an RFC 9110 field value** (§5.5). -/
theorem Theorems.mcp_headers.isFieldValue_of_isBareHeaderValue
    (s : List U8) (h : IsBareHeaderValue s) :
    IsFieldValue s :=
  @Defs.McpHeaders.isFieldValue_of_isBareHeaderValue s h

/--
info: 'Theorems.mcp_headers.isFieldValue_of_isBareHeaderValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.isFieldValue_of_isBareHeaderValue

/-- **Round trip on the model** (property (a)): decoding the encoding of UTF-8 bytes gives them
back. A bare value is no sentinel (`sentinelInner?_eq_none_of_requiresBase64_eq_false`); a
wrapped one decodes by the Base64 round trip
(`Proofs.External.Base64Std.b64StdPadDecode_b64StdPad`) and is UTF-8 by premise. -/
theorem Theorems.mcp_headers.decodeHeaderValue_encodeHeaderValue
    (s : List U8) (h : ExtModel.IsUtf8 s) :
    decodeHeaderValue (encodeHeaderValue s) = some s :=
  @Defs.McpHeaders.decodeHeaderValue_encodeHeaderValue s h

/--
info: 'Theorems.mcp_headers.decodeHeaderValue_encodeHeaderValue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.decodeHeaderValue_encodeHeaderValue

/-- **G03 is injective** on all byte strings: distinct values give distinct header values (a
bare value is never of the wrapped form, which is a sentinel shape; two wrapped forms are equal
only for equal Base64, hence equal values). -/
theorem Theorems.mcp_headers.encodeHeaderValue_injective : Function.Injective encodeHeaderValue :=
  Defs.McpHeaders.encodeHeaderValue_injective

/--
info: 'Theorems.mcp_headers.encodeHeaderValue_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.encodeHeaderValue_injective

/-- **Every wrapped UTF-8 value decodes, whether or not G03 would wrap it** (CD1): for a value
that G03 sends bare (`requiresBase64 s = false`), both `s` and this sentinel decode to `s`. -/
theorem Theorems.mcp_headers.decodeHeaderValue_wrapSentinel_b64StdPad
    (s : List U8) (h : ExtModel.IsUtf8 s) :
    decodeHeaderValue (wrapSentinel (ExtModel.b64StdPad s)) = some s :=
  @Defs.McpHeaders.decodeHeaderValue_wrapSentinel_b64StdPad s h

/--
info: 'Theorems.mcp_headers.decodeHeaderValue_wrapSentinel_b64StdPad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.decodeHeaderValue_wrapSentinel_b64StdPad

/-- **G04 against G03** (CD1, CD2): for a header value `s` that is UTF-8 (every value
`header_str` passes on), `decodeHeaderValue s = some y` exactly when `y` is UTF-8 and either `s`
is G03's encoding of `y`, or `s` is a form G03 never sends for `y`: the sentinel around the
Base64 of a `y` that G03 sends bare (CD1), or `y` itself, bare, although G03 wraps it, provided
`y` is no sentinel for G04 (CD2). -/
theorem Theorems.mcp_headers.decodeHeaderValue_eq_some_iff_encodeHeaderValue (s y : List U8)
    (hs : ExtModel.IsUtf8 s) :
    decodeHeaderValue s = some y ↔
      ExtModel.IsUtf8 y ∧
        (s = encodeHeaderValue y ∨
          (requiresBase64 y = false ∧ s = wrapSentinel (ExtModel.b64StdPad y)) ∨
          (requiresBase64 y = true ∧ sentinelInner? s = none ∧ s = y)) :=
  @Defs.McpHeaders.decodeHeaderValue_eq_some_iff_encodeHeaderValue s y hs

/--
info: 'Theorems.mcp_headers.decodeHeaderValue_eq_some_iff_encodeHeaderValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.decodeHeaderValue_eq_some_iff_encodeHeaderValue

/-! ## Compositions -/

/-- **(a) Round trip** (G03 then G04): for the bytes of any string `v` meeting (E),
`encode_header_value` succeeds, its result is a valid `&str`, and `decode_header_value` of any
`Str` holding the result's bytes returns `Some(v)`. So no value decodes differently from how it
was encoded, and every encoded value is accepted by the decoder. About the translated
`encode_header_value` and `decode_header_value`; premises: `value` holds the bytes of `v`, and
(E). -/
theorem Theorems.mcp_headers.decode_header_value_encode_header_value (value : Str) (v : String)
    (h_value : value.val = utf8Bytes v) (h_fits : EncodeFits value.val) :
    rmcp.transport.common.mcp_headers.encode_header_value value ⦃ (encoded : String) =>
      (∃ s : Str, s.val = utf8Bytes encoded) ∧
      ∀ s : Str, s.val = utf8Bytes encoded →
        rmcp.transport.common.mcp_headers.decode_header_value s ⦃ (result : Option String) =>
          result = some v ⦄ ⦄ :=
  @rmcp.transport.common.mcp_headers.decode_header_value_encode_header_value value v h_value h_fits

/--
info: 'Theorems.mcp_headers.decode_header_value_encode_header_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.decode_header_value_encode_header_value

/-- **(b) Header safety, `0x20`–`0x7E` form**: under (E), every byte of the result of
`encode_header_value` is printable ASCII (`0x20`–`0x7E`) and the result neither starts nor ends
with SP or HTAB (`IsBareHeaderValue`); hence it is an RFC 9110 §5.5 field value
(`IsFieldValue`) with no CR, LF, NUL or other control byte: no header injection, and
`HeaderValue::from_str` in `standard_request_headers` (upstream lines 287–294) accepts it. For
every `Str`, UTF-8 or not. The second conjunct follows from the first
(`isFieldValue_of_isBareHeaderValue`); it is kept so that the statement names the RFC 9110
property. About the translated `encode_header_value`; premise (E). -/
theorem Theorems.mcp_headers.isBareHeaderValue_encode_header_value (value : Str)
    (h_fits : EncodeFits value.val) :
    rmcp.transport.common.mcp_headers.encode_header_value value ⦃ (result : String) =>
      IsBareHeaderValue (utf8Bytes result) ∧ IsFieldValue (utf8Bytes result) ⦄ :=
  @rmcp.transport.common.mcp_headers.isBareHeaderValue_encode_header_value value h_fits

/--
info: 'Theorems.mcp_headers.isBareHeaderValue_encode_header_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.isBareHeaderValue_encode_header_value

/-- **(b) The wrapped form**: when `requires_base64(value)` is `true`, under (E) the result of
`encode_header_value(value)` is `=?base64?` ++ the padded standard Base64 of the bytes of `value`
++ `?=` (upstream lines 244–248). About the translated `requires_base64` and
`encode_header_value`; premise (E). -/
theorem Theorems.mcp_headers.encode_header_value_eq_wrapSentinel_of_requires_base64_eq_true
    (value : Str)
    (h_fits : EncodeFits value.val) :
    rmcp.transport.common.mcp_headers.requires_base64 value ⦃ (b : Bool) =>
      b = true →
        rmcp.transport.common.mcp_headers.encode_header_value value ⦃ (result : String) =>
          utf8Bytes result = wrapSentinel (ExtModel.b64StdPad value.val) ⦄ ⦄ :=
  @rmcp.transport.common.mcp_headers.encode_header_value_eq_wrapSentinel_of_requires_base64_eq_true
    value h_fits

/--
info: 'Theorems.mcp_headers.encode_header_value_eq_wrapSentinel_of_requires_base64_eq_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.encode_header_value_eq_wrapSentinel_of_requires_base64_eq_true

/-- **(b) Header safety, wrapped form**: when `requires_base64(value)` is `true`, under (E) every
byte of the result of `encode_header_value(value)` is visible ASCII `0x21`–`0x7E` (no SP, no
HTAB, no control byte, no `obs-text`). About the translated `requires_base64` and
`encode_header_value`; premise (E). -/
theorem Theorems.mcp_headers.isVisibleAscii_encode_header_value_of_requires_base64_eq_true
    (value : Str)
    (h_fits : EncodeFits value.val) :
    rmcp.transport.common.mcp_headers.requires_base64 value ⦃ (b : Bool) =>
      b = true →
        rmcp.transport.common.mcp_headers.encode_header_value value ⦃ (result : String) =>
          IsVisibleAscii (utf8Bytes result) ⦄ ⦄ :=
  @rmcp.transport.common.mcp_headers.isVisibleAscii_encode_header_value_of_requires_base64_eq_true
    value h_fits

/--
info: 'Theorems.mcp_headers.isVisibleAscii_encode_header_value_of_requires_base64_eq_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.isVisibleAscii_encode_header_value_of_requires_base64_eq_true

/-- **(c) Bare exactly when not required**: `encode_header_value(value)` has the bytes of `value`
exactly when `requires_base64(value)` is `false`. About the translated `requires_base64` and
`encode_header_value`; premise (E). -/
theorem Theorems.mcp_headers.encode_header_value_eq_self_iff (value : Str)
    (h_fits : EncodeFits value.val) :
    rmcp.transport.common.mcp_headers.requires_base64 value ⦃ (b : Bool) =>
      rmcp.transport.common.mcp_headers.encode_header_value value ⦃ (result : String) =>
        (utf8Bytes result = value.val ↔ b = false) ⦄ ⦄ :=
  @rmcp.transport.common.mcp_headers.encode_header_value_eq_self_iff value h_fits

/--
info: 'Theorems.mcp_headers.encode_header_value_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.encode_header_value_eq_self_iff

/-- **(d) The token characters, listed**: `is_tchar(c)` is `true` exactly for the 77 characters
of `Defs.McpHeaders.tchars` (77 distinct chars: `length_tchars`, `nodup_tchars`; the RFC 9110
§5.6.2 `tchar` list, upstream lines 81–100). About the translated `is_tchar`; no premise. -/
theorem Theorems.mcp_headers.is_tchar_eq_true_iff_mem_tchars (c : Char) :
    rmcp.transport.common.mcp_headers.is_tchar c ⦃ (result : Bool) =>
      (result = true ↔ c ∈ tchars) ⦄ :=
  @rmcp.transport.common.mcp_headers.is_tchar_eq_true_iff_mem_tchars c

/--
info: 'Theorems.mcp_headers.is_tchar_eq_true_iff_mem_tchars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.is_tchar_eq_true_iff_mem_tchars

/-- **(d) The token characters, RFC 9110 prose**: `is_tchar(c)` is `true` exactly for the visible
ASCII characters (`0x21`–`0x7E`) other than the 17 RFC 9110 delimiters (§5.6.2, "any VCHAR,
except delimiters"); no non-ASCII character, no control, no SP. About the translated
`is_tchar`; no premise. -/
theorem Theorems.mcp_headers.is_tchar_eq_true_iff_isVchar_and_not_isDelimiter (c : Char) :
    rmcp.transport.common.mcp_headers.is_tchar c ⦃ (result : Bool) =>
      (result = true ↔ isVchar c = true ∧ isDelimiter c = false) ⦄ :=
  @rmcp.transport.common.mcp_headers.is_tchar_eq_true_iff_isVchar_and_not_isDelimiter c

/--
info: 'Theorems.mcp_headers.is_tchar_eq_true_iff_isVchar_and_not_isDelimiter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.is_tchar_eq_true_iff_isVchar_and_not_isDelimiter

/-- **(e) What the decoder accepts**: under (U) and (D), `decode_header_value(value)` is
`Some(v)` exactly when `value` is no sentinel and holds the bytes of `v` (returned unchanged), or
`value` is `=?base64?` ++ the canonical padded standard Base64 encoding of the UTF-8 bytes of `v`
++ `?=`. (A sentinel is `=?base64?` ++ `inner` ++ `?=` with the two not overlapping.) About the
translated `decode_header_value`; premises (U), (D). -/
theorem Theorems.mcp_headers.decode_header_value_eq_some_iff (value : Str)
    (h_utf8 : sentinelInner? value.val = none → ExtModel.IsUtf8 value.val)
    (h_fits : DecodeFits value.val) :
    rmcp.transport.common.mcp_headers.decode_header_value value ⦃ (result : Option String) =>
      ∀ v : String, result = some v ↔
        (sentinelInner? value.val = none ∧ utf8Bytes v = value.val) ∨
          value.val = wrapSentinel (ExtModel.b64StdPad (utf8Bytes v)) ⦄ :=
  @rmcp.transport.common.mcp_headers.decode_header_value_eq_some_iff value h_utf8 h_fits

/--
info: 'Theorems.mcp_headers.decode_header_value_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.decode_header_value_eq_some_iff

/-- **(e) What the decoder rejects**: under (U) and (D), `decode_header_value(value)` is `None`
exactly when `value` is a sentinel `=?base64?` ++ `inner` ++ `?=` and `inner` is the padded
standard Base64 encoding of no string's UTF-8 bytes. About the translated `decode_header_value`;
premises (U), (D). -/
theorem Theorems.mcp_headers.decode_header_value_eq_none_iff (value : Str)
    (h_utf8 : sentinelInner? value.val = none → ExtModel.IsUtf8 value.val)
    (h_fits : DecodeFits value.val) :
    rmcp.transport.common.mcp_headers.decode_header_value value ⦃ (result : Option String) =>
      (result = none ↔
        ∃ inner, value.val = wrapSentinel inner ∧
          ∀ v : String, ExtModel.b64StdPad (utf8Bytes v) ≠ inner) ⦄ :=
  @rmcp.transport.common.mcp_headers.decode_header_value_eq_none_iff value h_utf8 h_fits

/--
info: 'Theorems.mcp_headers.decode_header_value_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.decode_header_value_eq_none_iff

/-! ## PA01–PA10, PAC1–PAC5: the x-mcp-header annotation checks and request helpers

Drafted by AI (Claude Code `mcp-spec`, model `claude-opus-5-5`) on 2026-12-28, revised in spec cycle
rounds 2–5 and one text fix, with human decisions PAD13–PAD16 (PAC5 added, PAD16) and PAD17 (PAC5
restated as the exact pairs of PA04, and renamed); signed off by the human spec owner (Hoang Le
Truong) on 2026-12-28 (PAD18), with the theorem docstrings, which are reproduced unchanged; the
statements PA01–PA10 and PAC1–PAC4 and the definitions, docstrings aside, have not changed since
round 1. The prover of a statement was not its drafter. Under them, signed off at the translation
stage (human decision PAD12, 2026-12-28, at `b169ea5`): translation patch 30 (hunks N, G, P, C, H,
V, A and O, and the nine functions it adds to the module `prim` of patch 07, covered by its Charon
`opaque` entry; PAD2, PAD7), the exact models of the section "`mcp_headers.rs` x-mcp-header
annotation checks" of `formal/trusted/Rmcp/FunsExternal.lean` and of the iterator types of
`TypesExternal.lean` (PAD2), the model law `Proofs.External.Base64Std.all_tchar_eq_all_isTchar`
(PAD5) and the ten `partial_fixpoint` definitions with their stated stack-depth exception (PAD3,
PAD4); no `opaque` constant was added.

PAC1–PAC5 are companions. PAC1 and PAC2 are about the translated function `value_at` alone and take
no premise (PAC2 is an equation of two computations, failure included); PAC3 and PAC4 follow from
PA05 and PA01 and facts about the definitions below; PAC5 is about the definitions alone (human
decisions PAD16 and PAD17). In Rust source order the targets are PA08 (lines 34–46), PA09 (49–56),
PA02 (112–116), PA03 (118–138), PA04 (141–149), PA10 (152–154), PA01 (163–200), PA05 (207–218), PA06
(222–227) and PA07 (230–238); the statements below follow it, the companions last.

**Targets** (human decision PAD1) of `crates/rmcp/src/transport/common/mcp_headers.rs` at upstream
`7caec76`, all private (`fn` without `pub`) but PA01 (`pub(crate)`). Linkage: `patch-30` for all ten
(none translates from the unmodified source): PA08 through hunk N (the three tables as `matches!`
patterns; `value_get`, hunk G), PA09 through P (`as_str`, `as_bool`, `as_number`,
`prim::bool_to_string`, `prim::number_to_string`), PA03 through C (`collect_property_entries`,
`push_property_annotation`), PA02 through PA03, PA04 through H (`push_param_header_annotations`),
PA10 through V (`value_at_keys`), PA01 through A (`check_annotation` with `prim::join_dot`,
`prim::all_tchar` and the five message functions; the loop with `?`), PA05–PA07 through O
(`entries_have_off_chain_annotation`, `schemas_have_off_chain_annotation`,
`items_have_off_chain_annotation`; the variants read through `as_object` and `as_array`).

**Line citations.** A bare line number is a line of `mcp_headers.rs` at upstream `7caec76`.
"Patched" lines are those of the copy with patches 01–30, the `Source:` lines of `Rmcp/Funs.lean`:
PA08 34–53 (its closure 52), `value_get` 57–62, PA09 65–77, PA02 131–135, PA03 137–151,
`collect_property_entries` 156–168, `push_property_annotation` 172–184, PA04 187–194,
`push_param_header_annotations` 197–210, PA10 213–216, `value_at_keys` 220–228, PA01 237–251 (its
loop 247–251), `check_annotation` 256–281, PA05 288–292, `entries_have_off_chain_annotation`
297–315, PA06 319–326, `schemas_have_off_chain_annotation` 331–342, PA07 345–355,
`items_have_off_chain_annotation` 360–368; the `prim` functions of patch 30 at 585–623, the
`Source:` lines of their models. `serde_json` lines are those of `serde_json 1.0.157`.

**Translated configuration** (the statements hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client`, `auth`,
`auth-enterprise-managed` and `skills-fs` (plan Section 15, human decisions H1, EMD2 and SCD2; PA01,
PA05–PA07 are compiled only with `client-side-sse`), with `overflow-checks=true` and
`debug-assertions=true`; Charon 0.1.343, Aeneas `nightly-2026.12.24-e70d34e`, Rust
`nightly-2026-11-25` (until 2026-12-29 Charon 0.1.338, Aeneas `nightly-2026.12.08-0a8562f`); the
copy with translation patches 01–30; `serde_json 1.0.157` without `preserve_order` (its `Map` is a
`BTreeMap`) and without `arbitrary_precision` (which rmcp's dev-dependencies enable for the test
builds). Not covered (PAD1): `standard_request_headers`, `validate_request_headers` and `header_str`
(the outcome of PH11 stays the opaque `standardHeadersOutcome`, PHD1, PHD2), their callers in
`streamable_http_client.rs` and `tower.rs` and the `http` types; G01–G04 are the earlier statements
about `mcp_headers.rs` (in the first section of this file). The three constants `NAME_FROM_NAME`,
`NAME_FROM_URI` and `NAME_FROM_TASK_ID` (lines 20–31) are not translated: hunk N writes their
elements as `matches!` patterns, tied to them by the test `pa_extract_name_tables` (patch 02);
`nameFromName`, `nameFromUri` and `nameFromTaskId` below restate them.

**Callers** (none of them a target, PAD1): PA08 by `standard_request_headers` (line 297) and
`validate_request_headers` (line 343); PA09 by the same two (lines 309 and 367); PA10 by the same
two (lines 306 and 366); PA04 by the same two (lines 305 and 362); PA02 by PA01 (line 171) and PA04
(line 142); PA03 by PA02 (line 114) and itself (line 135); PA01 by `cache_tools_from_response`
(`streamable_http_client.rs` line 107, in lines 94–116); PA05 by PA01 (line 167) and PA07 (line
232); PA06 by PA05 (lines 210 and 212); PA07 by PA05 (line 216), PA06 (line 225) and itself (line
235). The statements make no assumption about the callers.

**What the results are relative to.** `serde_json::Value` is the exact mirror of the Rust enum and
`serde_json::Map` its entries in the order of the model (`trusted/Rmcp/TypesExternal.lean`): for
every Rust map, ascending byte order of the keys with distinct keys (the `BTreeMap`), an invariant
the Lean type does not carry and no statement assumes. PA02–PA04 give their lists, and PA01 checks
its annotations, in the order of `entries`, so for a Rust map in ascending key order; a lookup
(`member`, `Map::get`) gives the value of the first entry with the key, which for a Rust map is the
value stored under it. PA09 is relative to `ExtModel.jsonNumberText` for a number, which writes a
float through the opaque `ExtModel.f64JsonText` (the float rule of `formal/docs/TRUSTED_BASE.md`;
integers are exact). PA01 and PAC4 are relative to `ExtModel.strDebug` in the type message (`Debug`
of the schema's `type` text), whose non-ASCII escapes depend on the opaque
`ExtModel.nonAsciiDebugEscaped` (as patch 18; every ASCII character is exact). PA01 (and PAC4, about
the same function) also reaches `ExtModel.randomState`, the hash builder of the set `seen`, which it
drops unread, and `ExtModel.sipHash13`, only in the `BuildHasher` instance (`RandomState`'s, through
`DefaultHasher::finish`) that the model of `HashSet::insert` takes and does not use (it does not
hash). Through the type `serde_json::Value` (a `Number` holds an `F64` in its float variant) every
statement here, and every definition over `Value`, reaches the float carrier `ExtModel.F64Carrier`,
which no statement inspects: PA09 states its result for a float relative to the opaque
`ExtModel.f64JsonText`, to which `ExtModel.jsonNumberText` passes the float unopened
(`formal/docs/TRUSTED_BASE.md`, "The float rule"). No other `opaque` constant of `formal/trusted/`
is reached (dependency closure of each statement, checked in the drafter's scratch).

**Premises** (each named in its statement; none is about the callers; all are Lean-only size
conditions that every Rust value meets, none can be dropped in Lean, where the models fail beyond
them):
- **(K) keys fit** (`KeysFitIn`): every key of every object inside the value has at most
  `usize::MAX` bytes, the bound of the models of `String::deref` and `String::as_str`, which the
  lookups (`Map::get`, `Map::contains_key`: `Borrow<str>` of each compared key) and the off-chain
  scan (`key.as_str()`) apply. Sufficient, not exact: only the keys a call compares or reads are
  borrowed. Witness: every value of the `pa_*` tests; `Value.Null`; the empty object.
- **(T) texts fit** (`TextsFitIn`): (K), and every string inside the value has at most `usize::MAX`
  bytes (`Value::as_str` borrows the header and the `type` text). Sufficient. Witness as (K).
- **(K1)** (PA08): if `params` is an object, its keys fit (`Defs.Meta.KeysFit`, sufficient), and
  **(S1)** the name PA08 returns, if any, fits (exact). **(S2)** (PA09): a string value fits
  (exact). Witness: `params = None`; a number.
- **(C) the chain fits** (`ChainFits`, `AnnotationsFit`): every path of a property reached through
  `properties` members, the prefix included, has at most `usize::MAX` names, and the vector `out`
  with the annotations appended has at most `usize::MAX` elements (the Aeneas `Vec::push`, which
  fails with `maximumSizeExceeded` beyond `usize::MAX` elements). Exact for PA03 given (K). Witness:
  the empty schema, every schema of the tests. A premise on the number of path keys and annotations,
  Lean only: the bound of the Aeneas `Vec::push`, as `Defs.Sampling.PendingFits`, accepted by human
  decision PAD13 as an exception to the text of PAD4 ("the PA statements take no premise on the
  number of entries, annotations, path keys or scanned items"), whose stack-depth exception (W)
  stays as it is. Without it the statements PA01–PA04 and PAC4 are false in Lean (a `Map` model with
  more than `usize::MAX` annotated entries makes the push fail). Every Rust value meets it: each
  reached property is a distinct `Value` in memory, each name the recursion adds to a path is a
  distinct key, and the names of the prefix of PA03 and the elements already in `out` are elements
  of vectors in memory, so their number is below the size of the target's address space (at most
  `2^57` bytes on `x86_64`), far below `usize::MAX`.
- **(J) path texts fit** (PA01, `PathTextsFit`): the path of every annotation, joined with `.`, has
  at most `isize::MAX` bytes (`ExtModel.growString` in the model of `prim::join_dot`). Sufficient:
  only the annotations up to the first failing one are joined. Witness as (C).
- **(M) the message fits** (PA01, `FaultFits`): the message of the first failing annotation, if any,
  has at most `isize::MAX` bytes (`ExtModel.growString` in the five message models). Exact for the
  message. Witness as (C).

**Exceptions, not premises** (`formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external
models"): **(W) stack depth** (PAD3, PAD4): the recursions of hunks C, H, V and O take one stack
frame per entry, annotation, path key or scanned item in the patched copy, and upstream's own
recursion of PA03 and PA05–PA07 one per nesting level; the model has no stack, a stack overflow (an
abort) is not modelled, and the statements take no premise on the stack depth: PA01–PA07, PA10 and
PAC2–PAC4 (PAC1 visits no key) hold for every nesting depth and every number of entries,
annotations, path keys and scanned items, PA01–PA04 and PAC4 within the Lean-only bound (C) of the
Aeneas `Vec::push` (PAD13), PA01 and PAC4 also within the Lean-only text bounds (J) and (M).
**Allocation** (allocation failure, in any model, and a "capacity overflow" panic that Rust's
amortized growth may reach before the final length does, not modelled): PA01 (the joined path, the
lowered header, the message, the set `seen`, the vector of annotations), PA02–PA04 (the vectors and
the path copies), PA08 and PA09 (the returned `String`), PAC4 with PA01; PA05–PA07, PA10, PAC1–PAC3
allocate nothing. **(N)** (PA01, PAC4): the panic of `RandomState::new` when the operating system's
random source fails, reached by `HashSet::new` of the set `seen` (line 170): a stated exception,
human decision PAD14, as for HS01, HS02, TRR01, PRR01 and EM03. PAC5, about the definitions alone,
has no exception. No statement depends on the order of the elements of `seen` (rule "`HashSet`
order"): only its membership test is used, through the earlier annotations.

**Behaviours recorded** (observations O1–O15 of the translation stage, classified by the spec owner
on 2026-12-28, PAD19: O1–O9, O12 and O15 recorded behaviours, no bug, O10, O11, O13 and O14 neutral
facts outside the covered targets; `formal/trusted/evidence/README.md`, "Observations (patch 30)");
the statements describe the behaviour as it is, and the docstrings say which observation applies
where: PA05–PA07 O1, O2 (PAC3); PA02, PA03 O1 (a `properties` value that is not an object), O3 (an
annotation whatever its JSON value), O5 (the order); PA04 O3, and O1, O5 through PA02; PA01 O1, O2
(the off-chain check, through PA05; O1 also through the annotations of PA02, line 171), O3, O4, O5,
O6, O7, O12 (no bound; premises (C), (J), (M) are Lean-only); PA08 O8; PA09 O9; PA10 O15 (PAC1,
PAC2); PAC4 O1–O6 and O12, with O7 for context; PAC5 O3, O4, and O1, O5 through PA02, with O13 for
context. O10, O11, O13 and O14 are about functions that are not covered; no statement describes
them.

**Placement** (rule of `formal/CONTRIBUTING.md`, "Spec files"). All ten targets are private or
`pub(crate)`: internal, in this file,
`formal/proofs/Proofs/Internal/Transport/Common/McpHeaders.lean`, after G01–G04, with the
companions. Definitions: used only by internal statements, in
`formal/proofs/Proofs/Defs/ParamHeaders.lean` (human decisions 2026-11-24 and PAD15), Lean namespace
`Defs.ParamHeaders`. Restatements: `Theorems.mcp_headers.<function>` and
`Theorems.mcp_headers.<name>` with the full name for the companions.

Each statement is restated as `Theorems.mcp_headers.<function>` (`_spec` dropped) and each companion
under its full name, proved by the theorem of the same name (with `_spec` for the spec theorems) in
`formal/proofs/Proofs/Transport/McpHeaders/ParamHeaders.lean` and followed by the assumptions its
proof depends on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the
namespace of the function (`theorem _root_.Theorems.…`), so that the statement text is unchanged
(checked mechanically against the signed-off draft, `formal/specs/Drafts/ParamHeaders.lean` at
`c186c76`, removed at incorporation). A statement `f x ⦃ (result : T) => P result ⦄` says that `f x`
terminates without panicking and that its result satisfies `P`. -/

section

open Defs (utf8Bytes)
open Defs.Skill (UsizeFits)
open Defs.Meta (JsonObject KeysFit)
open Defs.ParamHeaders
open serde_json.value (Value)

namespace rmcp.transport.common.mcp_headers


/-! ## PA08: `extract_name` (lines 34–46; patched 34–53) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::extract_name`** (PA08)

The one result `extractName method.val params`: `None` when `params` is `None` (line 35); otherwise
the member chosen by the method, compared byte for byte with the elements of the three tables (lines
20–31, 36–44; `nameKey`): `name` for `tools/call` and `prompts/get`, `uri` for `resources/read`,
`resources/subscribe` and `resources/unsubscribe`, `taskId` for `tasks/get`, `tasks/update` and
`tasks/cancel`; `None` for every other method (another letter case or a space at an end included,
O8). For a chosen member, `Some` of the string stored under it in `params` as it is (line 45; letter
case and spaces kept, the empty string included), `None` when `params` is not an object, when it has
no such member and when the member is not a string (O8).

Premises: if `params` is an object, its keys fit (`h_keys`, `Defs.Meta.KeysFit`; sufficient: the
lookup borrows the keys it compares) and the name returned, if any, fits (`h_name`; exact: the model
of `Value::as_str`). Exception, not a premise: allocation (the returned `String`). Linkage
`patch-30` (hunk N; hunk G). Placement: internal (private; called by `standard_request_headers`,
line 297, and `validate_request_headers`, line 343, not covered). -/
theorem _root_.Theorems.mcp_headers.extract_name (method : Str) (params : Option Value)
    (h_keys : ∀ m, params = some (.Object m) → KeysFit m)
    (h_name : ∀ s, extractName method.val params = some s → UsizeFits s) :
    extract_name method params ⦃ (result : Option String) =>
      result = extractName method.val params ⦄ :=
  rmcp.transport.common.mcp_headers.extract_name_spec method params h_keys h_name

/--
info: 'Theorems.mcp_headers.extract_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.extract_name

/-! ## PA09: `primitive_to_string` (lines 49–56; patched 65–77) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::primitive_to_string`** (PA09)

The one result `primitiveText value`: `Some` of a string as it is (line 51; letter case and spaces
kept), of `true` or `false` for a boolean (line 52), of `ExtModel.jsonNumberText n` for a number `n`
(line 53: the model of `Display for Number` in the translated configuration, without
`arbitrary_precision`: an integer in decimal, a float as the opaque `ExtModel.f64JsonText`; O9);
`None` for `null`, an array and an object (line 54).

Premise: a string value fits (`h_fits`; exact: the model of `Value::as_str`). Exception, not a
premise: allocation (the returned `String`). Relative to `ExtModel.f64JsonText` for a float. Linkage
`patch-30` (hunk P: `as_str`, `as_bool`, `as_number` and the two `prim` functions). Placement:
internal (private; called by `standard_request_headers`, line 309, and `validate_request_headers`,
line 367, not covered). -/
theorem _root_.Theorems.mcp_headers.primitive_to_string (value : Value)
    (h_fits : ∀ s, value = .String s → UsizeFits s) :
    primitive_to_string value ⦃ (result : Option String) => result = primitiveText value ⦄ :=
  rmcp.transport.common.mcp_headers.primitive_to_string_spec value h_fits

/--
info: 'Theorems.mcp_headers.primitive_to_string' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.primitive_to_string

/-! ## PA02: `property_annotations` (lines 112–116; patched 131–135) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::property_annotations`** (PA02)

The annotations of the result are `annotations input_schema`: starting from the value of the root's
`properties` key (line 114), every property reached through `properties` members alone whose schema
has the key `x-mcp-header`, each with the names of its path from the root, its schema and the value
of that key (any JSON value, O3), in pre-order: a property before the properties nested in it, each
`properties` map in the order of its `entries`, which for a Rust map is the ascending byte order of
its keys (O5). Not collected: a key `x-mcp-header` of the root, annotations inside a `properties`
value that is not an object (O1), and annotations reached through any other key (`items`, `$defs`,
`anyOf`, ...). The order is stated relative to the model of `serde_json::Map`, whose `entries` are
in key order for every Rust map.

Premises: the keys fit (`h_keys`, (K)) and the chain fits (`h_chain`, (C): every path at most
`usize::MAX` names, at most `usize::MAX` annotations; the Lean-only bound of the Aeneas `Vec::push`
(lines 127 and 129), accepted by human decision PAD13; see "Premises" in the module docstring).
Exceptions, not premises: (W) stack depth, allocation. Linkage `patch-30` (through PA03, hunk C).
Placement: internal (private; called by PA01, line 171, and PA04, line 142). -/
theorem _root_.Theorems.mcp_headers.property_annotations (input_schema : JsonObject)
    (h_keys : KeysFitIn (.Object input_schema)) (h_chain : AnnotationsFit input_schema) :
    property_annotations input_schema ⦃ (result : alloc.vec.Vec PropertyAnnotation) =>
      result.val.map Annotation.ofPropertyAnnotation = annotations input_schema ⦄ :=
  rmcp.transport.common.mcp_headers.property_annotations_spec input_schema h_keys h_chain

/--
info: 'Theorems.mcp_headers.property_annotations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.property_annotations

/-! ## PA03: `collect_property_annotations` (lines 118–138; patched 137–151) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::collect_property_annotations`** (PA03,
`partial_fixpoint`, mutually recursive with `collect_property_entries`)

The path is returned as it was (each push of line 127 is undone by the pop of line 136), and `out`
is returned extended by `annotationsUnder path properties`, its earlier elements unchanged: the
annotations of the properties reached through `properties` (an object; none for any other value or
`None`, line 123, O1), each with the names of `path` followed by those of its own path and with its
header whatever its JSON value (O3), in pre-order, entries in the order of the `Map` model (O5).

Premises: the keys fit (`h_keys`, (K), for the value of `properties`) and the chain fits (`h_chain`,
(C), with the prefix `path` and the `out.len()` elements of `out`). No premise on the names of the
prefix (only its length enters (C)): they are copied, never read. Exceptions, not premises: (W)
stack depth, allocation. Linkage `patch-30` (hunk C: `collect_property_entries`,
`push_property_annotation`, `value_get`). Placement: internal (private; called by PA02, line 114,
and by itself, line 135). -/
theorem _root_.Theorems.mcp_headers.collect_property_annotations (properties : Option Value)
    (path : alloc.vec.Vec Str)
    (out : alloc.vec.Vec PropertyAnnotation)
    (h_keys : ∀ v, properties = some v → KeysFitIn v)
    (h_chain : ChainFits (path.val.map (·.val)) properties out.val.length) :
    collect_property_annotations properties path out ⦃
      (result : alloc.vec.Vec Str × alloc.vec.Vec PropertyAnnotation) =>
      result.1 = path ∧
        ∃ added, result.2.val = out.val ++ added ∧
          added.map Annotation.ofPropertyAnnotation =
            annotationsUnder (path.val.map (·.val)) properties ⦄ :=
  rmcp.transport.common.mcp_headers.collect_property_annotations_spec properties path out h_keys
    h_chain

/--
info: 'Theorems.mcp_headers.collect_property_annotations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.collect_property_annotations

/-! ## PA04: `param_header_annotations` (lines 141–149; patched 187–194) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::param_header_annotations`** (PA04)

The pairs of the result, as the bytes of the path names and of the header, are
`headerAnnotations input_schema`: of the annotations of PA02 (O1), in the same order (O5), exactly
those whose header is a non-empty string (line 145), each as its path and its header; a header that
is not a string or is empty is skipped, and neither the token, the duplicate nor the type check of
PA01 is applied: a header with spaces, or a single space, is kept as it is (O3).

Premises: the keys and strings fit (`h_texts`, (T): the header is read with `as_str`) and the chain
fits (`h_chain`, (C)). Exceptions, not premises: (W) stack depth, allocation. Linkage `patch-30`
(hunk H: `push_param_header_annotations`; through PA02). Placement: internal (private; called by
`standard_request_headers`, line 305, and `validate_request_headers`, line 362, not covered). -/
theorem _root_.Theorems.mcp_headers.param_header_annotations (input_schema : JsonObject)
    (h_texts : TextsFitIn (.Object input_schema)) (h_chain : AnnotationsFit input_schema) :
    param_header_annotations input_schema ⦃ (result : alloc.vec.Vec (alloc.vec.Vec Str × Str)) =>
      result.val.map (fun p => (p.1.val.map (·.val), p.2.val)) =
        headerAnnotations input_schema ⦄ :=
  rmcp.transport.common.mcp_headers.param_header_annotations_spec input_schema h_texts h_chain

/--
info: 'Theorems.mcp_headers.param_header_annotations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.param_header_annotations

/-! ## PA10: `value_at` (lines 152–154; patched 213–216) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::value_at`** (PA10)

The one result `valueAt arguments (path.val.map (·.val))`: starting from `arguments`, the member
lookup of each key of the path in turn, by the exact bytes of the key (letter case and spaces at the
ends count); `None` as soon as a key is missing or the current value is not an object (a step into
an array, with a key that reads as an index included, or into a scalar); the empty path gives
`Some(arguments)` (O15). PAC1 and PAC2 state the empty path and the composition of two paths on the
translated function.

Premise: the keys fit (`h_keys`, (K), sufficient: only the keys of the objects on the path are
compared). No premise on the keys of the path (any bytes). Exception, not a premise: (W) stack depth
(hunk V). Linkage `patch-30` (hunk V: `value_at_keys`; hunk G). Placement: internal (private; called
by `standard_request_headers`, line 306, and `validate_request_headers`, line 366, not covered). -/
theorem _root_.Theorems.mcp_headers.value_at (arguments : Value) (path : Slice Str)
    (h_keys : KeysFitIn arguments) :
    value_at arguments path ⦃ (result : Option Value) =>
      result = valueAt arguments (path.val.map (·.val)) ⦄ :=
  rmcp.transport.common.mcp_headers.value_at_spec arguments path h_keys

/--
info: 'Theorems.mcp_headers.value_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.value_at

/-! ## PA01: `validate_param_header_annotations` (lines 163–200; patched 237–251) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::validate_param_header_annotations`**
(PA01)

The one result `validationResult input_schema`, in the Rust order of the checks (O7):
1. `Err(rootMessage)` when the root has the key `x-mcp-header` (lines 164–166), whatever else the
   schema holds;
2. else `Err(offChainMessage)` when the off-chain scan of the root with the chain flag set finds an
   annotation (lines 167–169, PA05; O1, O2);
3. else, for the annotations of PA02 in their order (lines 170–198), the message of the first one
   that fails, each checked in this order: the header is not a string; it is empty; one of its
   characters is not an RFC 9110 `tchar` (G02; nothing is trimmed, O3); its ASCII-lower-cased text
   equals that of an earlier annotation (the set `seen` of line 170, O4, O5); the `type` of its
   schema is not one of `string`, `integer`, `boolean` (O6); no later annotation is checked;
4. else `Ok(())` (line 199).

The messages, with `<prop>` the path names joined with `.` (`pathText`, line 172), `<header>` the
header as written and `<other:?>` `None` or `Some("<type>")` with the `Debug` text of the `type`
string (`optionDebug`):
- `x-mcp-header must annotate a property, not the schema root`
- ``x-mcp-header must sit on a `properties`-only path from the root``
- ``property `<prop>`: x-mcp-header must be a string``
- ``property `<prop>`: x-mcp-header must not be empty``
- ``property `<prop>`: x-mcp-header `<header>` is not a valid HTTP token``
- ``property `<prop>`: duplicate x-mcp-header `<header>` (case-insensitive)``
- ``property `<prop>`: x-mcp-header requires a primitive type
  (string/integer/boolean), got <other:?>``

No bound on the number or length of annotations, names or paths (O12).

Premises: the keys and strings fit (`h_texts`, (T)); the chain fits (`h_chain`, (C)); the path texts
fit (`h_paths`, (J)); the message fits (`h_fault`, (M)); all Lean only. Exceptions, not premises:
(W) stack depth, allocation, (N) (the panic of `RandomState::new` when the set `seen` is created,
line 170; human decision PAD14). Relative to `ExtModel.strDebug` (its opaque
`ExtModel.nonAsciiDebugEscaped`) for a non-ASCII `type` text in the type message. Linkage `patch-30`
(hunk A: `check_annotation`, `prim::join_dot`, `prim::all_tchar` (law PAD5), the five message
functions; through PA02 and PA05). Placement: internal (`pub(crate)`; called by
`cache_tools_from_response`, `streamable_http_client.rs` lines 94–116, not covered). -/
theorem _root_.Theorems.mcp_headers.validate_param_header_annotations (input_schema : JsonObject)
    (h_texts : TextsFitIn (.Object input_schema)) (h_chain : AnnotationsFit input_schema)
    (h_paths : PathTextsFit input_schema) (h_fault : FaultFits input_schema) :
    validate_param_header_annotations input_schema ⦃ (result : core.result.Result Unit String) =>
      result = validationResult input_schema ⦄ :=
  rmcp.transport.common.mcp_headers.validate_param_header_annotations_spec input_schema h_texts
    h_chain h_paths h_fault

/--
info: 'Theorems.mcp_headers.validate_param_header_annotations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.validate_param_header_annotations

/-! ## PA05: `has_off_chain_annotation` (lines 207–218; patched 288–292) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::has_off_chain_annotation`** (PA05,
`partial_fixpoint`, in the mutual group of PA05–PA07)

The one result `offChainInSchema on_chain schema`: `true` exactly when some entry of the schema, in
the order of `entries` (the scan stops at the first), is `x-mcp-header` with `on_chain` false (line
209); or is `properties` whose value is an object with a member value that holds an annotation off
the chain as a subschema with the same flag (line 210, PA06); or is one of `$defs`, `definitions`,
`dependencies`, `dependentSchemas`, `patternProperties` whose value is an object with such a member
value, with the flag cleared (lines 211–213; the member names are not tested; O2); or is any other
key but `default`, `const`, `enum`, `examples` and `dependentRequired` (whose values are skipped,
line 215) whose value holds one as a subschema with the flag cleared (line 216, PA07: an object as a
schema, an array item by item). Unknown keys and keys that differ from `x-mcp-header` only in letter
case are scanned as subschemas (O1). `keyClass` restates the Rust table of keys; the recursion
restates the code: PAC3 characterises the result without it.

Premise: the keys fit (`h_keys`, (K)). Exception, not a premise: (W) stack depth. Linkage `patch-30`
(hunk O: `entries_have_off_chain_annotation`). Placement: internal (private; called by PA01, line
167, and PA07, line 232). -/
theorem _root_.Theorems.mcp_headers.has_off_chain_annotation (schema : JsonObject) (on_chain : Bool)
    (h_keys : KeysFitIn (.Object schema)) :
    has_off_chain_annotation schema on_chain ⦃ (result : Bool) =>
      result = offChainInSchema on_chain schema ⦄ :=
  rmcp.transport.common.mcp_headers.has_off_chain_annotation_spec schema on_chain h_keys

/--
info: 'Theorems.mcp_headers.has_off_chain_annotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.has_off_chain_annotation

/-! ## PA06: `schema_map_has_off_chain_annotation` (lines 222–227; patched 319–326) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::schema_map_has_off_chain_annotation`**
(PA06, `partial_fixpoint`, in the mutual group of PA05–PA07)

The one result `offChainInMap on_chain map`: for an object, `true` exactly when the value of one of
its entries, in the order of `entries` (the scan stops at the first), holds an annotation off the
chain as a subschema with the flag `on_chain` (PA07); the entry names are not tested; `false` for a
value that is not an object (lines 222–227; O1).

Premise: the keys fit (`h_keys`, (K)). Exception, not a premise: (W) stack depth. Linkage `patch-30`
(hunk O: `schemas_have_off_chain_annotation`; `is_some_and` as a `match`). Placement: internal
(private; called by PA05, lines 210 and 212). -/
theorem _root_.Theorems.mcp_headers.schema_map_has_off_chain_annotation (map : Value)
    (on_chain : Bool)
    (h_keys : KeysFitIn map) :
    schema_map_has_off_chain_annotation map on_chain ⦃ (result : Bool) =>
      result = offChainInMap on_chain map ⦄ :=
  rmcp.transport.common.mcp_headers.schema_map_has_off_chain_annotation_spec map on_chain h_keys

/--
info: 'Theorems.mcp_headers.schema_map_has_off_chain_annotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.schema_map_has_off_chain_annotation

/-! ## PA07: `subschema_has_off_chain_annotation` (lines 230–238; patched 345–355) -/

/-- **Spec theorem for `rmcp::transport::common::mcp_headers::subschema_has_off_chain_annotation`**
(PA07, `partial_fixpoint`, in the mutual group of PA05–PA07)

The one result `offChainInValue on_chain value`: an object is scanned as a schema with the flag
`on_chain` (PA05); an array is `true` exactly when one of its items, in order, holds an annotation
off the chain as a subschema with the flag cleared (line 235; nested arrays included); `null`, a
boolean, a number and a string give `false` (line 236; a string `x-mcp-header` included, O1).

Premise: the keys fit (`h_keys`, (K)). Exception, not a premise: (W) stack depth. Linkage `patch-30`
(hunk O: `items_have_off_chain_annotation`; the variants read through `as_object` and `as_array`).
Placement: internal (private; called by PA05, line 216, PA06, line 225, and itself, line 235). -/
theorem _root_.Theorems.mcp_headers.subschema_has_off_chain_annotation (value : Value)
    (on_chain : Bool)
    (h_keys : KeysFitIn value) :
    subschema_has_off_chain_annotation value on_chain ⦃ (result : Bool) =>
      result = offChainInValue on_chain value ⦄ :=
  rmcp.transport.common.mcp_headers.subschema_has_off_chain_annotation_spec value on_chain h_keys

/--
info: 'Theorems.mcp_headers.subschema_has_off_chain_annotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.subschema_has_off_chain_annotation

/-! ## Companions (PAC1–PAC5) -/

/-- **PAC1: the empty path gives the arguments** (PA10; O15): when the path has no key, `value_at`
returns `Some(arguments)` (patched lines 213–228: the first `next` of the slice iterator is `None`).
No premise: no key is compared. No exception. Linkage `patch-30`, as PA10. -/
theorem _root_.Theorems.mcp_headers.value_at_eq_ok_some_of_val_eq_nil (arguments : Value)
    (path : Slice Str)
    (h : path.val = []) :
    value_at arguments path = ok (some arguments) :=
  rmcp.transport.common.mcp_headers.value_at_eq_ok_some_of_val_eq_nil arguments path h

/--
info: 'Theorems.mcp_headers.value_at_eq_ok_some_of_val_eq_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.value_at_eq_ok_some_of_val_eq_nil

/-- **PAC2: a path `p ++ q`** (PA10; O15): `value_at` on a path whose keys are those of `p` followed
by those of `q` is the call on `p`, then, if it gives `Some(w)`, the call on `q` from `w`, and
`None` if it gives `None`: the same computation, failure included (an equation of two computations
of the translated code, with no premise). With PA10 it says that the lookup of `q` starts from the
result of `p`. Exception, not a premise: (W) stack depth. Linkage `patch-30`, as PA10. -/
theorem _root_.Theorems.mcp_headers.value_at_append (arguments : Value) (path p q : Slice Str)
    (h : path.val = p.val ++ q.val) :
    value_at arguments path =
      (do
        let r ← value_at arguments p
        match r with
        | none => ok none
        | some w => value_at w q) :=
  rmcp.transport.common.mcp_headers.value_at_append arguments path p q h

/--
info: 'Theorems.mcp_headers.value_at_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.value_at_append

/-- **PAC3: what the off-chain scan finds** (PA05; O1, O2): `has_off_chain_annotation` gives `true`
exactly when the scan, started on the schema with the flag `on_chain`, reaches with the flag cleared
an object that has the key `x-mcp-header` (`ScanReaches`: through the member values of a
`properties` map, keeping the flag; through those of the five name-to-schema maps, the value of any
other key but `x-mcp-header` and the five instance-data keys, and the items of an array, clearing
it). So, started with the flag set (as PA01 does), an annotation is off the chain exactly when the
way to it is not made only of `properties` members; started with it cleared, every reached
annotation counts. Not a restatement of the recursion: an existence of a finite chain of steps, with
the key table `keyClass`. Premise as PA05. Exception, not a premise: (W) stack depth. Linkage
`patch-30`, as PA05. -/
theorem _root_.Theorems.mcp_headers.has_off_chain_annotation_eq_true_iff_scanReaches
    (schema : JsonObject) (on_chain : Bool)
    (h_keys : KeysFitIn (.Object schema)) :
    has_off_chain_annotation schema on_chain ⦃ (result : Bool) =>
      (result = true ↔ ∃ m : JsonObject, ScanReaches on_chain (.Object schema) false (.Object m) ∧
        ∃ e ∈ m.entries, e.1 = "x-mcp-header") ⦄ :=
  rmcp.transport.common.mcp_headers.has_off_chain_annotation_eq_true_iff_scanReaches schema on_chain
    h_keys

/--
info: 'Theorems.mcp_headers.has_off_chain_annotation_eq_true_iff_scanReaches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.has_off_chain_annotation_eq_true_iff_scanReaches

/-- **PAC4: when PA01 accepts a schema** (PA01; O1–O6, O12; O7 for context):
`validate_param_header_annotations` returns `Ok(())` exactly when `ValidAnnotations input_schema`:
the root has no key `x-mcp-header`, no annotation is off the chain, every annotation of PA02 is a
non-empty string of RFC 9110 `tchar`s (G02) on a property whose `type` is `string`, `integer` or
`boolean`, and the ASCII-lower-cased headers are pairwise distinct (the check order, O7, and the
messages are PA01's); no bound on the number or length of annotations, names or paths (O12).
Premises and exceptions as PA01. Linkage `patch-30`, as PA01. -/
theorem _root_.Theorems.mcp_headers.validate_param_header_annotations_eq_ok_iff
    (input_schema : JsonObject)
    (h_texts : TextsFitIn (.Object input_schema)) (h_chain : AnnotationsFit input_schema)
    (h_paths : PathTextsFit input_schema) (h_fault : FaultFits input_schema) :
    validate_param_header_annotations input_schema ⦃ (result : core.result.Result Unit String) =>
      (result = .Ok () ↔ ValidAnnotations input_schema) ⦄ :=
  rmcp.transport.common.mcp_headers.validate_param_header_annotations_eq_ok_iff input_schema h_texts
    h_chain h_paths h_fault

/--
info: 'Theorems.mcp_headers.validate_param_header_annotations_eq_ok_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.validate_param_header_annotations_eq_ok_iff

/-- **PAC5: what PA04 keeps for a schema that PA01 accepts** (definitions only; PA04, PA01; O1, O3,
O4, O5; O13 for context): when the schema passes PA01's checks (`ValidAnnotations`, PAC4), every
header is a non-empty string, so `headerAnnotations` (PA04, lines 141–149) keeps every annotation of
PA02 (O1), in the same order (O5), as its path and the bytes of its header as written (line 145:
`Some((annotation.path, header.as_str()))`; none is skipped and nothing is trimmed, O3); and these
headers are pairwise distinct up to ASCII case (`asciiToLower` of each byte, the
`to_ascii_lowercase` of line 184 by which the set `seen` of PA01 compares them, lines 170–198; O4).
The branch `_ => []` is never taken under `h`: every header is a string. The statement implies the
form of human decision PAD16: by the first conjunct, the paths of PA04 are those of PA02, in order;
the second conjunct is the same. Combined with PAC4 and PA04 (their exceptions aside) it gives, for
the translated functions: for a schema that meets (T), (C), (J) and (M) (the premises `h_texts`,
`h_chain`, `h_paths` and `h_fault` of PAC4; PA04 takes `h_texts` and `h_chain`), when
`validate_param_header_annotations` returns `Ok(())`, `param_header_annotations` returns exactly
these pairs (its result read as bytes, as in PA04).

O4 records that the header name that `standard_request_headers` builds and
`validate_request_headers` looks up is `Mcp-Param-` followed by the annotation as written (lines 312
and 364). O13 records that the client checks tool schemas only for protocol versions from
`STANDARD_HEADERS` on: `cache_tools_from_response` (`streamable_http_client.rs` lines 94–116)
removes from a `tools/list` result every tool whose input schema PA01 refuses and caches, by name,
the schema of every tool it accepts; `build_request_headers` (lines 45–71 there) builds the
`Mcp-Param-*` headers of a `tools/call` from the cached schema of the named tool (line 66 there:
through `standard_request_headers`, which calls PA04, `mcp_headers.rs` line 305), and from none when
no schema is cached.

A statement about the definitions alone: no premise beyond `h`, no exception, no linkage. Human
decisions PAD16 (this companion) and PAD17 (the exact pairs, in one statement). Placement: internal,
with the companions. -/
theorem _root_.Theorems.mcp_headers.headerAnnotations_eq_map_and_nodup_of_validAnnotations
    (input_schema : JsonObject)
    (h : ValidAnnotations input_schema) :
    headerAnnotations input_schema =
        (annotations input_schema).map (fun a =>
          (a.path, match a.header with
            | .String s => utf8Bytes s
            | _ => [])) ∧
      ((headerAnnotations input_schema).map fun p =>
        p.2.map Defs.MetadataResolver.asciiToLower).Nodup :=
  rmcp.transport.common.mcp_headers.headerAnnotations_eq_map_and_nodup_of_validAnnotations
    input_schema h

/--
info: 'Theorems.mcp_headers.headerAnnotations_eq_map_and_nodup_of_validAnnotations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.mcp_headers.headerAnnotations_eq_map_and_nodup_of_validAnnotations

end rmcp.transport.common.mcp_headers

end
