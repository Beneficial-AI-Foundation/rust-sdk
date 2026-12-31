# Evidence for the external models (plan steps S08–S09, S26–S27) and the Phase 2 test map (S34)

`formal/trusted/Rmcp/TypesExternal.lean` and `FunsExternal.lean` model every external of the
translation, i.e. every type and function that Charon did not translate: those of other crates
and of the standard library, and the opaque `rmcp` items (the four `prim` functions and
`RequestStateCodec::now_ms`); 41 externals, inventory in the S04a evidence (git history at 223ff12). Since
S08–S09 **they declare no axiom**: each type is a `structure`, each function a definition with
the generated name and signature, keeping the template's `@[rust_type]` or `@[rust_fun]`
attribute where it has one (the five opaque `rmcp` functions have none). What the models
cannot compute is an `opaque` constant, which adds no axiom (`#print axioms` does not list it):

| Opaque constant | Stands for | Why it is not computed |
|---|---|---|
| `ExtModel.hmacSha256 : List U8 → List U8 → Array U8 32` | HMAC-SHA256 (RFC 2104, FIPS 180-4) | correctness of the `hmac`/`sha2` crates is out of scope (plan Section 4) |
| `ExtModel.sipHash13 : U64 → U64 → List U8 → U64` | SipHash-1-3 of `DefaultHasher` | no statement depends on hash values (`HashMap::get` is modelled without hashing) |
| `ExtModel.nowMs : I64` | the clock reading of `now_ms` | not a function of anything the model has |
| `ExtModel.SerdeJsonErrorImpl : Type` | the boxed content of `serde_json::Error` | never inspected. Until translation patch 03 an `opaque` type, never created; since then (reviewed and signed off by the spec owner 2026-11-24) a `def` over the opaque carrier `ExtModel.SerdeJsonErrorImplCarrier` (below), known to be inhabited, which may occur only inside the opaque outcome `ExtModel.serdeJsonFromSlice` |
| ~~`ExtModel.SerdeJsonValue : Type`~~ (removed by translation patch 09, human decision YD1) | `serde_json::Value` (Phase 2, S26/S27) | until patch 09 the translated code only moved values of this type; since then `Value` is an inductive mirror of the Rust enum (section "`_meta` helper externals") |
| `ExtModel.randomState : RandomState` (translation patch 03, signed off 2026-11-24) | the keys `HashMap::new` stores (`RandomState::new`) | random per thread and incremented per map in Rust; no model hashes for a lookup |
| `ExtModel.serdeJsonFromSlice` (translation patch 03, signed off 2026-11-24) | the outcome of `serde_json::from_slice::<T>` | depends on the caller's `Deserialize` impl and the `serde_json` parser, not translated |
| `ExtModel.SerdeJsonErrorImplCarrier : NonemptyType` (translation patch 03, signed off 2026-11-24) | the carrier of `ExtModel.SerdeJsonErrorImpl` | not inspected; nonempty so that `serdeJsonFromSlice` can return `Err` |
| `ExtModel.f64IntegralToI64`, `ExtModel.decodeImplementation`, `ExtModel.decodeClientCapabilities`, `ExtModel.encodeImplementation`, `ExtModel.encodeClientCapabilities` (translation patch 09, human decision YD1) | the integer of an integral float; the derived serde (de)serializers of `Implementation` and `ClientCapabilities` on a `Value` | `F64` is opaque (float rule); the derived serde code is not translated; their facts are explicit premises only (section "`_meta` helper externals") |

This follows the human decision of 2026-11-23 to convert every placeholder axiom into a
definition (plan Section 4). Because there is no axiom, the consistency models of the earlier
design (`formal/proofs/Proofs/Consistency/`) are unnecessary: a definition cannot prove `False`, and
`trusted/axioms.lock` stays empty. The Base64 laws that the plan expected as axioms are theorems
(`formal/proofs/Proofs/External/Base64.lean`). What remains to be trusted about each model is
that it describes the Rust function; the source each one encodes is cited below (and in its
docstring), and the Rust tests that exercise it are listed. The tests catch a mismatched model;
they are not a proof. All tests named in the Phase 1 sections are in the crate's own test modules
and run with
`cargo test -p rmcp --no-default-features --features request-state --lib model::request_state`
(the Phase 2 map below records its own commands).

Source paths: `rust-src` is
`library/` of the pinned toolchain `nightly-2026-11-25` (since the Aeneas upgrade of 2026-11-29;
`nightly-2026-09-17` from the Aeneas upgrade of 2026-11-24, `nightly-2026-06-01` before; each run
recorded below states its toolchain, the Phase 1 runs used `nightly-2026-06-01`); crate paths are
in
`~/.cargo/registry/src/index.crates.io-*/`, at the versions pinned by
`scripts/aeneas-translate.sh` (`hmac 0.13.0`, `sha2 0.11.3`, `base64 0.23.1`, `digest 0.11.3`,
`zeroize 1.9.2`, `chrono 0.4.46`, `serde_json 1.0.158`; plan Section 4), and std's
`hashbrown 0.17.1` per the toolchain's `library/Cargo.lock`. Test files: `wire` = `crates/rmcp/src/model/
request_state_wire.rs`, `codec` = `crates/rmcp/src/model/request_state.rs`, both in the patched
copy (patch 01 on origin/main 7caec76, `formal/trusted/patches/01-request-state-wire.patch`, D2
fallback 2026-11-23): `request_state_wire.rs` and every test named here that the patch adds exist
only there, so run the command above in `.llbc/work/crates/rmcp` after
`scripts/apply-patches.sh` (as `patched-tests.yml` does).

## HMAC (`prim::hmac_sha256`, `prim::hmac_sha256_verify`)

- **Model.** `hmac_sha256 k m = ok (hmacSha256 k m)`; `hmac_sha256_verify k m t = ok (t =
  hmacSha256 k m)` as byte lists.
- **Source.** `Hmac::<Sha256>::new_from_slice` returns `Ok` for every key length
  (`hmac-0.13.0/src/block_api.rs` lines 53–69, key reduced by `get_der_key`), so the `expect`
  never panics. `Mac::verify_slice` (`digest-0.11.3/src/mac.rs` lines 139–146) returns `Err`
  when `tag.len() != 32` and otherwise compares in constant time (timing not modelled).
- **Tests.** `wire::rfc4231_hmac_sha256_vectors` (RFC 4231 cases 1–7 through both functions,
  flipped tag rejected, case 5's truncated tag rejected by `verify`);
  `wire::hmac_sha256_verify_rejects_wrong_length_tags` (empty, 31-byte and 33-byte tags
  rejected; empty key accepted); `wire::transcripts_match_incremental_hmac`;
  `codec::rs1_known_answer_is_unchanged`, `codec::rs2_known_answer_matches_wire_specification`;
  `wire::s16_prim_rfc4231_verify_accepts_only_the_exact_tag` (S16: for RFC 4231 cases 1–4, 6,
  7 only the exact tag is accepted; prefixes, an extension, flipped bytes and the other
  cases' tags are rejected).
- **Stated exception (not modelled).** SHA-256 finalisation computes the bit length as a `u64`
  (`sha2-0.11.3/src/block_api.rs` line 66), which overflows (a panic under `overflow-checks`)
  when the hashed input reaches `2^61` bytes: for a message of at least `2^61 − 64` bytes (inner
  hash of the 64-byte key block and the message) and for a key of at least `2^61` bytes
  (`get_der_key`, `hmac-0.13.0/src/utils.rs` lines 9–32, hashes a key longer than 64 bytes).
  Both lie outside the size convention of `FunsExternal.lean` (no claim about inputs of at least
  `2^61` bytes; unreachable on `x86_64`, whose address space is at most `2^57` bytes).
- **Not established.** That `hmacSha256` is HMAC-SHA256; cryptographic security; constant time.

## Base64url without padding (`prim::b64_encode_into`, `prim::b64_decode`)

- **Model.** Concrete encoder `ExtModel.b64` and strict decoder `ExtModel.b64Decode` over
  `List U8`. `b64_encode_into x out` appends the symbols of `b64 x` to `out` (subject to the
  `String` limit below); `b64_decode x = ok (b64Decode x)`.
- **Source.** `URL_SAFE_NO_PAD = GeneralPurpose::new(&alphabet::URL_SAFE, NO_PAD)`
  (`base64-0.23.1/src/engine/general_purpose/mod.rs` line 472); `URL_SAFE` alphabet
  `A–Z a–z 0–9 - _` (`src/alphabet.rs` lines 259–262); `NO_PAD` = no padding on encode and
  `DecodePaddingMode::RequireNone` (lines 499–501); `decode_allow_trailing_bits = false` by
  default (line 341). Decoding: `decode_helper` and `complete_quads_len`
  (`src/engine/general_purpose/decode.rs`; `=` is not in the decode table, so it is
  `InvalidByte` in a non-final quad) and `decode_suffix`
  (`src/engine/general_purpose/decode_suffix.rs`: padding rejected under `RequireNone`, one
  leftover symbol is `InvalidLength`, set trailing bits are `InvalidLastSymbol`).
  Encoding: `Engine::encode_string` (`src/engine/mod.rs` lines 188–201) through
  `ChunkedEncoder` (`src/chunked_encoder.rs`, 768-byte chunks, `push_str` of ASCII).
- **Proved** (`formal/proofs/Proofs/External/Base64.lean`): `b64Decode (b64 x) = some x`;
  `b64Decode s = some y ↔ b64 y = s` (so padding, foreign bytes, length `≡ 1 (mod 4)` and
  non-canonical trailing bits are rejected); every output byte is in the URL-safe alphabet (in
  particular never `.`); `(b64 x).length = (4n + 2) / 3`, `≤ Defs.Wire.b64Len n`, with equality
  when `3 ∣ n`; the RFC 4648 Section 10 vectors and every case of the Rust tests below, by
  `decide` (kernel evaluation, no `native_decide`).
- **Tests.** `wire::rfc4648_base64url_vectors`, `wire::base64url_alphabet_and_append`,
  `wire::base64url_decode_is_strict`, `wire::base64url_roundtrip` (all 256 prefixes of
  `0..=255`, alphabet and round trip), `wire::b64_len_matches_encoder_output_length`;
  `codec::non_base64_sections_are_invalid_encoding`,
  `codec::parser_rejects_invalid_tokens_and_unavailable_keys`; added by S16 (their cases are
  not, in general, proved by `decide` above): `wire::s16_prim_rfc4648_sec10_padded_forms_rejected`,
  `wire::s16_prim_rfc4648_standard_alphabet_rejected`,
  `wire::s16_prim_rfc4648_noncanonical_trailing_bits_rejected`.
- **Not established.** That the crate has no bug outside the tested inputs (the model is the
  RFC 4648 definition; the tests compare the crate with it on the vectors).

## Differential check (Base64url and UTF-8)

(The subdirectory `differential/metadata-resolver/` is a different check, Rust against Rust:
translation patch 05 against the original code; see "Address-policy externals".)
`differential/` compares the Lean models with the Rust crates line by line, outside any build or
CI job: `Diff.lean.in` (run with `lake env lean --run`; the extension keeps it out of the
`formal/` source checks, since it needs a root-level `main`) prints the results of
`b64_encode_into`, `b64_decode`, `String::from_utf8` (with `as_bytes`) and `as_bytes` of Lean
strings; `rdiff/` (`base64 = "=0.23.1"`, std) prints the same for `URL_SAFE_NO_PAD.encode_string`
(into an empty and a non-empty `String`), `URL_SAFE_NO_PAD.decode`, `String::from_utf8` and
`String::as_bytes`; `gen.py` writes the inputs with seed `random.Random(20261123)` (random byte
strings, mutated encodings with padding, foreign bytes, wrong lengths and non-canonical trailing
symbols, random and adversarial UTF-8 including overlong forms, surrogates, code points above
`U+10FFFF` and truncations) and, for the long inputs added in fix round 3, a second stream
`random.Random(20261124)`: encodings of byte strings around the 768-byte chunk of
`ChunkedEncoder` and its double (lengths 760–776 and 1530–1544), of 2300–2309 and 2990–3010
bytes (several chunks), and around the 24-byte (32-symbol) steps of the encoder's fast loop
(`24k − 1`, `24k`, `24k + 1` for `k` = 1..11), each with random, all-`0xff` and all-zero
content; and decoder inputs of up to 400 symbols (encodings of 1–300 bytes, past the decoder's
32-symbol unrolled steps), valid, with padding, an extra or a missing symbol, a changed last
symbol (trailing bits), and a foreign byte replacing or inserted at a position among the last 40
symbols. `run.sh` adds exhaustive ranges (every byte string of length ≤ 3 encoded; every byte
string of length ≤ 2 and every 3-byte string with a lead byte ≥ `0x80` through `from_utf8`). It
copies `rdiff/` into the scratch directory and builds it there with `cargo build --locked` from
the committed `rdiff/Cargo.lock` (`base64 0.23.1`, crates.io checksum), so it writes nothing in
the source tree, and records the `cargo`, `rustc` and `python3` versions in
`<scratch>/toolchain.txt`. The script is archived in git history at 9047c72; to re-run it,
restore it and then, from the repository root, after `cd formal && lake build RmcpExternal`:

```
git checkout 9047c72 -- formal/trusted/evidence/differential
formal/trusted/evidence/differential/run.sh formal <new scratch directory>
```

Result (2026-11-23, S08/S09 fix round 3, models of this change; `cargo 1.92.0`, `rustc 1.92.0`,
`Python 3.11.8`, Lean `v4.31.0`): 25,682,976 comparisons, 0 mismatches (`enc_prefix` 10,576;
`dec` 261,694; `utf8` 93,286; `cps` 20,011; `enc_exh` 16,843,009; `utf8_exh` 8,454,400); about
2 minutes. Like the tests, it catches a mismatched model on the inputs it tries; it is not a
proof.

What the check executes: `lake env lean --run` runs the models as compiled code, not their
kernel definitions. For the UTF-8 models this matters: `String.fromUTF8?` (through
`String.validateUTF8`, `@[extern "lean_string_validate_utf8"]`), `String.toByteArray`
(`@[extern "lean_string_to_utf8"]`) and `String.utf8ByteSize` are executed by the C
implementations of the Lean runtime, so the UTF-8 comparisons test that runtime code against
Rust, and say something about the Lean definitions the proofs use only through Lean's own
trust that its runtime implements them. The kernel-level facts are the theorems of
`formal/proofs/Proofs/External/String.lean` (for example `strOfBytes?_eq_some_iff`). The Base64
models use no `extern` string function; they run as code compiled from their list definitions,
with `Nat` and bit-vector arithmetic through the runtime's own implementations, so they too are
tested as compiled code (their laws are the theorems of `Proofs/External/Base64.lean`).

## Standard library

Line numbers in this table and the Phase 2 table below are those cited when the models were
written (`rust-src` of `nightly-2026-06-01`); the current citations, re-checked against
`nightly-2026-09-17` in the Aeneas upgrade of 2026-11-24 (lead decision N9), are those in the
docstrings of `formal/trusted/Rmcp/FunsExternal.lean`, which are authoritative; since the Aeneas
upgrade of 2026-11-29 they are those of `nightly-2026-11-25` (human decision AU2; see "Citation
re-check of the Aeneas upgrade of 2026-11-29" at the end). The tables of the later sections
(translation patches 03–10) give the line numbers of `nightly-2026-09-17`, at which they were
written; they are kept as history, and the docstrings are authoritative there too. Rows marked
"moved" are no longer project models: since that upgrade the Aeneas library defines them (lead
decision N8; the upgrade review found the semantics identical); the row is kept as history.

| External | Model | Source (`rust-src`) | Tests |
|---|---|---|---|
| `Borrow::borrow` (blanket) — **moved to the Aeneas library** (N8) | identity | `core/src/borrow.rs` 214–216 | through `HashMap::get` below |
| `Option::ok_or` — **moved to the Aeneas library** (N8) | `Some v ↦ Ok v`, `None ↦ Err e` | `core/src/option.rs` 1334–1339 | `codec::non_base64_sections_are_invalid_encoding` |
| `Option` `Default` | `None` | `core/src/option.rs` 2313–2315 | (non-target) |
| `Result::is_err` | `true` iff `Err` | `core/src/result.rs` 646–648 | `codec::maximum_length_kid_roundtrips_and_oversized_wire_kid_is_rejected` |
| `Result::map_err` — **moved to the Aeneas library** (N8) | `Err e ↦ Err (op e)` via `FnOnce` | `core/src/result.rs` 962–970 | `codec::parser_rejects_invalid_tokens_and_unavailable_keys` (non-UTF-8 kid) |
| `&[T]` `Default` | empty slice | `core/src/slice/mod.rs` 5637–5639 | (non-target) |
| `str::len` | byte count (any `Str`) | `core/src/str/mod.rs` 153–155 | `wire::check_kid_len_counts_utf8_bytes`, `codec::constructor_invariants_are_enforced` |
| `str::as_bytes` | same bytes (any `Str`) | `core/src/str/mod.rs` 498–501 | every `codec` open test |
| `String::with_capacity` | `""`; panic if `> isize::MAX` | `alloc/src/string.rs` 493–495; `alloc/src/raw_vec/mod.rs` 446–482 (`try_allocate_in`), 896–902 (`layout_array`) | `codec::rs1_known_answer_is_unchanged`, `codec::rs2_known_answer_matches_wire_specification` |
| `String::push_str` | append; `fail undef` on non-UTF-8 `Str`; panic beyond `isize::MAX` | `alloc/src/string.rs` 1110–1112; `raw_vec/mod.rs` 502–533 | same |
| `String::push` | append char; panic beyond `isize::MAX` | `alloc/src/string.rs` 1425–1435 | same |
| `String::as_bytes` | UTF-8 bytes; `fail` above `Usize.max` (no Rust `String`) | `alloc/src/string.rs` 1454–1456 | `codec::rs2_roundtrips_with_associated_data_and_ttl` |
| `String::from_utf8` | `Ok s` iff bytes are `utf8 s`, else `Err {bytes}` | `alloc/src/string.rs` 569–574 | `codec::parser_rejects_invalid_tokens_and_unavailable_keys` (kid `[0xff]` ↦ `InvalidKeyId`) |
| `String` `PartialEq::eq`, `Eq::assert_fields_are_eq`, `Clone` | equality; `()`; identity | `alloc/src/string.rs` 350, 2364–2366 | through `HashMap::get` |
| `String` `Hash::hash` | write bytes, then `0xff` | `alloc/src/string.rs` 2740–2742; `core/src/hash/mod.rs` 550–553, 862–866; for `DefaultHasher`: `std/src/hash/random.rs` 135–137 → `core/src/hash/sip.rs` 237–239 → override 303–308 (`write(bytes); write_u8(0xFF)`), `write_u8` not overridden (note at 248) so default `write(&[i])` (`core/src/hash/mod.rs` 362–364) | (unused by the `get` model) |
| `Vec::is_empty` — **moved to the Aeneas library** (N8) | `len == 0` | `alloc/src/vec/mod.rs` 3085–3087 | `codec::pinned_tokens_and_open_results_are_unchanged` (case `rs1 ring no fallbacks: UnknownKeyId`) |
| `RandomState` (type, `Clone`, `build_hasher`) | `{k0, k1}`; identity; keys + empty stream | `std/src/hash/random.rs` 34–38, 83–85 | — |
| `DefaultHasher` (type, `write`, `finish`) | keys + written bytes; append; `sipHash13` | `std/src/hash/random.rs` 94, 125–142 | — |
| `HashMap` (type), `HashMap::get` | association list; first entry with an equal key | `std/src/collections/hash/map.rs` 246–251, 1035–1041; hashbrown 0.17.1 `src/map.rs` (`get`, `Equivalent`) | `codec::rotation_keeps_previous_rs2_key_verifiable` (found and `UnknownKeyId`), `codec::multiple_legacy_fallbacks_are_supported`, `codec::kid_is_authenticated_even_when_ids_share_key_bytes`; with `Q = str`: `f15_completion_context` |
| `HashMap` `Clone` | clone builder, allocator, entries | `map.rs` 1438–1440; hashbrown `impl Clone for HashMap` | (non-target) |
| `Duration`, `FromUtf8Error`, `serde_json::Error` (types) | fields `{secs, nanos}`; `{bytes}` (the `error: Utf8Error` field is not modelled); `{err}` with opaque content | `core/src/time.rs` 81–84; `alloc/src/string.rs` 391–394; `serde_json-1.0.158/src/error.rs` 17–22 | — |

`String` conventions (in `FunsExternal.lean`'s module docstring): out-of-memory is not
modelled (plan Section 4, unlimited memory); growth beyond `isize::MAX` bytes is the
deterministic "capacity overflow" panic and is `fail panic`; a panic that depends on the
capacity history (amortized doubling past `isize::MAX` while the length still fits) is not
modelled. Hence `ok` from a `String` model means "returns, or aborts or panics for memory
reasons": out of memory, or `RawVec::grow_amortized` requesting
`max(2·cap, len + additional)` above `isize::MAX` when the capacity is already above
`isize::MAX / 2`. A Lean `String`, like a Rust `String`, is always valid UTF-8 (`String.isValidUTF8`),
and `ExtModel.strOfBytes?` accepts exactly the encodings of Unicode scalar values (Lean
`String.fromUTF8?`), the set Rust's `core::str::from_utf8` accepts.

`HashMap::get` without hashing: hashbrown's `get` returns `None` on an empty table and otherwise
probes the entries whose hash matches `hash(k)`, comparing with `k == key.borrow()`. For a
`Hash`/`Eq` pair that agree (required by the `HashMap` documentation) the probe finds the entry with
an equal key, whatever the hash values. The instances that occur are `K = String` with `Q = String`
(blanket `Borrow`, six call sites) and with `Q = str` (`Borrow<str> for String`, with `Hash` and
`Eq` of `str`; F03 `CompletionContext::get_argument`): `String` and `str` equality are byte equality
(`alloc/src/string.rs` 354; `core/src/str/traits.rs` 28–33, 37), `Hash for String` is
`(**self).hash(hasher)` (`alloc/src/string.rs` 2849–2854), i.e. `Hash for str`, which writes the
bytes (`core/src/hash/mod.rs` 863–867), and `Borrow<str> for String` returns the same bytes
(`alloc/src/str.rs` 239–244; `rust-src` of `nightly-2026-11-25`), so they agree. The model is
faithful for `Hash`/`Eq` instances that agree and do not fail. With `Q = str` each compared key is
borrowed through the `Borrow<str>` model, which is `String.as_bytes` and fails for a Lean `String`
of more than `Usize.max` bytes, which no Rust `String` is (size convention, as M13/M14). It returns
the first entry with an equal key, which is the Rust result when keys are pairwise distinct; that
invariant is not in the type (a generic `clone` could not preserve it). Distinctness (`Nodup` of the
keys) is needed only to identify *which* value is returned: `find` returns `some` exactly when an
equal key exists, with or without duplicates. Statements at S12 should therefore assume `Nodup` only
where they name the value, not where they only need "found" or "not found":
`Proofs.External.HashMap.find?_key_isSome_iff` (found exactly when `k` is a key) and
`find?_key_of_not_mem` have no `Nodup` premise; `find?_key_of_mem` uses it to name the value.

## `zeroize`

| External | Model | Source (`zeroize-1.9.2/src/lib.rs`) |
|---|---|---|
| `Zeroizing<Z>` (type) | `{inner : Z}` | 582–584 (`repr(transparent)` tuple struct) |
| `Zeroizing::new` | wrap | 599–601 |
| `Zeroizing` `Clone` | wrap a clone | 606–608 |
| `Zeroizing` `Deref` | the inner value | 634–636 |
| `Zeroize` for `Z: DefaultIsZeroes` | `Z::default()` | 282–284 (`volatile_write(self, Z::default())`) |
| `Zeroize` for `Vec<Z>` | zeroize each element, result empty | 505–516 (spare capacity, `iter_mut().zeroize()`, `clear()`) |

Tests: every keyring test of `codec` goes through `Zeroizing::deref` (`two_key_ring`,
`rotation_keeps_previous_rs2_key_verifiable`, ...). **Not established:** zeroisation on drop
(the `Drop` impl has no counterpart in a value model; plan Section 4) and the volatile writes.

## Clock (`RequestStateCodec::now_ms`)

- **Model.** `ok nowMs`, an opaque constant (`chrono::Utc::now().timestamp_millis()`,
  `codec` lines 729–731; lines 733–735 since translation patch 03).
- **Environmental assumption (stated exception, not modelled).** `Utc::now` panics if the
  system clock is before 1970 or outside chrono's range (`chrono-0.4.46/src/offset/utc.rs`
  lines 96–98: `expect("system time before Unix epoch")`, `DateTime::from_timestamp(..)
  .unwrap()`); the model assumes the clock is in range.
- **Limitation.** One constant cannot express that two readings differ, and it makes every
  function that reads the clock pure. The callers of `now_ms` are `open` and `open_with`, which
  are translated (`formal/translation/Rmcp/Funs.lean`, `open_with` and `open`) but are not
  targets, and `seal_with`, which was excluded from the translation (Charon `exclude`, B13) until
  translation patch 03 (2026-11-24, signed off) and is now translated, with `seal` calling it;
  `open_json`/`open_json_with` (translated since patch 03) read it through `open_with`. (Since
  2026-11-24/25 `open`, `open_with` (R07, R08) and `seal`, `seal_with`, `open_json`,
  `open_json_with` (R09, R10, R13, R14) are specification targets under the review rule below.)
- **Review rule.** No spec statement mentions the functions
  `rmcp.model.request_state.RequestStateCodec.now_ms`, `…RequestStateCodec.open`,
  `…RequestStateCodec.open_with`, `…RequestStateCodec.open_json`,
  `…RequestStateCodec.open_json_with`, `…RequestStateCodec.seal` or
  `…RequestStateCodec.seal_with` (a variable named `now_ms`, such as the time parameter of E01
  `open_authenticated_body`, is not covered); statements about
  opening use `open_at`, and about sealing `seal_at` (or its `Defs` model `sealAt`), with an
  explicit `now` (also in `STATUS.md` at 9047c72). Exceptions (human decisions 2026-11-24,
  extended by the spec owner 2026-11-25), as worded in `formal/docs/TRUSTED_BASE.md`, "Review
  rules": the spec theorems of the public `open`, `open_with`, `open_json`, `open_json_with`, `seal`
  and `seal_with`, their restatements and the corollaries `open_with_spec_of_length_le`,
  `seal_with_spec_of_length_le` and `seal_spec_of_length_le`, with the postconditions
  `resultBytes result = openAt … ExtModel.nowMs.val` (`open`/`open_with`); the error of
  `openAt … ExtModel.nowMs.val` unchanged, otherwise the `ExtModel.serdeJsonFromSlice` outcome
  for the opened payload with `Err` mapped to `Deserialization` (`open_json`/`open_json_with`);
  and `sealAt … ExtModel.nowMs.val = some (ExtModel.utf8 result)` (`seal`/`seal_with`; `sealAt`
  is the `Defs.CodecState` model of the private `seal_at`, human decision 2026-11-25, replacing
  the earlier wording "the result of the translated `seal_at` at `ExtModel.nowMs`"); their
  docstrings state the one-reading caveat and the inherited exceptions. Besides these, only the
  model's own spec theorem `model.request_state.RequestStateCodec.now_ms_spec` (postcondition
  `result = ExtModel.nowMs`; human decision 2026-11-25) names `now_ms` and `ExtModel.nowMs`; no
  other statement names `ExtModel.nowMs`, and no statement relates two readings. The internal statements of `seal_at`
  (R10a) and of its round trip with `open_at` (R10b) use explicit times.
- **Tests.** `codec::within_ttl_opens`, `codec::past_ttl_is_expired` (through `open`).

## Phase 2 externals (plan steps S26–S27)

The Phase 2 translation (plan step S21) added 26 external functions and 6 external types,
first as `opaque` placeholders that asserted nothing. S26/S27 (stage 1) replaced each by the
model below (plan Section 18); all are definitions, `structure`s or inductive types, and the only
new `opaque` constant is the carrier `ExtModel.SerdeJsonValue`. Sources are `rust-src` of the
pinned toolchain `nightly-2026-11-25` (read in
`~/.rustup/toolchains/nightly-2026-11-25-aarch64-apple-darwin/lib/rustlib/src/rust/library/`;
`nightly-2026-09-17` from the Aeneas upgrade of 2026-11-24 to that of 2026-11-29, and
`nightly-2026-06-01` before). The line numbers in the table
below are those of `nightly-2026-06-01`, except the `RangeInclusive::contains` row; the current
citations are in the docstrings of `formal/trusted/Rmcp/FunsExternal.lean` (see the note above
the Standard library table).
The model laws (plan Section 18, "Evidence" column): 43 statements, signed off by the spec owner on
2026-11-23, proved (`formal/proofs/Proofs/External/{String,Option,Std,IntParse,Net}.lean`) and
restated in `formal/specs/Specs/External.lean` (Phase 2 part; since 2026-11-24 in
`formal/proofs/Proofs/Internal/External.lean`). **The differential programs of plan
Section 18 were not built: stage 3 was dropped by human decision on 2026-11-23.** The
reproducible evidence for these models is the cited `core`/`alloc` source and (after stage 6)
the proved laws. The spot checks below are unrecorded scratch runs, with no committed harness or
command; they are not reproducible evidence. Phase 2 adds no Rust test to the SDK source (human
decision H3, plan Section 19; the test-only patch 02 adds `#[cfg(test)]` tests to the patched
copy only, S34); the existing upstream tests per target are mapped in "Phase 2
boundary cases: upstream-test map (S34)" below.

New trusted helper definitions (namespace `ExtModel`, in `formal/trusted/Rmcp/`, part of the
trust base like the models that use them): `IntErrorKind` (the six variants of
`core::num::IntErrorKind`), `decDigit?` (value of an ASCII decimal digit), `i64DigitLoop` (the
digit loop of `from_ascii_radix`, radix 10), `i64FromAscii` (sign handling and the loop),
`sliceEq` and `sliceEqSameLength` (element-wise slice equality through `PartialEq`), `beNat`
(big-endian value of a digit list in a base), `ipv4Nats` and `ipv6Nats` (the octets or segments
of an address as natural numbers). The opaque carrier `SerdeJsonValue` is listed above (removed
by translation patch 09).

### Strings and `Arc`

| External | Model | Source (`rust-src`) |
|---|---|---|
| `str` `PartialEq::eq` | byte-list equality (any `Str`) | `core/src/str/traits.rs` 29–31; `core/src/slice/cmp.rs` 14–29 |
| `String` `Deref<str>` | the UTF-8 bytes (the model of `String::as_bytes`) | `alloc/src/string.rs` 2835–2837 |
| `Arc<T>` (type) | `{data : T}` (reference counts, pointer and allocator not modelled) | `alloc/src/sync.rs` 269–276, `ArcInner` 388–397 |
| `Arc` `Deref` | projection `data` | `alloc/src/sync.rs` 2443–2445 |
| `Arc` `PartialEq::eq` | `data == data` through `T`'s instance | `alloc/src/sync.rs` 3580–3582, 3529–3533 |

- **Stated exception.** For `T: Eq`, Rust's `Arc` equality is `ptr::eq(..) || **self ==
  **other` (`sync.rs` 3548–3552). The model has no pointers and always compares the values; the
  two agree whenever `T`'s equality is reflexive and does not fail; `Eq` asks for reflexivity
  (`core/src/cmp.rs` 280–289; `MarkerEq`, `alloc/src/rc.rs` 2615–2617); `str`, the only
  instance, has both.
- **Planned evidence.** Laws in `Proofs/External/String.lean` (stage 2); the Phase 1 string tests
  above (`String` models) cover `as_bytes`, which `Deref<str>` reuses.

### `Option`, `Result`, slices, ranges, `MaybeUninit`

| External | Model | Source (`rust-src`) |
|---|---|---|
| `Option::or_else` | `Some x ↦ Some x`, `None ↦ f()` via `FnOnce` | `core/src/option.rs` 1644–1655 |
| `Option` `PartialEq::eq` | case split, `Some l, Some r ↦ l == r` | `core/src/option.rs` 2440–2449 |
| `Result::ok` | `Ok x ↦ Some x`, `Err _ ↦ None` | `core/src/result.rs` 708–717 |
| `slice::first` | head or `None` | `core/src/slice/mod.rs` 155–157 |
| `slice::strip_suffix` | `as_slice`, `split_at(len − n)`, `tail == suffix` | `core/src/slice/mod.rs` 2719–2733 |
| `[T] == [U; N]` | `false` unless length `N`, else element-wise `ne` loop | `core/src/array/equality.rs` 48–53, 10–12, 143–145; `core/src/slice/mod.rs` 851–861 (`as_array`); `core/src/slice/cmp.rs` 125–140 |
| `SlicePattern::as_slice` for `[T; N]` | the same elements as a slice | `core/src/slice/mod.rs` 5678–5680 |
| `RangeInclusive::contains` | `start <= item`, then `item <= end` (`item < start` if exhausted, i.e. empty; changed in the Aeneas upgrade, human decision 2026-11-24; one fresh review of model and laws: model exact, one blocking finding (a dropped restatement) fixed; laws re-signed 2026-11-24; up to `nightly-2026-06-01`: `item < end`), short-circuit | `core/src/ops/range.rs` 539–545, 886–900, 1142–1157 (`nightly-2026-09-17`) |
| `MaybeUninit<T>` (type) | `uninit` or `value v` (the two union fields) | `core/src/mem/maybe_uninit.rs` 355–358 |

- **Stated exceptions.** The `BytewiseEq` specializations of slice and array equality
  (`slice/cmp.rs` 146–160, `array/equality.rs` 152–158) compare bytes instead of calling `ne`;
  for the types they apply to (`u8`, `u16` here) `ne` is the negation of byte equality and does
  not fail, so the result is the same. `MaybeUninit` is mentioned by no generated definition (it
  occurs in the LLBC, in the signature of `Box::new_uninit`); a partly initialised value is not
  modelled.
- **Spot check (2026-11-23; an unrecorded scratch run with no committed harness or command,
  not reproducible evidence; Lean `#eval` against `rustc +nightly-2026-06-01`, identical
  results):** `strip_suffix(&[13u8])` of `[1, 2, 13]`, `[1, 2]` and `[]`; `[u8] ==
  [u8; 2]` with equal and unequal lengths; `(64..=127).contains` at `127` (fresh, and exhausted
  by iteration in Rust / `exhausted = true` in Lean) and at `63`. **Run on `nightly-2026-06-01`
  only** (the toolchain before the Aeneas upgrade of 2026-11-24). Its exhausted case does not
  separate the old model (`item < end`) from the new one (`item < start`), and on
  `nightly-2026-09-17` iterating `64u8..=127` to the end leaves `128..=127` with
  `exhausted = false` (`core/src/iter/range.rs` about lines 1538–1546), so that Rust state is no
  longer an exhausted range.
- **Vectors separating the old and new `RangeInclusive::contains` model (2026-11-24, verified on
  `rustc +nightly-2026-09-17` by the reviewer of the changed model; Rust state as printed by
  `{:?}`, model `contains core.cmp.PartialOrdU8 …` on `⟨start, end, exhausted⟩`):**
  - `250u8..=255` iterated to the end → state `0..=255 (exhausted)`; `.contains(&3)` = `false`;
    model `⟨0, 255, true⟩` at `3` → `ok false` (the old model, `item < end`, gave `true`).
  - `(64u8..=127).nth(250)` → state `59..=127 (exhausted)`; `.contains(&100)` = `false`; model
    `⟨59, 127, true⟩` at `100` → `ok false` (the old model gave `true`).
- **Planned evidence.** Laws in `Proofs/External/Option.lean` (`Option`, `Result`) and
  `Proofs/External/Std.lean` (slices, ranges), stage 2.

### Integer parsing (`str::parse`, `i64::from_str`, `ParseIntError`)

- **Model.** `str::parse` calls the `FromStr` instance (`core/src/str/mod.rs` 2765–2767).
  `i64::from_str(src) = from_str_radix(src, 10)` (`core/src/num/mod.rs` 1626–1628) `=
  from_ascii_radix(src.as_bytes(), 10)` (1677–1679), transcribed as `ExtModel.i64FromAscii`
  and `ExtModel.i64DigitLoop` (lines 1756–1844): `""` is `Empty`; a lone `+` or `-` is
  `InvalidDigit`; one leading `+`/`-` sets the sign; each further byte must be `0`–`9`
  (`char::to_digit(10)`, `core/src/char/methods.rs` 402–424), else `InvalidDigit`; a value
  leaving `[-2^63, 2^63)` is `PosOverflow` (positive) or `NegOverflow` (negative), the first
  error from the left winning and a bad digit before an overflow at the same position (checked
  loop, 1815–1841; the unchecked loop for at most 15 digits, 1791–1814, cannot overflow).
  `ParseIntError` is `{kind}` (`core/src/num/error.rs` 74–76) and `IntErrorKind` has its six
  variants (93–129). Never panics (radix 10 passes the radix check).
- **Spot check (2026-11-23; an unrecorded scratch run with no committed harness or command,
  not reproducible evidence; the Lean models evaluated with `#eval` and the same inputs run
  through `str::parse::<i64>` compiled by `rustc +nightly-2026-06-01`; identical results):**
  `""` Empty; `"+"`, `"-"`, `"+-1"`, `"--1"`, `" 1"`, `"1 "`, `"٣"` InvalidDigit; `"007"` 7;
  `"-0"` 0; `i64::MAX`, `i64::MIN` accepted; one past each PosOverflow/NegOverflow;
  `"99999999999999999999a"` PosOverflow; `"1a99999999999999999999"` and
  `"922337203685477580a"` InvalidDigit. Two independent reviewers (S26/S27 review round 1) also
  ran scratch comparisons against `rustc +nightly-2026-06-01` with 0 mismatches over 200,026
  inputs, equally unrecorded.
- **Not built (stage 3 dropped, 2026-11-23).** Planned was a differential
  test against `i64::from_str` over a corpus (signs, empty, `+`/`-` alone, leading zeros, both
  bounds and one past each, non-ASCII digits, whitespace) plus 10^6 random strings over
  `[+\-0-9a ]`. The law `model = Defs.parseI64` (`Proofs/External/IntParse.lean`) was deferred
  until after plan step S24, which defines `Defs.parseI64`; it is now proved as
  `I64.Insts.CoreStrTraitsFromStrParseIntError.from_str_eq_parseI64` (signed off at S24, proved
  at incorporation, 2026-11-24).

### IP addresses (`Ipv4Addr`, `Ipv6Addr`)

| External | Model | Source (`core/src/net/ip_addr.rs`) |
|---|---|---|
| `Ipv4Addr` (type) | `{addrOctets : Array U8 4}` | 74–76 (`octets: [u8; 4]`) |
| `Ipv6Addr` (type) | `{addrSegments : Array U16 8}` (stated change of representation) | 168–170 (`octets: [u8; 16]`); `segments` 1495–1510 |
| `Ipv4Addr::octets` | the octets | 668–670 |
| `Ipv4Addr::is_unspecified` | big-endian value `= 0` | 728–730 |
| `Ipv4Addr::is_loopback` | `octets[0] == 127` | 750–752 |
| `Ipv4Addr::is_private` | `[10, ..]`, `[172, 16..=31, ..]`, `[192, 168, ..]` | 781–788 |
| `Ipv4Addr::is_link_local` | `[169, 254, ..]` | 809–811 |
| `Ipv4Addr::is_multicast` | `224 <= octets[0] <= 239` | 1010–1012 |
| `Ipv4Addr::is_broadcast` | big-endian value `= 0xffffffff` | 1032–1034, `BROADCAST` 652 |
| `From<u32> for Ipv4Addr` | big-endian bytes (`from_bits`, `to_be_bytes`) | 1288–1290, 608–610 |
| `Ipv6Addr::segments` | the segments | 1495–1510 |
| `Ipv6Addr::is_unspecified` | value `= 0` (`::`) | 1558–1560, `UNSPECIFIED` 1479 |
| `Ipv6Addr::is_loopback` | value `= 1` (`::1`) | 1582–1584, `LOCALHOST` 1462 |
| `Ipv6Addr::is_multicast` | `segments[0] & 0xff00 == 0xff00` | 1942–1944 |

- **Stated deviation.** Rust stores an `Ipv6Addr` as 16 octets; the model stores the 8 segments
  `segments()` computes from them (a bijection), as plan Section 18 specifies. The translated
  code reads an address only through the four `Ipv6Addr` functions above, so no result depends
  on the representation. The field names `addrOctets`/`addrSegments` avoid the generated names
  of the methods `octets`/`segments`.
- **Spot check (2026-11-23; an unrecorded scratch run with no committed harness or command,
  not reproducible evidence; Lean `#eval` against the same calls compiled by
  `rustc +nightly-2026-06-01`, identical results):** `From<u32>` of `0x7f000001` gives
  `[127, 0, 0, 1]`; the six IPv4 predicates on `127.0.0.1`, `0.0.0.0`, `255.255.255.255`,
  `10.0.0.1`, `172.16.0.1`, `172.32.0.1`, `192.168.1.1`, `169.254.1.1`, `224.0.0.1`,
  `239.0.0.0`, `240.0.0.0`; the three IPv6 predicates on `::1`, `::`, `ff02::1`, `feff::`,
  `::1:0`. Two independent reviewers (S26/S27 review round 1) also ran scratch comparisons
  against `rustc +nightly-2026-06-01` with 0 mismatches (IPv4: 100,586 addresses; IPv6: 100,011
  addresses), equally unrecorded.
- **Not built (stage 3 dropped, 2026-11-23).** Planned was: IPv4 exhaustive
  over all 2^32 addresses for every predicate, `octets` and `from`; IPv6 every listed prefix
  boundary plus 10^6 random addresses; a Cargo program on the pinned nightly and a compiled Lean
  executable in a separate Lake project, comparing per-function digests (plan Section 18, with
  its fallback to an exhaustive Lean proof if the runtime exceeds a few hours).

### Opaque value (`serde_json::Value`)

- **Model (Phase 2 to patch 08).** `def serde_json.value.Value := ExtModel.SerdeJsonValue`, an
  `opaque` type (`serde_json-1.0.158/src/value/mod.rs` 116–176, `pub enum Value`). The targets
  only move values (`ErrorData.data : Option Value`); no model creates, inspects or compares one.
  No evidence is needed beyond that observation (plan Section 18).
- **Since translation patch 09** (human decision YD1, 2026-11-29) `Value` is an inductive mirror
  of the Rust enum, and `Number` one of its private enum `N`; see "`_meta` helper externals"
  below. Moving a value is unaffected: no proof file changed.

## Public `request_state.rs` API externals (translation patch 03, R09–R15)

**Reviewed in two rounds and signed off by the spec owner 2026-11-24** (human decisions: targets
R09–R15, variant A). Translation patch 03 and the removal of eight Charon `exclude` entries make
`seal`, `seal_with` (through the private `seal_at`), `with_rs1_signing`, `with_rs1_fallback`,
`open_json`, `open_json_with` and `new_with_keyring` translate; the externals they newly reach are
modelled below (14 functions, 13 since the Aeneas upgrade of 2026-12-11 dropped the model of the
default `Error::source`, decision AU6; 2 types, 3 `opaque` constants, no axiom). Toolchain: Aeneas
`nightly-2026.11.24-fb44cb4`, `rust-src` of `nightly-2026-09-17`, hashbrown 0.17.1 (the toolchain's
`library/Cargo.lock`), `serde_json 1.0.158` and `serde_core 1.0.230` (both in `PINNED_DEPS`). The
docstrings in `formal/trusted/Rmcp/{Funs,Types}External.lean` are authoritative. Test names are
relative to `model::request_state::tests::` and run with `cargo test -p rmcp --no-default-features
--features request-state --lib model::request_state` on the patched copy (`byte_identity::*` come
from patch 01).

**Opaque constants** (no axiom):
- `ExtModel.randomState : RandomState`: the keys `HashMap::new` stores (`RandomState::new`,
  `std/src/hash/random.rs` 55–76: random per thread, incremented per map). Review rule: no
  statement about its value or about the `hash_builder` of a map built by `HashMap::new`, and no
  statement states or relies on the equality (or inequality) of two maps, or of two codecs
  containing them, built by distinct `HashMap::new` calls: their keys differ on the same thread
  and are independent random keys otherwise (`std/src/hash/random.rs` 71–75).
- `ExtModel.serdeJsonFromSlice {T} : Deserialize T → List U8 → core.result.Result T
  serde_json::Error`: the outcome of `serde_json::from_slice::<T>`; depends on the caller's
  `Deserialize` impl and the `serde_json` parser, not translated (human decision 2026-11-24:
  `from_slice` is `ok` of this outcome). Review rule: a statement may only say that the result of
  `open_json`/`open_json_with` is this outcome for the opened payload, mapped as the Rust code
  maps it; no statement relates two calls of `open_json`/`open_json_with` (or of `from_slice`).
- `ExtModel.SerdeJsonErrorImplCarrier : NonemptyType`: replaces `opaque ExtModel.SerdeJsonErrorImpl
  : Type`, which is now `def … := Carrier.type`, with `Nonempty` instances for it and for
  `serde_json::Error`, so that `serdeJsonFromSlice` can return `Err` (human decision 2026-11-24).

**Types**

| External | Model | Source | Tests |
|---|---|---|---|
| `OccupiedEntry` | `{key, value}` of the slot | `std/src/collections/hash/map.rs` 1977–1984; hashbrown `src/rustc_entry.rs` (`RustcOccupiedEntry {elem, table}`) | `key_rotation::constructor_invariants_are_enforced` (duplicate kid) |
| `VacantEntry` | `{key, inserted : Option V}` (hash and table not stored; the map is rebuilt by the backward function of `entry`) | `map.rs` 1999–2006; hashbrown `src/rustc_entry.rs` (`RustcVacantEntry {hash, key, table}`) | every `new_with_keyring` test below |

**Functions**

| External | Model | Source (`rust-src` nightly-2026-09-17 unless stated) | Tests |
|---|---|---|---|
| `Duration::as_millis` | `secs*1000 + nanos/1_000_000` as `u128` (exact, no overflow) | `core/src/time.rs` 601–604, constants 28, 30 | `key_rotation::rs1_known_answer_is_unchanged`, `key_rotation::rs2_known_answer_matches_wire_specification` (90 s TTL, byte-exact), `ttl::within_ttl_opens`, `ttl::past_ttl_is_expired`, `ttl::ttl_and_associated_data_combine`, `key_rotation::rs2_roundtrips_with_associated_data_and_ttl`, `byte_identity::pinned_tokens_and_open_results_are_unchanged` (TTL tokens of `pinned_cases`); since 2026-11-25 (patch 02, `public_api_boundaries::*`): `seal_at_sub_millisecond_ttl_adds_no_millisecond` (`nanos/1_000_000` truncation below 1 ms), `seal_at_truncates_ttl_to_whole_milliseconds` (`secs*1000 + nanos/1_000_000`), `seal_at_clamps_ttl_milliseconds_to_i64_max` (`Duration::MAX` and exactly `2^64` ms: the `u128` value is not truncated to 64 bits) |
| `str::to_owned` | same bytes as `String`; `fail undef` on non-UTF-8 `Str` | `alloc/src/str.rs` 252–255 | `key_rotation::rolling_migration_is_bidirectionally_compatible`, `key_rotation::multiple_legacy_fallbacks_are_supported` |
| `HashMap::contains_key` | `find` (as for `get`) is `some`; no hashing | `map.rs` 1268–1274; hashbrown `src/map.rs` 1382–1392, `src/lib.rs` 151–159 (`Equivalent`) | `key_rotation::constructor_invariants_are_enforced` (unknown kid in `with_rs1_*`, absent active kid), `key_rotation::rolling_migration_is_bidirectionally_compatible` (known kid in `with_rs1_*`, followed by the `any → false` path only; the `any → true` path after `contains_key` is covered as stated in the `slice::Iter::any` row); since 2026-11-25 (patch 02, `public_api_boundaries::*`): `rs1_builders_report_exact_messages` (unknown kids `"c"`, `""`, `"A"` in both builders: `contains_key` is byte equality, case-sensitive), `new_with_keyring_reports_exact_messages` and `new_with_keyring_checks_faults_in_source_order` (active kid absent), `rs1_builders_keep_fallbacks_unique_and_ordered` (known kids) |
| `HashMap::is_empty` | `entries = []` | `map.rs` 745–747; hashbrown `src/map.rs` 824–826 | `key_rotation::constructor_invariants_are_enforced` (empty keyring) |
| `HashMap::new` (K, V, `RandomState`, `Global`) | empty, `hash_builder := randomState`; OS-RNG panic not modelled | `map.rs` 269–271, 1488–1497; `std/src/hash/random.rs` 55–76; `std/src/sys/random/linux.rs` 166–172 | every `new_with_keyring` test |
| `HashMap::entry` (helper `ExtModel.HashMap.lookupEntry`) | first entry with `stored.eq(key)` → `Occupied {key, value}`, backward = same map; else `Vacant {key, none}`, backward adds `(key, v)` iff `inserted = some v`; `reserve(1)` not modelled | `map.rs` 1012–1014; hashbrown `src/rustc_entry.rs` 35–54 | `key_rotation::constructor_invariants_are_enforced` (duplicate kid → `InvalidKeyring`), `byte_identity::run3_token_matrix_is_unchanged` and `byte_identity::pinned_tokens_and_open_results_are_unchanged` (keyring codecs of `codecs`), `key_rotation::rotation_keeps_previous_rs2_key_verifiable` |
| `VacantEntry::insert` | returns `value`; backward records the final value as `inserted` | `map.rs` 2975–2977; hashbrown `src/rustc_entry.rs` 574–579 | as for `entry` |
| `Hash for str` | write bytes, then `0xff` | `core/src/hash/mod.rs` 865–867 (`write_str`); default `write_str` and the `DefaultHasher` path as for `String` `Hash` | — (instance only required by `contains_key` with `Q = str`; no model hashes) |
| `Borrow<str> for String` | `String` deref (same bytes) | `alloc/src/str.rs` 233–235 | through `contains_key` in `with_rs1_*` |
| `String == str` (`PartialEq<str> for String`) | byte equality of `utf8 self` and `other` | `alloc/src/string.rs` 2740–2742, `impl_eq! { String, str }` 2763 | `key_rotation::multiple_legacy_fallbacks_are_supported`, `key_rotation::rolling_migration_is_bidirectionally_compatible` (the `any → false` path: a new kid is appended); since 2026-11-25 the `any → true` branch (de-duplication when the kid is already in `rs1_fallbacks`; `request_state.rs` lines 404–406 and 436–438 of the repository source, 394–396 and 426–428 of the patched copy: `if !rs1_fallbacks.iter().any(…) { rs1_fallbacks.push(…) }`) is pinned by patch 02's `public_api_boundaries::rs1_builders_keep_fallbacks_unique_and_ordered` (repeated `with_rs1_fallback("b")`, `with_rs1_signing("a")` twice, then `with_rs1_fallback("a")`: the list stays `["b", "a"]`), and the `false` path with order by `rs1_fallbacks_append_in_call_order_and_signing_registers_its_id`; before, only by reading the source and a scratch test |
| `slice::Iter::any` (helper `ExtModel.sliceIterAny`) | call the `FnMut` on `slice[i..]` in order, stop at the first `true`, advance `i` by the consumed count | `core/src/slice/iter/macros.rs` 321–332, instantiated by `iterator!` in `core/src/slice/iter.rs` 140–148 | as for `String == str`, and `with_rs1_signing` in `key_rotation::rolling_migration_is_bidirectionally_compatible` (`any → false` only); since 2026-11-25 the `any → true` branch (de-duplication) is pinned by patch 02's `public_api_boundaries::rs1_builders_keep_fallbacks_unique_and_ordered` (both builders, a kid already in the list; stop at the first `true`), and the in-order `false` path by `rs1_fallbacks_append_in_call_order_and_signing_registers_its_id`; before, only by reading the source and a scratch test |
| `Iterator::any` (default) | `next`/closure loop through `Aeneas.Std.loop`; stated exception: an overridden `try_fold` | `core/src/iter/traits/iterator.rs` 2897–2910 | — (declared by the template; since patch 18 called by `CreateMessageRequestParams::validate_message`, see the model's docstring) |
| `serde_json::from_slice` | `ok (serdeJsonFromSlice inst v)`; stated exceptions: a panicking or non-terminating caller `Deserialize` impl, and a non-deterministic or side-effecting one (global or thread-local state, RNG) | `serde_json-1.0.158/src/de.rs` 2788–2793 | `seal_open_roundtrips_json` (Ok), `key_rotation::serde_is_reached_only_after_integrity_verification` (invalid JSON → `Deserialization`; tampered → integrity error before serde) |

The model of the default `Error::source` (`ok none`, `core/src/error.rs` 111–113), declared by the
template until 2026-12-11 because the `serde_core` error traits have `Error` as supertrait and
called by no generated definition, and its lemma `core.error.Error.source.default_spec` were dropped
in the Aeneas upgrade of 2026-12-11 (human decision AU6): the template no longer declares the
function and nothing else referenced them.

Changed docstrings (facts only): `core.time.Duration` is now read by `seal_at` through
`as_millis`; `std.collections.hash.map.HashMap` lists the called functions and notes that
`new_with_keyring` builds a map; `model.request_state.RequestStateCodec.now_ms` is called by
`seal_with` (hence `seal`) since patch 03 (Source lines 733:4–735:5) and carries the extended
clock rule.

## Phase 2 boundary cases: upstream-test map (S34)

Plan step S34 (plan Sections 21 and 22; human decision H3): for each boundary case of plan
Section 22, the existing upstream Rust tests that exercise it on the target function, either
**direct** (the test calls the target) or **via caller** (the test calls a named caller whose
observed result is determined by the target's result on that input). The Lean proofs cover
every input; these tests are evidence that the translated configuration behaves as the
statements say on the boundary cases, not a proof. Phase 2 adds no Rust test to the SDK source
(H3), and the differential programs were dropped (plan Section 18, amendment). The cases that no
upstream test covered (**uncovered** upstream, 96) or covered only in part (**partial**, 8) are
covered by the test-only patch 02 (`formal/trusted/patches/02-phase2-tests.patch`, human
decision 2026-11-24, H3 follow-up; paragraph "Patch 02" below): the Status column names its test
(`s34_…`, a direct call of the target). **Partial**: only some targets of the row, or some of
the inputs, are exercised by upstream tests. **Equivalent input**: the test uses an input of the
same shape as the listed literal (named).

Paths are relative to `crates/rmcp/`; the number in parentheses is the line of the test function
in the repository's files (upstream `7caec76`; in the patched copy, `model.rs` lines after 19 are
2 higher). Lean regression checks (`decide`, kernel-checked when the module builds):
`Net` = `formal/proofs/Proofs/Defs/Net.lean` lines 221–330 (since 2026-11-26; before the additive change below, 190–299); `Sse` =
`formal/proofs/Proofs/Defs/Sse.lean` lines 272–416; `Methods` =
`formal/proofs/Proofs/Defs/Methods.lean` lines 194–262 (list contents only). No `Defs` regression
check evaluates M01–M14, T04 or T07/T08; `Defs.parseI64` (`formal/specs/Defs/IntParse.lean`
lines 80–89) names the M06 strings in its docstring only. The theorems are in
`formal/proofs/Proofs/Model/` and `formal/proofs/Proofs/Transport/`.

**Runs (2026-11-24).** Toolchain `nightly-2026-06-01` (`rustc 1.98.0-nightly (14210df0e
2026-05-31)`, `cargo 1.98.0-nightly (fbb61be30 2026-05-26)`), the pinned nightly of
`patched-tests.yml`; host `aarch64-apple-darwin` (CI: `x86_64-unknown-linux-gnu`). Run in a
scratch copy of `.llbc/work/` (patch 01 applied; its `Cargo.lock` as checked by
`scripts/aeneas-translate.sh --check-deps`), with a separate target directory and the default
`CARGO_HOME` (CI uses an isolated one). `F` is the translated feature list
`request-state,server,client,client-side-sse,transport-streamable-http-server,`
`transport-streamable-http-client,auth`; every command also passes `--locked
--no-default-features --config profile.dev.overflow-checks=true --config
profile.dev.debug-assertions=true`, as `patched-tests.yml` does.

| Command (in `crates/rmcp`) | Exit | Result |
|---|---|---|
| `cargo test --features "$F,macros" --lib` (the `patched-tests.yml` command) | 0 | 801 passed, 0 failed |
| `cargo test --features "$F,macros" --test test_completion --test test_sampling --test test_task --test test_client_initialization --test test_client_lifecycle_modes --test test_async_rw_max_line_length` | 0 | 12, 36, 8, 4, 16, 7 passed (in that order), 0 failed |
| `cargo test --features "$F,macros,transport-streamable-http-client-reqwest" --test test_custom_headers` | 0 | 39 passed, 0 failed |
| `cargo test --features "$F,macros,transport-streamable-http-client-reqwest" --lib clear_stream_response_pending` | 0 | 2 passed, 868 filtered out |

`patched-tests.yml` runs only the first command: the integration tests (`tests/*.rs`) are not
part of the CI evidence job. Tests marked † need `transport-streamable-http-client-reqwest`,
which is outside the translated configuration: all of `tests/test_custom_headers.rs`
(`required-features` in `Cargo.toml`) and the two `clear_stream_response_pending` tests
(`#[cfg(feature = ...)]`). The target functions themselves carry no `cfg` on that feature.

**Patch 02 (S34, 2026-11-24).** Test-only: it adds 34 `#[test]` functions named
`s34_<id>_<case>`, all inside `#[cfg(test)]` modules (at the end of the existing test modules of
`model.rs`, `model/task.rs`, `async_rw.rs`, `auth.rs` and `client_side_sse.rs`, and a new
`#[cfg(test)] mod phase2_boundary_tests` at the end of `tower.rs`); no non-test line, dependency
or `Cargo.toml` changes. Each test cites its plan Section 22 row and the theorem it mirrors; its
expected values are taken from the signed-off statements and their `Defs` (`Defs.parseI64`,
`Defs.Tower.defaultPort`, the `Defs.Methods` lists, the `Defs.Sse` model and checks, the
`Defs.Net` definitions and checks), not from running the code. The tests call the targets
directly, so they also check the limiter state after a call (T01–T03), which no caller exposes,
and need no feature outside the translated configuration plus `macros`. A test of a feature-gated
item carries the item's `cfg`: `s34_m06_numeric_string_value_boundary_strings` has
`#[cfg(any(feature = "client", feature = "server"))]` and the four `s34_m07_*` tests
`#[cfg(feature = "client")]`, as `numeric_string_value` and `matches_response_id` (`model.rs`
lines 321 and 329 at `7caec76`); the other tests call ungated items or sit in modules gated
already (`transport` and its `async_rw`, `auth`, `client_side_sse`, `tower` modules), so the
crate's tests also compile with `request-state` alone (the Phase 1 evidence command, which the
first version of the patch broke). The limiter tests build every start state field by field
(`s34_limiter`), never through `SseEventSizeLimiter::new`, which no signed-off statement
covers. `scripts/apply-patches.sh` applies it after patch 01 to the copy in `.llbc/work/` only
(file-name order, `patch -p1 -F 0`), so `patched-tests.yml` runs these tests; the SDK sources
stay byte-identical to upstream. Every hunk is at the end of its file, so no translated item
moves. As a test-only patch it is a process exception to the rules of
`formal/trusted/patches/README.md` ("Rules") (plan Section 21, H3), to be recorded in `STATUS.md` at
9047c72, "Documents". No expected value disagreed with the code.

Runs of patch 02 (2026-11-24; same toolchain and host as above; scratch directories, a separate
target directory; `F` as above):

| Command | Exit | Result |
|---|---|---|
| `RMCP_LLBC_DIR=<scratch>/llbcA scripts/apply-patches.sh` (fresh directory) | 0 | applied `01-request-state-wire.patch`, then `02-phase2-tests.patch` (`patch -F 0`; applied again by hand: no fuzz or offset message) |
| `RMCP_LLBC_DIR=<scratch>/llbcA scripts/aeneas-translate.sh --check-deps` | 0 | dependency checks passed; checked `Cargo.lock` |
| in `<scratch>/llbcA/work/crates/rmcp`, with `CARGO_HOME=<scratch>/llbcA/cargo-home` (isolated, as in CI): `cargo test --locked --no-default-features --features "$F,macros" --lib --config profile.dev.overflow-checks=true --config profile.dev.debug-assertions=true` (the `patched-tests.yml` command) | 0 | 835 passed, 0 failed (the 801 above plus the 34 `s34_*`) |
| same directory and flags, `--features request-state` (the Phase 1 evidence configuration) | 0 | 303 passed, 0 failed (10 `s34_*`: M01–M05, M08, M09–M12; M06/M07 and the transport tests are compiled out) |
| same directory and flags, `--features request-state,server,macros` (M06 compiled, M07 not; `request-state,server` without `macros` fails to compile upstream tests in `tool_traits.rs`, independent of patch 02) | 0 | 399 passed, 0 failed (17 `s34_*`, incl. `s34_m06_numeric_string_value_boundary_strings`, no `s34_m07_*`) |
| `rustfmt --check` (`nightly-2026-06-01`, the repository's `rustfmt.toml`) on the six patched files | 0 | no difference |
| mutation: `64..=127` → `64..=126` in `is_disallowed_metadata_ipv4` (scratch copy, then restored), the `patched-tests.yml` command filtered to `s34_` | 101, then 0 | `s34_a02_range_boundaries` fails (`100.127.255.255 must be blocked`), 33 passed; after restoring, 34 passed |
| `DYLD_FALLBACK_LIBRARY_PATH=/usr/lib RMCP_LLBC_DIR=<scratch>/llbcB RMCP_TRANSLATION_DEST=<scratch>/trans scripts/aeneas-translate.sh`, then `diff -r <scratch>/trans formal/translation` | 0, 0 | the translation with both patches is byte-identical to `formal/translation/` (`Funs.lean`, `Types.lean`, the two `External` templates, `translation.json`); `Funs.lean` matches its pin |
| `DYLD_FALLBACK_LIBRARY_PATH=/usr/lib scripts/check-original-linkage.sh <scratch>/link` | 0 | 41, 27, 30, 9 blocks identical |

**Patch 02 extension (2026-11-25): boundary tests of the public `request_state.rs` API R09–R12,
R15.** Human decision 2026-11-25 in the R09–R15 spec cycle (findings sR2-a-2, sR2-b-4, sR3-a-3),
signed off by the spec owner 2026-11-25 with the R09–R15 statements. 12 tests in a new
`mod public_api_boundaries` inside `model::request_state::tests` (gated as the existing tests);
patch 02 now adds 46 tests (34 `s34_*` + 12). Expected values come from the upstream source at
`7caec76` (before patch 03), not from the Lean model (patch header). Each `seal_at` test checks the
token's 8-byte expiry decoded independently of the codec, and opens the token at the expiry
(`Ok`) and one millisecond later (`Expired`, when representable) with the private `open_at`.

| Test (`public_api_boundaries::`) | What it pins | Statement |
|---|---|---|
| `seal_at_sub_millisecond_ttl_adds_no_millisecond` | TTLs of 999 999 ns, 1 ns and 0 add nothing (single key and keyring) | R10a (`sealExpiry`, `durationMillis`) |
| `seal_at_truncates_ttl_to_whole_milliseconds` | 1.5 ms → +1, 1 999 999 ns → +1, 2 s + 999 999 ns → +2000 | R10a |
| `seal_at_clamps_ttl_milliseconds_to_i64_max` | `Duration::MAX`, `i64::MAX + 1` ms, exactly `i64::MAX` ms, exactly `2^64` ms (not truncated to 0) are clamped to `i64::MAX` ms; with `now = i64::MIN`, `Duration::MAX` gives `-1` | R10a |
| `seal_at_rs1_ring_opens_until_expiry` | a keyring sealing `rs1` after `with_rs1_signing` (the `h_rs1` path): `rs1.` token, opens until its expiry, also for a negative clock | R10a, R10b |
| `seal_at_saturates_expiry_at_i64_max` | `now + ttl` saturates at `i64::MAX` (`Duration::MAX`, `now` near `i64::MAX`, zero TTL at `i64::MAX`) | R10a |
| `seal_at_with_negative_now_stores_negative_expiry` | negative and `i64::MIN` clocks store negative expiries (a zero TTL stores `now`) | R10a |
| `seal_at_expiry_landing_on_zero_never_expires` | an expiry of exactly 0 (`now = -1000`, TTL 1 s) never expires (opens at `i64::MIN` … `i64::MAX`) and equals the token sealed without a TTL | R10a, R10b (`Expired` with expiry 0) |
| `new_with_keyring_reports_exact_messages` | exact `InvalidKeyring` texts (empty keyring, duplicate id incl. `Display`, active id absent, empty id, id over 255 UTF-8 bytes counted in bytes: 256 two-byte bytes rejected, 255 accepted) and `KeyTooShort { minimum: 32, actual }` for 31 and 0 bytes | R15 (`KeyringFailure.Describes`, message texts) |
| `new_with_keyring_checks_faults_in_source_order` | per entry: id before key length before duplicate; the first faulty entry stops the loop; after the loop: emptiness, then the active id's validity, then its presence | R15 (`keyringScan`, `keyringCheck`) |
| `rs1_builders_report_exact_messages` | the four texts of `with_rs1_signing`/`with_rs1_fallback` on a single-key codec and for unknown ids `"c"`, `""`, `"A"` | R11, R12 |
| `rs1_fallbacks_append_in_call_order_and_signing_registers_its_id` | fallbacks appended in call order; `with_rs1_signing` sets `Rs1 { key_id }` and registers its id (through the `Debug` output) | R11, R12 |
| `rs1_builders_keep_fallbacks_unique_and_ordered` | no duplicate added by either builder (`any → true` branch), order kept, the last `with_rs1_signing` wins | R11, R12 |

`open_json`/`open_json_with` (R13, R14) get no new test (the existing `seal_open_roundtrips_json`
and `serde_is_reached_only_after_integrity_verification` cover both outcomes). Models newly
backed by these tests: `Duration::as_millis`, `HashMap::contains_key`, `String == str` and
`slice::Iter::any` (rows above), and the error paths of `HashMap::entry`/`is_empty`.

Runs (2026-11-25; reported by the test writer and the lead, same toolchain and command as above;
not re-run for this record):

| Command | Result |
|---|---|
| the `patched-tests.yml` command on the copy with patches 01, 02, 03 | 847 passed, 0 failed (835 + 12) |
| the same on the copy with patches 01, 02 (no patch 03; patch 03 is behaviour-preserving and changes only the bodies of `seal_at` and `open_json_with`) | 847 passed, 0 failed |
| re-translation with patches 01–03, `diff -r` against `formal/translation/` | byte-identical |
| test review (one `mcp-review` agent): 28 seeded mutants of the pinned code | 25 caught; the 3 survivors (findings t02-a-1 … a-3) killed by 2 added tests and the `2^64` ms case of the fix round |

### M01–M05 (`JsonRpcMessage::into_*`, `model.rs` 819–849)

The five functions have no caller in the crate, so only direct calls count.

| Case | Upstream test(s) | How | Status |
|---|---|---|---|
| `Request` | `src/model.rs` `tests::test_initial_request_response_serde` (5803); `tests/test_client_initialization.rs` `test_client_init_handles_jsonrpc_error` (118) | M01 direct: `Some (request, Number 1)` (5803); `Some` on the received `initialize` request (118). M02–M05 on a `Request` (`None`): no upstream test | partial upstream (M01 pass); M01–M05 patch 02 `s34_m01_m05_request`: pass |
| `Response` | `tests::test_initial_request_response_serde` (5803) | M02 direct: `Some (result, Number 1)`. M01, M03–M05 on a `Response`: no upstream test | partial upstream (M02 pass); M01–M05 patch 02 `s34_m01_m05_response`: pass |
| `Notification` | none | — | patch 02 `s34_m01_m05_notification`: pass |
| `Error`, `id = Some` | none | the client matches `Error` itself (`service/client.rs` 207–220), not through M04/M05 | patch 02 `s34_m01_m05_error_with_id`: pass |
| `Error`, `id = None` | none | `tests/test_client_lifecycle_modes.rs` `auto_startup_falls_back_for_absent_error_id` (633) sends one, but no target is called on it | patch 02 `s34_m01_m05_error_without_id`: pass |

### M06/M07 (`NumberOrString::numeric_string_value`, `matches_response_id`, `model.rs` 322–338)

Callers: M07 in `expect_response` (`service/client.rs` 183–220; a mismatch fails `serve` with
`ConflictInitResponseId`); M06 in M07, in `remove_pending_request` (`service.rs` 485–494) and in
`clear_stream_response_pending` (`streamable_http_client.rs` 827–837). The first request id of a
fresh client is `Number 0` (`AtomicU32Provider`, `service.rs` 497–507).

| Case | Upstream test(s) | How | Status |
|---|---|---|---|
| M06 `"0"` | `tests/test_client_initialization.rs` `client_initialization_accepts_stringified_numeric_response_id` (27); `tests/test_client_lifecycle_modes.rs` `discover_startup_accepts_stringified_numeric_response_id` (25) | via caller M07 → `expect_response`: `Number 0` matches `String "0"` only if M06 gives `some 0` | pass |
| M06 `"+0"`, `"-0"`, `"007"`, `""`, `"+"`, `"-"`, `" 1"`, `"1 "`, `"9223372036854775807"`, `"9223372036854775808"`, `"-9223372036854775808"`, `"-9223372036854775809"`, `"١"` (13 cases) | none | patch 02 calls M06 directly on all 14 strings (with `"0"`) and on a number | patch 02 `s34_m06_numeric_string_value_boundary_strings`: pass (13) |
| M07 `Number 1` vs `String "1"` | the two tests above | via caller `expect_response`, equivalent input `Number 0` vs `String "0"` (`true`); patch 02 `s34_m07_number_matches_numeric_string` calls M07 on the literal input | pass |
| M07 `String "1"` vs `Number 1` | none | client request ids are numbers; no upstream test sends a string request id and a numeric response | patch 02 `s34_m07_string_does_not_match_number`: pass |
| M07 equal strings | none | — | patch 02 `s34_m07_equal_strings_match`: pass |
| M07 unequal strings | none | patch 02 also `String "1"` vs `String "01"` (`false`) | patch 02 `s34_m07_unequal_strings_do_not_match`: pass |

Not in the Section 22 list, also exercised: M06 `"1"` → `some 1` via `remove_pending_request`
(`tests/test_client_initialization.rs` `client_correlates_stringified_numeric_response_id`
(68)) and via `clear_stream_response_pending` († `src/transport/streamable_http_client.rs`
`tests::clear_stream_response_pending_accepts_stringified_numeric_id` (2834),
`tests::clear_stream_response_pending_prefers_exact_string_id` (2853)); M07 unequal numbers
`Number 0` vs `Number 999` → `false` (`tests/test_client_lifecycle_modes.rs`
`auto_startup_surfaces_uncorrelated_error_id` (592)).

### M08 (`TaskStatus::is_terminal`, `model/task.rs` 38)

| Case | Upstream test(s) | How | Status |
|---|---|---|---|
| `Working` | `src/task_manager.rs` `tests::cancel_is_cooperative_and_lets_the_operation_clean_up` (672) | direct: `!is_terminal()` right after `cancel_task` (line 691); the task is still `Working` (single-threaded test runtime, no pending input) | pass |
| `InputRequired` | none | `tests::cancel_wakes_parked_input_requests` (715) reaches `InputRequired` but compares the status, not `is_terminal`; patch 02 checks all five statuses | patch 02 `s34_m08_is_terminal_each_status`: pass |
| `Completed` | `tests::cancel_is_cooperative_and_lets_the_operation_clean_up` (672); `tests/test_task.rs` `task_lifecycle_create_poll_complete` (128) | direct: the poll loop stops at `is_terminal()` and the status is `Completed` | pass |
| `Failed` | `tests::post_cancel_unrelated_error_settles_as_failed` (634) | direct, as above, status `Failed` | pass |
| `Cancelled` | `tests::cancel_settles_to_cancelled_when_operation_honors_it` (606); `tests/test_task.rs` `task_cancel_acknowledged` (184) | direct, as above, status `Cancelled` | pass |

### M09–M12 (`SamplingContent::{into_vec, is_empty, len, first}`, `model.rs` 2926–2963)

| Case | Upstream test(s) | How | Status |
|---|---|---|---|
| `Single` | `tests/test_sampling.rs` `test_backward_compat_sampling_message_with_image` (518), `test_content_to_sampling_content_conversion` (571), `test_sampling_message_with_tool_use` (408), `test_backward_compat_sampling_message_deserialization` (500) | M11 direct: `len() = 1` (518, 571); M12 direct: `first()` is the item (408, 500, 571). M09 and M10 are called by no upstream test | partial upstream (M11, M12 pass); M09–M12 patch 02 `s34_m09_m12_single`: pass |
| `Multiple []` | none | — | patch 02 `s34_m09_m12_multiple_empty`: pass |
| `Multiple [x]` | none | — | patch 02 `s34_m09_m12_multiple_one`: pass |
| `Multiple [x, y]` | none | `test_validate_rejects_mixed_content_with_tool_result` (639) builds one but reaches only `iter` (not a target) | patch 02 `s34_m09_m12_multiple_two`: pass |

### M13/M14 (`Reference::{as_prompt_name, as_resource_uri}`, `model.rs` 3741–3755)

| Case | Upstream test(s) | How | Status |
|---|---|---|---|
| `Prompt` | `tests/test_completion.rs` `test_reference_convenience_methods` (126) | direct: M13 `Some "test_prompt"`, M14 `None` | pass |
| `Resource` | same test | direct: M14 `Some "file://path/to/resource"`, M13 `None` | pass |

### T01/T02 (`SseEventSizeLimiter::{check_limit, finish_line}`, `client_side_sse.rs` 75–96)

All tests below are in `src/transport/common/client_side_sse.rs` `tests` and reach the targets via
caller: `bounded_sse_stream` (144) → `BoundedSseByteStream::poll_next` (115–141), which calls
`observe` once per chunk and turns its `Err` into `EventTooLarge` and its `Ok` into the
unchanged chunk; `observe` calls `finish_line` at a line end and `check_limit` after every other
byte. The test sees only the result, not the limiter's state.

| Case | Upstream test(s) | How | Status |
|---|---|---|---|
| sum exactly at `max` | `bounded_sse_stream_passes_event_at_exact_limit` (630); `bounded_sse_stream_discards_completed_comment_lines_from_limit` (673) | via caller: `finish_line` reaches `retained = 9 = max` (630); `check_limit` at `0 + 6 = 6 = max` (673); both `Ok` | pass |
| one above `max` | `bounded_sse_stream_rejects_unterminated_event_over_limit` (597); `bounded_sse_stream_counts_multiline_data_join_newlines` (693); `bounded_sse_stream_comments_do_not_reset_accumulated_data` (683) | via caller: `check_limit` `Err` at `17 > 16`, `10 + 9 > 18`, `8 + 7 > 14`. All three fail in `check_limit` after an ordinary byte; no test makes `finish_line` itself fail | pass |
| saturating past `max` | none | needs sizes near `usize::MAX`; patch 02 builds limiter states directly: T01 and T02 at and past `usize::MAX`, the state after `finish_line`, T03 on a line of `usize::MAX` bytes | patch 02 `s34_t01_t02_saturating_past_max`: pass; `Sse`: `satAdd usizeMax64 usizeMax64 1`, `withinLimit` at the cap, all histories with cap 2 |
| empty line | `bounded_sse_stream_resets_limit_after_event_terminator` (613); `skipped_events_do_not_grow_the_stack` (763) | via caller: the second event passes only because the empty line reset `retained` (613); 50,000 events under a 1024-byte limit (763) | pass |
| comment line | `bounded_sse_stream_discards_completed_comment_lines_from_limit` (673); `bounded_sse_stream_comments_do_not_reset_accumulated_data` (683) | via caller: comment lines add nothing (else `7 > 6`, 673) and keep `retained` (683) | pass |
| non-comment line | `bounded_sse_stream_counts_multiline_data_join_newlines` (693); `bounded_sse_stream_passes_event_at_exact_limit` (630) | via caller: `line_size + 1` is added (the error at 693 needs the joining newline) | pass |

### T03/C01/C02 (`SseEventSizeLimiter::observe`, `client_side_sse.rs` 48–73)

Via caller as for T01/T02; the inputs of these eight tests are also replayed in Lean (`Sse`,
lines 299–323).

| Case | Upstream test(s) | How | Status |
|---|---|---|---|
| LF | every test of T01/T02 | via caller | pass |
| CR (a CR not followed by LF) | none | every CR in the upstream tests is followed by LF; patch 02 checks verdict and state on the three `Sse` inputs | patch 02 `s34_t03_cr_line_ends`: pass; `Sse`: `"ab\r"`, `"ab\r\r"`, `"a\rb\n"` |
| CRLF | `bounded_sse_stream_resets_limit_after_event_terminator` (613) | via caller: `"\r\n"` inside the second chunk | pass |
| CRLF split across chunks (C01) | `bounded_sse_stream_handles_crlf_split_across_chunks` (658); `bounded_sse_stream_resets_limit_after_event_terminator` (613) | via caller, result only: both inputs give `Ok` whether or not the split LF counts as a second line end; the state that distinguishes them is pinned by `Sse` (`observeChunks (init 64) ["data: hello\r", "\n"]`), checked directly by patch 02 (the same state as for the unsplit chunk) | pass (result only); state: patch 02 `s34_c01_crlf_split_across_chunks_state`: pass |
| comment that resets nothing | `bounded_sse_stream_comments_do_not_reset_accumulated_data` (683) | via caller | pass |
| blank line resetting | `bounded_sse_stream_resets_limit_after_event_terminator` (613); `skipped_events_do_not_grow_the_stack` (763) | via caller | pass |
| event exactly at the limit | `bounded_sse_stream_passes_event_at_exact_limit` (630) | via caller | pass |
| oversize split across many chunks (C01) | `bounded_sse_stream_rejects_oversize_split_across_many_chunks` (640); `bounded_sse_stream_rejects_unterminated_event_over_limit` (597) | via caller: 20 chunks `"data: x"` under 32; 2 chunks under 16 | pass |
| empty chunk | none | no upstream test yields an empty `Bytes`; patch 02 calls `observe` on an empty chunk from four states, one of them over the bound | patch 02 `s34_t03_empty_chunk`: pass; `Sse`: `observe usizeMax64 st [] = ⟨true, st⟩` |
| error at a CR byte (state afterwards) | none | no test fails at a CR; after an `Err`, `poll_next` ends the stream, so the state is not observable through the caller; patch 02 checks it directly, and that an error stops the fold (`Sse`: `(init 1) "ab\n\n"`) | patch 02 `s34_t03_error_at_cr_state`: pass; `Sse`: `observe usizeMax64 (init 2) (bytesOf "ab\r")` |

C02 (the bound is kept) is a statement about the state and is not observable through the caller;
patch 02 checks concrete states after `Ok` calls (all within the bound) but has no test of C02
as such.

### T04 (`async_rw::without_carriage_return`, `async_rw.rs` 385)

Callers: `JsonRpcMessageCodec::decode` (560) and `decode_eof` (596), `AsyncRwTransport::receive`
(302).

| Case | Upstream test(s) | How | Status |
|---|---|---|---|
| empty | none | `receive` skips an empty line after T04 (305–308), but no test sends one; `test_decode`'s trailing empty line is never decoded (the test reads 10 items) | patch 02 `s34_t04_without_carriage_return`: pass |
| `"\r"` | none | — | patch 02 `s34_t04_without_carriage_return`: pass |
| `"a\r"` | none | no upstream test input contains a CR | patch 02 `s34_t04_without_carriage_return`: pass |
| `"a\r\r"` | none | — | patch 02 `s34_t04_without_carriage_return`: pass |
| `"a"` (no CR) | `src/transport/async_rw.rs` `test::test_decode` (641), `test::receive_ignores_parse_error` (836); `tests/test_async_rw_max_line_length.rs` `message_within_the_limit_is_delivered` (99) | via caller: the line reaches the JSON parser unchanged; dropping its last byte would make it unparsable; patch 02 `s34_t04_without_carriage_return` also calls T04 on `"a"` | pass |

### T05/T06/C05 (`is_standard_notification`, `is_standard_method`, `async_rw.rs` 396–433)

Tests in `src/transport/async_rw.rs` `test`. Caller: `should_ignore_notification` (437–457).

| Case | Upstream test(s) | How | Status |
|---|---|---|---|
| every listed name | `test_standard_notification_check` (717); `test_2026_07_28_standard_method_check` (744); `test_current_standard_notification_is_not_ignored` (755) | T05 direct on all 10 notification names (`true`); T06 direct on 3 of the 18 request names (`elicitation/create`, `server/discover`, `subscriptions/listen`); T06 (C05) via caller on 1 of the 10 notification names (`notifications/subscriptions/acknowledged`: `should_ignore_notification` returns `false` only if T06 is `true`). T06 on the other 15 request and 9 notification names: no upstream test. Patch 02: T05, T06 and C05 on all 22 + 12 core names of `Defs.Methods` (`false` for the six of `codeOmits`; 18 + 10 accepted) | partial upstream; patch 02 `s34_t05_t06_every_listed_name`: pass |
| prefix of a name | none | — | patch 02 `s34_t05_t06_prefix_and_suffix`: pass |
| suffix of a name | none | — | patch 02 `s34_t05_t06_prefix_and_suffix`: pass |
| case variant | none | — | patch 02 `s34_t05_t06_case_variant`: pass |
| `notifications/unknown` | `test_standard_notification_check` (717) | T05 direct, equivalent inputs `notifications/stderr`, `notifications/custom`, `notifications/debug` (`false`); T06 on an unknown notification is not determined: `test_unknown_notification_is_ignored` (766) returns `true` whatever T06 gives | partial upstream (T05 pass); T05 and T06 patch 02 `s34_t05_t06_notifications_unknown`: pass |
| empty | none | — | patch 02 `s34_t05_t06_empty`: pass |

`Methods` pins the list contents (and that the code lists are the core union minus `codeOmits`);
it does not evaluate T05/T06 on any input.

### T07/T08 (`tower::{default_port, AllowedPort::matches}`, `tower.rs` 1146–1171)

All tests are † in `tests/test_custom_headers.rs` `origin_validation` and reach the targets via
caller: `StreamableHttpService::handle` → `validate_dns_rebinding_headers` (1340) →
`validate_origin_header` (1357) → `origin_is_allowed` (1210), which calls T08 when scheme and
host are equal; the test sees `200` or `403`. `parse_origin_value` (1127) lowercases the scheme
before T07/T08.

| Case | Upstream test(s) | How | Status |
|---|---|---|---|
| `"http"` | `explicit_http_default_port_allows_port_less_origin` (1325) | via caller: `Exact 80`, port `None`: allowed only if T07 `"http"` = `some 80` | pass † |
| `"https"` | `explicit_https_default_port_allows_port_less_origin` (1316) | via caller: `Exact 443`, port `None`: needs `some 443` | pass † |
| `"HTTP"` | none | unreachable through the callers (lowercased) | patch 02 `s34_t07_default_port_schemes`: pass |
| `"ftp"` | none | no upstream test uses a scheme other than `http`/`https` | patch 02 `s34_t07_default_port_schemes`: pass |
| `Any` | `wildcard_port_allows_non_default_origin_port` (1370); `wildcard_port_allows_port_less_origin` (1379) | via caller: `true` with port `Some 8443` and `None` | pass † |
| `Unspecified` | `omitted_configured_port_allows_any_origin_port` (1361) | via caller: `true` with port `Some 8443` | pass † |
| `Exact 443` with `None` and `https` | `explicit_https_default_port_allows_port_less_origin` (1316) | via caller: `true` | pass † |
| `Exact 80` with `Some 8080` | `explicit_default_port_forbids_non_default_origin_port` (1343) | via caller, equivalent input `Exact 443` with `Some 8443` and `https` (`false`: an explicit port ignores the scheme default) | pass † |

Patch 02 also calls T07/T08 directly in the translated configuration (no †): `"http"` and
`"https"` (`s34_t07_default_port_schemes`), `Any` and `Unspecified` on every scheme and port tried
(`s34_t08_any_and_unspecified_match_everything`), `Exact 443` with `None` and `https`
(`s34_t08_exact_443_none_https`), and the literal `Exact 80` with `Some 8080`
(`s34_t08_exact_80_some_8080`); all pass.

Also exercised: `Exact 8443` with `None` → `false` (1352); `Exact 443` with `Some 443` → `true`
(1334); `Exact 8080` with `Some 8080` → `true` (`allowlisted_origin_is_allowed`, 1194).

### A01 (`AuthorizationManager::embedded_ipv4`, `auth.rs` 1359)

Tests: `src/transport/auth/metadata_resolver.rs` `tests::classifies_addresses` (294), via caller
`AddressClass::of` (`metadata_resolver.rs` 42–75): an IPv6 address is replaced by A01's IPv4
address when there is one; a class other than `Public` on the IPv6 path needs `::1`, `fc00::/7`
or a blocked prefix, so the class determines A01 where noted.

| Case | Upstream test(s) | How | Status |
|---|---|---|---|
| `::ffff:a.b.c.d` | `classifies_addresses` (294); `src/transport/auth.rs` `tests::metadata_url_checks_bracketed_ipv6_literals` (6817) | via caller: `::ffff:127.0.0.1` → `Loopback`, `::ffff:169.254.169.254` → `Blocked` (each needs `some`); 6817 through `is_allowed_metadata_url` → A03 → A01 | pass |
| `64:ff9b::a.b.c.d` | `classifies_addresses` (294) | via caller: `64:ff9b::a9fe:a9fe` → `Blocked`, `64:ff9b::a00:9` → `Private` (need `some`); `64:ff9b::5db8:d822` → `Public` | pass |
| `::a.b.c.d` | `classifies_addresses` (294) | via caller: `::169.254.169.254` → `Blocked` (needs `some`) | pass |
| `::` | none | — | patch 02 `s34_a01_embedded_ipv4`: pass; `Net`: `embeddedIpv4 (ipv6 [0, …, 0]) = none` |
| `::1` | `classifies_addresses` (294) | via caller: `::1` → `Loopback`; `some 0.0.0.1` would give `Blocked` | pass |
| `2002:abcd:ef01::` | `classifies_addresses` (294) | via caller, equivalent inputs: `2002:7f00:1::` → `Loopback` (needs `some 127.0.0.1` from segments `b`, `c`), `2002:a9fe:a9fe::` → `Blocked` | pass |
| `64:ff9b:1::1` (not embedded) | none | `64:ff9b:1::a9fe:a9fe` → `Blocked` (294) holds whether A01 gives `none` or `some 169.254.169.254`, so it does not determine A01 | patch 02 `s34_a01_embedded_ipv4`: pass; `Net`: `embeddedIpv4 (ipv6 [0x64, 0xff9b, 1, 0, 0, 0, 0, 1]) = none` |

Patch 02 `s34_a01_embedded_ipv4` calls A01 directly on 15 addresses of `Net`'s A01 checks (the
seven cases above, `::2`, the IPv4-translated `::ffff:0:a00:1`, a Teredo address, and the five
addresses next to the four embedding prefixes); all pass.

### A02 (`AuthorizationManager::is_disallowed_metadata_ipv4`, `auth.rs` 1343)

Section 22 asks for the first and last address of each range and the addresses just outside it
(19 inside, 18 outside, as enumerated by `Net`'s two A02 lists), plus a public address: 38 cases.
Via caller `AddressClass::of` (`Public` iff A02 is `false`) and `is_allowed_metadata_url`.
Tested addresses, all in `classifies_addresses` (294), `ip_literal_urls_follow_the_policy` (377)
and `src/transport/auth.rs` `tests::metadata_url_allows_private_literals_only_when_opted_in`
(6840): `0.0.0.0`, `93.184.216.34`, and the interior addresses `10.0.0.9`, `10.0.0.1`,
`127.0.0.1`, `127.0.0.2`, `192.168.1.1`, `100.64.0.1`, `169.254.169.254`.

| Case | Upstream test(s) | How | Status |
|---|---|---|---|
| `0.0.0.0` (first of `0/8`, and the single address `0.0.0.0`) | `classifies_addresses` (294) | via caller: `Blocked` | pass |
| a public address | `classifies_addresses` (294) | via caller: `93.184.216.34` → `Public` | pass |
| `10/8`: `10.0.0.0`, `10.255.255.255`; outside `9.255.255.255`, `11.0.0.0` | none (interior `10.0.0.1`, `10.0.0.9` only) | — | patch 02 `s34_a02_range_boundaries`: pass (4) |
| `172.16/12`: `172.16.0.0`, `172.31.255.255`; `172.15.255.255`, `172.32.0.0` | none (no address in the range) | — | patch 02 `s34_a02_range_boundaries`: pass (4) |
| `192.168/16`: `192.168.0.0`, `192.168.255.255`; `192.167.255.255`, `192.169.0.0` | none (interior `192.168.1.1`) | — | patch 02 `s34_a02_range_boundaries`: pass (4) |
| `127/8`: `127.0.0.0`, `127.255.255.255`; `126.255.255.255`, `128.0.0.0` | none (interior `127.0.0.1`, `127.0.0.2`) | — | patch 02 `s34_a02_range_boundaries`: pass (4) |
| `169.254/16`: `169.254.0.0`, `169.254.255.255`; `169.253.255.255`, `169.255.0.0` | none (interior `169.254.169.254`) | — | patch 02 `s34_a02_range_boundaries`: pass (4) |
| `255.255.255.255`; outside `255.255.255.254` | none | — | patch 02 `s34_a02_range_boundaries`: pass (2) |
| `224/4`: `224.0.0.0`, `239.255.255.255`; `223.255.255.255`, `240.0.0.0` | none | — | patch 02 `s34_a02_range_boundaries`: pass (4) |
| `0/8`: last `0.255.255.255`; outside `1.0.0.0` | none | — | patch 02 `s34_a02_range_boundaries`: pass (2) |
| `100.64/10`: `100.64.0.0`, `100.127.255.255`; `100.63.255.255`, `100.128.0.0` | none (interior `100.64.0.1`) | — | patch 02 `s34_a02_range_boundaries`: pass (4) |
| `198.18/15`: `198.18.0.0`, `198.19.255.255`; `198.17.255.255`, `198.20.0.0` | none | — | patch 02 `s34_a02_range_boundaries`: pass (4) |

Every A02 case uncovered upstream is evaluated by `Net` (A02 lists, lines 253–266) and, with the
same two lists (19 inside; 18 outside plus the public `8.8.8.8`), by patch 02
`s34_a02_range_boundaries` (direct; `240.0.0.0` is not blocked: the bug recorded under H8).

### A03/C04 (`AuthorizationManager::is_disallowed_metadata_ipv6`, `auth.rs` 1370)

Callers: `is_allowed_metadata_url` (`auth.rs` 1412) through `is_disallowed_metadata_host`, and
`AddressClass::of` on its IPv6 path, which it takes only when A01 gives `none`: for an address
that embeds IPv4, `AddressClass::of` calls A01 and A02 directly and never A03. The prefix
boundaries are the 12 inside and 10 outside addresses of `Net`'s two A03 lists (lines 274–297):
22 cases, plus 4 embedded forms and a public address: 27 cases.

| Case | Upstream test(s) | How | Status |
|---|---|---|---|
| `::1` | `classifies_addresses` (294); `tests::metadata_url_checks_bracketed_ipv6_literals` (6817) | via caller: `Loopback`; `[::1]` rejected for a public base | pass |
| `::` | none | — | patch 02 `s34_a03_prefix_boundaries`: pass |
| `ff00::/8`: `ff00::`, `ffff:…:ffff`; outside `feff:ffff:…:ffff` | none (no multicast IPv6 in any test) | — | patch 02 `s34_a03_prefix_boundaries`: pass (3) |
| `fe80::/10`: `fe80::`, `febf:ffff:…:ffff`; outside `fe7f:ffff:…:ffff`, `fec0::` | none (interior `fe80::1`, 294, 6817) | — | patch 02 `s34_a03_prefix_boundaries`: pass (4) |
| `fc00::/7`: `fc00::`, `fdff:ffff:…:ffff`; outside `fbff:ffff:…:ffff`, `fe00::` | none (interior `fd00::1`, 294) | — | patch 02 `s34_a03_prefix_boundaries`: pass (4) |
| `2001::/32`: `2001::`, `2001:0:ffff:…:ffff`; outside `2000:ffff:…:ffff`, `2001:1::` | none (interior `2001:0:4136:e378::1`, 294) | — | patch 02 `s34_a03_prefix_boundaries`: pass (4) |
| `64:ff9b:1::/48`: `64:ff9b:1::`, `64:ff9b:1:ffff:ffff:ffff:808:808`; outside `64:ff9b::1:0:0`, `64:ff9b:2::`, `64:ff9b:0:ffff:ffff:ffff:ffff:ffff` | none (interior `64:ff9b:1::a9fe:a9fe`, 294) | — | patch 02 `s34_a03_prefix_boundaries`: pass (5) |
| embedded blocked IPv4, IPv4-mapped | `tests::metadata_url_checks_bracketed_ipv6_literals` (6817) | via caller `is_allowed_metadata_url`: `[::ffff:127.0.0.1]` rejected only if A03 is `true` (C04: equals A02 of `127.0.0.1`) | pass |
| embedded blocked IPv4, NAT64 | `classifies_addresses` (294) | `64:ff9b::a9fe:a9fe` → `Blocked` exercises A01 and A02 (the right-hand side of C04), not A03 | partial upstream; A03 and C04 patch 02 `s34_a03_c04_embedded_forms`: pass |
| embedded blocked IPv4, IPv4-compatible | `classifies_addresses` (294) | `::169.254.169.254`, as above | partial upstream; A03 and C04 patch 02 `s34_a03_c04_embedded_forms`: pass |
| embedded blocked IPv4, 6to4 | `classifies_addresses` (294) | `2002:a9fe:a9fe::`, as above | partial upstream; A03 and C04 patch 02 `s34_a03_c04_embedded_forms`: pass |
| a public IPv6 address | `classifies_addresses` (294) | via caller: `2606:4700::1111` → `Public` (A01 `none`, A03 `false`) | pass |

Every A03/C04 case uncovered upstream is evaluated by `Net` (A03/C04 lists, lines 274–309).

**`Defs/Net.lean` additive change (2026-11-26, accepted by the human A01–A03 spec owner).**
`formal/proofs/Proofs/Defs/Net.lean` gained `public import Rmcp.Types` and a section "Decidable
equality of addresses" (`DecidableEq` instances for `core.net.ip_addr.Ipv4Addr` and `Ipv6Addr`,
decided on the octet and segment lists, and `deriving instance DecidableEq` for
`rmcp.core.net.ip_addr.IpAddr`), moved there in the `metadata_resolver.rs` spec round 2 so that
every statement comparing IP addresses shares one equality. No A01–A03 definition, check or
statement changed; the regression checks only moved (31 lines; citations above updated). The
A01–A03 `#print axioms` lists (`propext`, `Classical.choice`, `Quot.sound`) are unchanged: `lake
build --wfail` passes with the `#guard_msgs` axiom checks, and `scripts/lean-guard.sh axioms`
passes (2026-11-26).
Patch 02 calls A03 directly on the 12 inside and 11 outside addresses of `Net`'s boundary lists
(`s34_a03_prefix_boundaries`, with the public `2606:4700::1111`) and on 8 blocked and 4 public
embedded forms (`s34_a03_c04_embedded_forms`: `Net`'s two embedded-form lists plus
169.254.169.254 in the NAT64, IPv4-compatible and 6to4 forms of the partial rows), where it also
checks C04 (A03 equals A02 of A01's address) on all 12.

### Summary

141 cases. Upstream tests: 6 pass directly, 31 pass via a caller (3 of them with an equivalent
input: M07 `Number 0`/`String "0"`, T08 `Exact 443`/`Some 8443`, A01 `2002:7f00:1::`), 8
partial, 96 uncovered. Patch 02 (34 tests, direct calls) covers the 96 uncovered cases and the
missing parts of the 8 partial ones (M01–M05 3 + 2 partial, M06/M07 16, M08 1, M09–M12 3 + 1
partial, T01/T02 1, T03/C01/C02 3, T04 4, T05/T06/C05 4 + 2 partial, T07/T08 2, A01 2, A02 36,
A03/C04 21 + 3 partial), so no Section 22 case is left uncovered. No test failed and no expected
value (taken from the statements and `Defs`) disagreed with the code. Before patch 02, the
uncovered cases with no Lean regression check either (only the theorems) were those of M01–M05,
M06/M07, M08 (`InputRequired`), M09–M12, T04, T05/T06/C05 and T07/T08; the uncovered T01–T03,
A01, A02 and A03 cases are also evaluated by `Sse` or `Net`. The tests marked † still need
`transport-streamable-http-client-reqwest`; patch 02 covers the T07/T08 cases directly without it.

## Spec statements and proofs

Phase 1: the facts later proofs needed (72 statements, success and failure cases) are proved in
`formal/proofs/Proofs/External/` (`Base64.lean`, `String.lean`, `Prim.lean`, `Std.lean`);
`formal/specs/Specs/External.lean` restates them as theorems `Theorems.External.*` and checks
their axioms with `#print axioms` (each at most `propext`, `Classical.choice`, `Quot.sound`).
The statements entered git already incorporated, in commit `af41799` (`git show
af41799:formal/specs/Specs/External.lean`); they are now restated in
`formal/proofs/Proofs/Internal/External.lean`.

Phase 2: 43 statements, drafted by an AI agent (Claude Code `mcp-spec`, `claude-opus-5-5`), reviewed
(round 1: two agents, no blocking finding), signed off by the spec owner on 2026-11-23, proved by
separate `mcp-lean` agents and restated in the project file (now
`formal/proofs/Proofs/Internal/External.lean`). Each law depends on at most `propext`,
`Classical.choice` and `Quot.sound`.

## Skills externals (translation patch 04, targets K01–K20)

Translation patch 04 (`formal/trusted/patches/04-skill-public.patch`; human decisions
2026-11-25) lets the twenty public functions of `crates/rmcp/src/model/skill.rs` translate. It
adds the private module `skill::prim` (twelve one-line wrappers, opaque in the translation)
and makes the remaining code call only the standard-library and crate functions below. Every
model is a definition or a `structure` in `formal/trusted/Rmcp/{Types,Funs}External.lean`
(section "Public `skill.rs` API"), with its source cited in its docstring; `axioms.lock` stays
empty. Three values are `opaque` constants, which add no axiom; their laws are not stated and
are taken as hypotheses by the statements that need them (human decision 2026-11-25):

| Opaque constant | Stands for | Why it is not computed |
|---|---|---|
| `ExtModel.sha256 : List U8 → Array U8 32` | SHA-256 (FIPS 180-4) of `sha2 0.11.3` | correctness of the `sha2` crate is out of scope (plan Section 4), as for `hmacSha256` |
| `ExtModel.nfkc : List Char → List Char` | NFKC of `unicode-normalization 0.1.26` | the normalization tables are not modelled |
| `ExtModel.generalCategory : Char → GeneralCategory` | the General_Category tables of `unicode-general-category 1.1.0` | the tables are not modelled |

Every other model is exact, computable and structurally recursive, so it can be evaluated:
`formal/proofs/Proofs/External/Skill.lean` checks the percent decoder, `u8::from_str_radix`,
the `/` and `%` splitting, the last-segment index, the control percent-encoding and the char
boundary test on small inputs by kernel evaluation (`decide`/`rfl`). Each external has a proved
spec theorem `<generated name>_spec` there (no `sorry`; each depends on at most `propext`,
`Classical.choice`, `Quot.sound`).

New trusted helper definitions (namespace `ExtModel`): `usize`, `collectVec` (a `Vec` or the
deterministic capacity-overflow panic), `stringsOfBytes`, `splitBytes`, `lastSegmentStart`,
`digitValue?`, `hexDigitValue?`, `u8DigitLoop`, `u8FromAscii`, `isControlOrNonAscii`,
`upperHexDigit`, `percentEncodeByte`, `percentEncodeControls`, `percentDecodeFrom`,
`percentDecode`, `asciiUppercase`, `sliceIterAll`, `listContainsEq` (membership in the element
list of the `HashSet` model), `bytesLt` (Rust's `Ord` of byte slices, hence of `String`s),
`mapInsert` (`BTreeMap::insert` into the entries sorted by key), `isCharBoundary`, and the length
lemmas `length_take_le_max`, `length_drop_le_max`.

`serde_json::Map` is modelled exactly as the `BTreeMap` it is in this configuration
(`Cargo.lock`: `serde_json 1.0.158` depends on `itoa`, `memchr`, `serde`, `serde_core`, `zmij`
only, so the `preserve_order` feature and `indexmap` are off; lead decision 2026-11-25): its
entries are listed ascending by key in Rust's `String` order (`bytesLt` on the UTF-8 bytes), and
`insert` replaces the value of an existing key in place or inserts the new key at its sorted
position, so each Rust map has exactly one model value. Sources (pinned versions):
`serde_json-1.0.158/src/map.rs` lines 28–29 and 38–39 (`#[cfg(not(feature = "preserve_order"))]
type MapImpl<K, V> = BTreeMap<K, V>;`), 137–139 (`Map::insert` is `self.map.insert(k, v)`) and
329–333 (`Map::keys` is `self.map.keys()`); the standard library of `nightly-2026-09-17`,
`alloc/src/collections/btree/map.rs` line 2691 (`BTreeMap::iter`: "Gets an iterator over the
entries of the map, sorted by key"; `keys` at line 2767 iterates the same order),
`alloc/src/string.rs` lines 350–355 (`#[derive(PartialEq, PartialOrd, Eq, Ord)] pub struct String
{ vec: Vec<u8> }`, so `String` compares its bytes), `core/src/str/traits.rs` lines 18–23 (`impl
Ord for str`: `self.as_bytes().cmp(other.as_bytes())`) and `core/src/slice/cmp.rs` lines 35–40
(`Ord for [T]` compares lexicographically). Rust vector (2026-11-25, a scratch crate outside the
repository, `serde_json = "=1.0.154"` resolved to 1.0.154 from crates.io without
`preserve_order`, `CARGO_TARGET_DIR=<scratch>/target cargo run -q`, cargo 1.92.0): inserting
`"a"`, `"B"`, `"é"`, `"z"` into `serde_json::Map::new()`, in that order and in the reverse order
`"z"`, `"é"`, `"B"`, `"a"`, gives `keys()` = `["B", "a", "z", "é"]` both times, bytes `[42]`,
`[61]`, `[7a]`, `[c3, a9]`, ascending byte-lexicographically (an uppercase letter before a
lowercase one, a non-ASCII char after ASCII), the order of `bytesLt` (evaluated in
`Proofs.External.Skill`: `"B" < "a"`, `"z" < "é"`). `Proofs.External.Skill` proves that the
model keeps the entries sorted (`sortedByKey_mapInsert`) and returns the old value
(`mapInsert_fst_of_sortedByKey`), and evaluates three insertions. `HashSet` stays an element
list whose order carries no meaning (Rust's `HashSet` order is unspecified); review rule: no
statement may depend on that order.

`<ParseIntError as Debug>::fmt` is a total, not exact, model (lead decision 2026-11-25): it
returns `Ok(())` and leaves the formatter unchanged, because `core::fmt::Formatter` is opaque in
the Aeneas library (the written text has no representation) and the only caller is the
`expect` of `push_normalized_part`, whose panic path two checked hexadecimal digits never take.
It is a stated exception of the trusted base.

**Patch-induced premises for K13 and K16** (translation patch 04; the patch header lists
both). Each is a premise a statement may need although the original function would not, and the
statement's docstring says so.

1. NFKC length (hunks H2 and H4; K13). The patched copy
collects each NFKC form into a `Vec<char>` (`prim::nfkc`, modelled with `ExtModel.collectVec 4`),
where the original streams it (`Iterator::eq`, `enumerate`). It therefore adds a
"capacity overflow" panic when a form would exceed `isize::MAX` bytes, which the original never
allocates; NFKC expands a char to at most 18 chars (UAX #15, U+FDFA of 3 UTF-8 bytes), so the
panic needs a name or decoded segment of more than of the order of `isize::MAX / 24` bytes and is
unreachable in practice. A statement of K13 (`Skill::validate`) may take, as an explicit
premise for the strings `t` passed to `prim::nfkc`, the bound `4 * (ExtModel.nfkc t.toList).length
≤ maxStringBytes` of `nfkc_spec` (or a premise about that `t` that implies it); the original
function would not need it, and the statement's docstring says so (review rule of the `nfkc`
constant, `formal/docs/TRUSTED_BASE.md`, "Review rules").

2. Split vector length (the `prim` wrappers `split_slash` and `split_percent`, hunks H5 and H6;
K13 through `manifest_resource_key` and `normalize_percent_encoding`, K16 through
`normalize_percent_encoding`). The patched copy collects the parts of `s.split(c)` into a
`Vec<String>` (24 bytes per element on the translated 64-bit target; modelled with
`ExtModel.collectVec 24`), where the original iterates the split lazily: H6's `for part in
escaped.split('%')` allocates nothing, and H5 collects only the resolved segments, into a
`Vec<&str>` of 16 bytes per element. The patched copy therefore panics with "capacity overflow"
when 24 times the number of parts exceeds `isize::MAX`, where the original does not, and
`split_slash_spec`/`split_percent_spec` take the premise `hlen : 24 * (splitBytes sep
s.val).length ≤ maxStringBytes` (`sep` = `/` or `%`); statements of K13 and K16 will need it for
the strings they split. It is unreachable on the translated target `x86_64-unknown-linux-gnu`:
`isize::MAX` is 2^63 − 1, a virtual address has at most 57 bits (5-level paging; 48 with
4-level), so every `&str` has fewer than 2^57 bytes and at most 2^57 parts (one more than its
separator bytes), and 24 · 2^57 = 3 · 2^60 < 2^63 − 1. (`maxStringBytes` is `isize::MAX` of the
Lean platform, so the premise is stated, not derived.) Running out of memory while copying the
parts aborts the process in both versions and is not modelled.

Tests (all in `crates/rmcp/src/model/skill.rs`, `mod tests`, unchanged by patch 04; they pass on
the patched copy, 847 library tests in the translated feature configuration plus `macros`,
`cargo test --locked -p rmcp --no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros
--lib` in `.llbc/work/` after `scripts/apply-patches.sh`, 2026-11-25):

| Models | Exercised by |
|---|---|
| `prim::sha256`, array `IntoIter` (`into_iter`, `next`), `char::from(u8)` | `sha256_digest::matches_the_digest_in_the_spec_example`, `skill_resource_verify::*` |
| `prim::{find_query_or_fragment, strip_suffix, last_slash_segment}`, `str::is_empty`, `bool::then_some`, `Option` `?` (`branch`, `from_residual`) | `skill_name_from_uri::*` (4 tests), `skill_validate::*` |
| `prim::strip_prefix`, `str::bytes`, `Bytes::all` | `is_sha256_digest::*` (4 tests), `rejects_resources_with_a_different_root` |
| `prim::{split_slash, join_slash}`, `Vec::pop`, `str::split_at`, `String::as_str` | `manifest_paths_must_resolve_to_files_within_the_skill_directory`, `skill_validate::rejects_two_spellings_of_the_same_manifest_file` |
| `prim::{percent_encode_controls, split_once_percent, split_percent}`, `str::split_at_checked`, `u8::{is_ascii_hexdigit, is_ascii_alphanumeric, from_str_radix}`, `str::to_ascii_uppercase`, `Cow::{deref, into_owned}` | `validate_skills::rejects_equivalent_percent_encodings_of_a_skill_uri`, `validate_skills::compatibility_equivalent_names_can_identify_distinct_resources`, `skill_validate::rejects_two_spellings_of_the_same_manifest_file` |
| `prim::{percent_decode_utf8, nfkc}` | `skill_validate::{accepts_a_percent_encoded_unicode_name, compares_unicode_names_in_normalized_form, rejects_invalid_encoded_name_matches, rejects_a_name_that_differs_from_the_uri}` |
| `get_general_category`, `char` equality | `skill_validate::enforces_the_agent_skills_name_rules` |
| `HashSet::{with_capacity, insert}` | `skill_validate::rejects_a_duplicate_file`, `validate_skills::rejects_the_same_skill_listed_twice` |
| `Option::as_deref` | `resource_is_directory::*` (2 tests) |
| `serde_json::Map::new` | every test that builds a `SkillFrontmatter` |

Not exercised by a library test: `serde_json::Map::insert` (`SkillFrontmatter::with_field`),
`<ParseIntError as Debug>::fmt` (total model; reached only on the `expect` panic path, which two
hexadecimal digits never take) and the default `Iterator::all` (declared by the template, called
by no generated definition).

**Linkage of the skills targets** (plan Section 19, amendment 2026-11-25). For the linkage run,
`scripts/check-original-linkage.sh` drops from the copy's Charon settings the seven skills start
points whose targets need patch 04 (`rmcp::model::skill::_::from_bytes`, `…::_::verify`,
`…::sha256_digest`, `…::_::validate`, `…::skill_name_from_uri`, `…::is_sha256_digest`,
`…::validate_skills`: K05–K07, K13–K16) and the opaque entry `rmcp::model::skill::prim`, which
exists only in the patched copy; in that run (`RMCP_TARGET_SET=phase2`)
`scripts/aeneas-translate.sh` checks only the ORIGINAL targets and fails if any of the ten
`PATCH04_TARGETS` (the seven targets and the private helpers `is_valid_skill_name`,
`manifest_resource_key`, `normalize_percent_encoding` of K13) has a definition in the unpatched
`Funs.lean` (then the patch-04 list and the call graph disagree, and an ORIGINAL claim would skip
checking that block). Runs (2026-11-25, Aeneas `nightly-2026.11.24-fb44cb4`, Charon `0.1.324`,
Rust `nightly-2026-09-17`), in a scratch clone of the repository at `b363a8a` with the working
tree of this change committed on top (scratch commit `b3e26c4ac350b509cef91370a4df01f58ff142a0`;
`.aeneas` symlinked, the git-ignored `formal/translation/Rmcp/*_Template.lean` copied; the later
edits of this round touch no file the check reads), each into a fresh scratch directory outside
the repository:

- `scripts/check-original-linkage.sh <scratch>/run1` on `b3e26c4`: **exit 0**. Source is upstream
  `7caec76` (src tree `4efe696…` and both digests); 33 Phase 2 `start_from` entries, `exclude`
  `['serde']`, 33 opaque entries; 29 `_` globs match their expected items; all 38 ORIGINAL targets
  defined, no `sorry`; blocks identical up to `Source:`: `Funs.lean` 60/60, `Types.lean` 40/40,
  `FunsExternal_Template.lean` 34/34, `TypesExternal_Template.lean` 10/10.
- Negative test, scratch commit `a847d99786afda9aab93bcca66cf4c8ac0fa5415` (on `b3e26c4`, only
  `model.skill.Skill.name`, the ORIGINAL target K12, added to `PATCH04_TARGETS` in
  `scripts/aeneas-translate.sh`), `scripts/check-original-linkage.sh <scratch>/run2`: **exit 1**
  with `[aeneas-translate] error: patch-04 target model.skill.Skill.name is translated from the
  unmodified source; update PATCH04_TARGETS and check-original-linkage.sh` and `[linkage] error:
  translation of the unmodified source failed`.

### NFKC expansion bound (premise `hexp` of `Defs.Skill.NfkcFits.of_utf8ByteSize_le`, K13/K16; restated in `formal/proofs/Proofs/Internal/Model/Skill.lean`)

The bridge lemma takes the law `∀ cs, (ExtModel.nfkc cs).length ≤ 18 * cs.length` as an explicit
premise (implication-form law, STATUS "Trusted base" rule U3). It is not a Unicode stability
guarantee, so it was checked on the pinned crate `unicode-normalization 0.1.26` (Unicode 18.0.0),
2026-11-25 (lead decision: universal form kept): over every Unicode scalar value the largest
per-character NFKC and NFKD lengths are both 18 (at U+FDFA), and over 2,000,000 random strings drawn
from 14,670 characters that decompose, compose or combine (Hangul included) there were 0 violations
of `nfkc ≤ nfkd = sum of per-character nfkd ≤ 18·len`. Command: `cargo run --release --offline`
(scratch crate, `unicode-normalization = "=0.1.26"`, exit 0). Program:

```rust
use unicode_normalization::UnicodeNormalization;
fn main() {
    // exhaustive: largest per-character NFKC / NFKD length over all scalar values
    let (mut mk, mut md, mut at) = (0usize, 0usize, 0u32);
    for c in (0u32..=0x10FFFF).filter_map(char::from_u32) {
        let s = c.to_string(); let k = s.nfkc().count(); let d = s.nfkd().count();
        if k > mk { mk = k; at = c as u32; } if d > md { md = d; }
    }
    println!("max per-char nfkc {} nfkd {} at U+{:04X}", mk, md, at);
    // per-string: nfkc count <= nfkd count = sum of per-char nfkd counts
    let mut x: u64 = 0x9E3779B97F4A7C15;
    let mut worst = 0f64; let mut viol = 0u64;
    let pool: Vec<char> = (0u32..=0x10FFFF).filter_map(char::from_u32)
        .filter(|c| { let s=c.to_string(); s.nfkd().count()>1 || s.nfkc().count()!=1 || unicode_normalization::char::canonical_combining_class(*c)!=0 || (0x1100..0x11FF).contains(&(*c as u32)) || (0xAC00..0xD7A4).contains(&(*c as u32)) }).collect();
    println!("pool {}", pool.len());
    for _ in 0..2_000_000u64 {
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        let len = 1 + (x % 12) as usize;
        let mut s = String::new();
        for i in 0..len { let y = x.rotate_left(5*i as u32 + 1).wrapping_mul(0x2545F4914F6CDD1D); s.push(pool[(y as usize) % pool.len()]); }
        let n = s.chars().count(); let k = s.nfkc().count(); let d = s.nfkd().count();
        let per: usize = s.chars().map(|c| c.to_string().nfkd().count()).sum();
        if k > 18*n || k > d || d != per { viol += 1; }
        let r = k as f64 / n as f64; if r > worst { worst = r; }
    }
    println!("violations {} worst ratio {}", viol, worst);
}
```
Output: `max per-char nfkc 18 nfkd 18 at U+FDFA`, `pool 14670`, `violations 0 worst ratio 18` (lead re-run 2026-11-25).

## Address-policy externals (translation patch 05, targets N01, N03–N11)

Translation patch 05 (`formal/trusted/patches/05-metadata-resolver.patch`; human decisions
2026-11-25) lets the pure functions of `crates/rmcp/src/transport/auth/metadata_resolver.rs`
translate (N02 `SystemResolver::resolve` is not a target; the async shells of `resolve` and
`with_lookup` stay unverified glue). It adds the module `metadata_resolver::prim` (five
functions, opaque in the translation) and the newtype `Lookup` (opaque), and makes the remaining
code call only the standard-library and `url` functions below. Every model is a definition or a
`structure` in `formal/trusted/Rmcp/{Types,Funs}External.lean` (section "`metadata_resolver.rs`
address policy"), with its source cited in its docstring; `axioms.lock` stays empty. Since
patch 05 only the type `url::Url` of the `url` crate is opaque in the Charon settings (was the
whole crate), so `url::host::Host` and `url::parser::ParseError` are translated from the source
of the pinned `url 2.5.9` (`Rmcp.Types`). Seven new `opaque` constants, which add no axiom;
their laws are not stated and are taken as hypotheses by the statements that need them (human
decision 2026-11-25):

| Opaque constant | Stands for | Why it is not computed |
|---|---|---|
| `ExtModel.UrlCarrier : Type` (carrier of `url.Url`) | a parsed `url::Url` (`url-2.5.9/src/lib.rs` lines 226–249) | the URL parser is not modelled (human decision 2026-11-25) |
| `ExtModel.urlParse : List U8 → Result Url ParseError` | `Url::parse` (lines 340–342) | as above |
| `ExtModel.urlHost : Url → Option (Host Str)` | `Url::host` (lines 1200–1207) | `Url` is abstract |
| `ExtModel.urlHostStr : Url → Option Str` | `Url::host_str` (lines 1161–1167) | `Url` is abstract; its agreement with `urlHost` is not stated |
| `ExtModel.LookupCarrier : NonemptyType` (carrier of `Lookup`) | the newtype `Lookup(Arc<dyn Resolve>)` of hunk H1 | trait objects are not translated (Aeneas: "Dynamic trait types are not supported yet") |
| `ExtModel.systemLookup : Lookup` (noncomputable) | `Lookup(Arc::new(SystemResolver))` (`prim::system_lookup`) | `Lookup` is abstract; only the untranslated async `resolve` calls it |
| `ExtModel.proxyEnvValues : Vec String` | the proxy environment variables that are set (`prim::proxy_env_values`) | an environment reading; one constant, under the clock rule (below) |

**Opaque-constant rule for the environment** (human decision 2026-11-25: the rule of
`ExtModel.nowMs` extended to the environment). `proxyEnvValues` is one constant, so a model of
`MetadataAddressResolver::new` (N03), the only caller of `prim::proxy_env_values`, is pure,
whereas in Rust two calls may read different environments. Review rule (also at
`ExtModel.proxyEnvValues` and in `formal/docs/TRUSTED_BASE.md`, "Review rules"):
no statement has a premise or conclusion about the value of `proxyEnvValues` or relates two
readings; a statement may name `proxyEnvValues`, `…prim.proxy_env_values` or
`…MetadataAddressResolver.new` only to say that `new` passes the values read to
`with_proxy_hosts` (so that it holds for every environment), besides the model's own spec
`prim.proxy_env_values_spec` (`result = proxyEnvValues`). Human decision 2026-11-26: a statement
may also state a fact about `MetadataAddressResolver::new` that does not depend on the proxy
environment, such as that the fields of the result not set from the proxy values (`base_ip`,
`base_classes`, `lookup`) equal those of `with_base_url u` with the lookup
`ExtModel.systemLookup`, proved from the body for every value of `proxyEnvValues`; nothing is
assumed about `proxyEnvValues` itself beyond its own spec.
Human decision 2026-11-26 (spec round 1, finding P1; an extension of this rule): for `new u = ok r`,
and with no premise on the value of `ExtModel.proxyEnvValues`, a statement may also conclude (1)
that `r.unfiltered_hosts` (as bytes) equals `ExtModel.proxyEnvValues.val.filterMap (fun p =>
Defs.MetadataResolver.proxyHost (Defs.utf8Bytes p))` (`Defs.MetadataResolver.proxyHost` is defined in `formal/proofs/Proofs/Defs/MetadataResolver.lean`), naming `proxyEnvValues` only as the values `new` reads and passes to
`with_proxy_hosts`; (2) the invariant that every unfiltered host of `new`'s result is a normalized
host; (3) production security theorems about resolvers built by `new` (e.g. a filtered host's
returned addresses are Public for a non-localhost domain base). Still no premise on, and no other
statement about, the value of `proxyEnvValues`.
Human decision 2026-11-26 (spec round 3, R1): for `new u = ok r`, statements of the form `host ∈
r.unfiltered_hosts ↔ Defs.utf8Bytes host ∈ ExtModel.proxyEnvValues.val.filterMap
(Defs.MetadataResolver.proxyHost ∘ Defs.utf8Bytes)` and premises `host ∉ r.unfiltered_hosts` in
production theorems count as restatements of items (1) and (3).
Human decision 2026-11-26 (spec sign-off, T1): premises of the form `Defs.utf8Bytes host ∈
ExtModel.proxyEnvValues.val.filterMap (Defs.MetadataResolver.proxyHost ∘ Defs.utf8Bytes)` (the host
is a configured proxy host; used by
`MetadataAddressResolver.allowed_addresses_eq_ok_some_of_new_eq_ok_of_mem_proxyHosts`) also count as
restatements of P1.
The reading itself does not panic:
`std::env::var` returns `Err` for an unset or non-Unicode variable (`std/src/env.rs` lines
228–236) and the six names of `PROXY_ENV_VARS` are fixed, non-empty and contain no `=` or NUL.

Exact models (computable, so they can be evaluated; examples in
`formal/proofs/Proofs/External/MetadataResolver.lean`), with their Rust source (`nightly-2026-09-17`
`rust-src` unless stated):

| Model | Source |
|---|---|
| `prim::trim_end_dots`: drop the trailing bytes 46 (`ExtModel.dropTrailingDots`) | `core/src/str/mod.rs` lines 2643–2654 (`trim_end_matches`), `core/src/str/pattern.rs` lines 330–338 (`next_reject_back` of the `CharSearcher`); `'.'` is the single UTF-8 byte 46 |
| `prim::ends_with`: byte suffix (`<:+`) | `core/src/str/mod.rs` lines 1445–1450, `core/src/str/pattern.rs` lines 1030–1035 (`haystack.as_bytes().ends_with(self.as_bytes())`) |
| `prim::contains`: byte infix (`<:+:`), `true` for `""` | `core/src/str/mod.rs` lines 1382–1384, `core/src/str/pattern.rs` lines 987–1015 (`is_contained_in` for `&str`) |
| `<IpAddr as PartialEq>::eq`: same variant, equal octets / segments | `core/src/net/ip_addr.rs` lines 29–37 (derived), 71–76 and 165–170 (derived on the octets) |
| `IpAddr::V4` as a function, and its `FnOnce::call_once` | `core/src/net/ip_addr.rs` line 33; the compiler's `FnOnce` impl of a function item |
| `SocketAddr::ip` | `core/src/net/socket_addr.rs` lines 193–198, 394–396, 492–494 |
| `Option::map_or` | `core/src/option.rs` lines 1224–1233 |
| `str::to_ascii_lowercase` (`ExtModel.asciiLowercase`) | `alloc/src/str.rs` lines 889–894, `alloc/src/slice.rs` lines 678–680, `core/src/num/mod.rs` lines 710–713 and 584 |
| `<String as PartialEq<&str>>::eq`: byte equality | `alloc/src/string.rs` lines 2740–2742 (`impl_eq! { String, &str }`, line 2764) |
| `<Arc<[T]> as From<Vec<T>>>::from` | `alloc/src/sync.rs` lines 4212–4226, 2467–2476, 416–426 |
| structures `SocketAddrV4 { addrIp, addrPort }`, `SocketAddrV6 { addrIp, addrPort, addrFlowinfo, addrScopeId }` | `core/src/net/socket_addr.rs` lines 79–84 and 145–152 |

The `FnOnce::call_once` model has the type of its use in `Rmcp.Funs`
(`(Ipv4Addr → Result IpAddr) → Ipv4Addr → Result IpAddr`); the Aeneas template prints the
first parameter without parentheses (`Ipv4Addr → Result IpAddr → Ipv4Addr → Result IpAddr`),
which does not build (measured 2026-11-25: "Type mismatch" at the instance in `Funs.lean`). New
trusted helpers (namespace `ExtModel`): `dropTrailingDots` with the length lemma
`length_dropTrailingDots_le_max`, and `asciiLowercase`. Each external has a proved spec
theorem `<generated name>_spec` in `Proofs.External.MetadataResolver` (no `sorry`; each depends
on at most `propext`, `Classical.choice`, `Quot.sound`), plus `call_once_ip_addr_v4_spec` and
`map_or_ip_addr_v4_spec` for the one instance of the translation,
`to_ascii_lowercase_spec_of_eq_utf8` for every Rust `&str`, `to_ascii_lowercase_spec_of_isUtf8`
for the same under the premise `ExtModel.IsUtf8` (below), and `to_ascii_lowercase_eq_fail` for
the model's other branch (bytes whose lowercase mapping is not UTF-8); `call_once_spec` is the
equation `call_once f a = f a`, so it covers the failure of `f` too. `isUtf8_dropTrailingDots` and
`isUtf8_map_asciiLowercase` prove that `dropTrailingDots` and the lowercase mapping keep the
UTF-8 premise.

**UTF-8 premise** (review rule, translation patch 05, human decisions 2026-11-25/2026-11-26: rule
(ii) 2026-11-26, nested `&str` 2026-11-26; the same statement is in the docstring of
`ExtModel.IsUtf8` and in `formal/docs/TRUSTED_BASE.md`, "Review rules"). `Url::host` returns a
`Host<&str>` and `Url::host_str` an `Option<&str>`, and every Rust `&str` is valid UTF-8, but the
Aeneas `Str` is not constrained. A statement may assume that a `Str` is valid UTF-8 (the Rust `&str`
invariant) (i) only as the premise `ExtModel.IsUtf8 s.val` (`ExtModel.IsUtf8 l := ∃ t : String, l =
ExtModel.utf8 t`, a definition in `formal/trusted/Rmcp/FunsExternal.lean`; no axiom asserts it, and
it holds by definition of the `http` URI texts below), and (ii) only for (a) a `&str` argument of
the function the statement is about, or a `&str` carried by an argument (such as the domain `d` of
the argument `host : Host<&str>` of `AuthorizationManager::is_loopback_metadata_host`,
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
`Defs.McpHeaders.sentinelInner? value.val = none → ExtModel.IsUtf8 value.val`, weaker than the plain
premise and shown exact by `Theorems.mcp_headers.decode_header_value_fail_undef`.
Approved exception (spec owner, 2026-12-08, decision HSS4): HS15 `into_tool_argument_error` assumes
the conditional form `error.code = rmcp.model.ErrorCode.INVALID_PARAMS → Defs.utf8Bytes "failed to
deserialize parameters:" <+: Defs.Handler.cowBytes error.message → ∀ b, error.message = .Borrowed b
→ ExtModel.IsUtf8 b.val` (UTF-8 only where the borrowed message is copied into the tool result,
`handler/server/router/tool.rs` line 152), weaker than `ExtModel.IsUtf8` of every borrowed message
and shown exact by `Theorems.tool.into_tool_argument_error_fail_utf8` (it and
`Defs.Handler.cowBytes` in the `Proofs` library, `Defs.utf8Bytes` in `Defs`;
`rmcp.model.ErrorCode.INVALID_PARAMS` is the translated constant of the `Rmcp` library).

**Differential tests of patch 05.** `formal/trusted/evidence/differential/metadata-resolver/` (git history at 9047c72)
(`README.md` there; `run.sh <scratch>` applies the patches with `scripts/apply-patches.sh` into
the scratch directory, appends the original code of `7caec76` as a module `old` and the
reviewers' seven tests, and runs them): the patched `normalize_host`, `is_loopback_metadata_host`
and `prim` string wrappers on 1,953 hosts; the resolver state after `with_lookup`,
`with_proxy_hosts`, `allowing_private_addresses`, `allows_url`, and `resolve` on 327,504 cases
(48 base URLs, 463 proxy lists, 212 lookup answers including an empty answer for an unfiltered
host, which both give as `Ok([])`, and a lookup error, which both propagate); `new` and
`prim::proxy_env_values` with a non-Unicode variable (dropped by both); and the four tests of
reviewer a (18 hosts, 29 proxies, 18 base URLs, every subset of 13 addresses for 4 base URLs,
private addresses allowed or not, unfiltered and filtered host). Result (re-run 2026-11-25): 7
passed, 0 differences. Round-3 fixes (2026-11-26): `run.sh` checks `old_body.rs` and
`old_wrappers.rs` against `7caec76` (failing on drift) and refuses, before creating anything, a
scratch directory inside the repository, a symlink, `/`, `$HOME` or an ancestor of either, and an
existing non-empty directory; `diff_new_reads_env` sets the proxy variables only in a child
process (setting them in the test process made two upstream `metadata_resolver` tests fail when
run alongside, because `reqwest` clients read them). Re-run: 7 passed (1 ignored, the child
helper); `run.sh --full`, the whole patched library suite and the differential modules in one
process: 854 passed, 0 failed.

Tests (all in `crates/rmcp/src/transport/auth/metadata_resolver.rs`, `mod tests`, unchanged by
patch 05; they pass on the patched copy, 847 library tests in the translated feature
configuration plus `macros`, `cargo test --locked -p rmcp --lib --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros`
in a copy of `.llbc/work/` after `scripts/apply-patches.sh`, 2026-11-25; all 16
`metadata_resolver` tests pass):

| Models | Exercised by |
|---|---|
| `IpAddr::V4` / `call_once`, `Option::map_or` (`AddressClass::of` on IPv4-mapped addresses) | `classifies_addresses` |
| `Url::parse`, `Url::host`, `prim::trim_end_dots`, `str::to_ascii_lowercase`, `String == &str`, `prim::ends_with` (`with_base_url`, `literal_ip`, `is_loopback_metadata_host`) | `loopback_resource_allows_loopback_but_not_private`, `loopback_resource_reaches_loopback_authorization_server_by_hostname`, `ip_literal_urls_follow_the_policy` |
| `<IpAddr as PartialEq>::eq` (through `Option` equality in `allows_url`) | `ip_literal_urls_follow_the_policy`, `public_resource_cannot_post_to_internal_ip_literal`, `public_resource_cannot_be_redirected_to_internal_ip_literal` |
| `Arc<[T]>::from(Vec)` (`with_base_url`, `with_proxy_hosts`, `allowing_private_addresses`) | every test that builds a resolver (all but `classifies_addresses`); `allowing_private_addresses_keeps_the_rest_of_the_policy` |
| `prim::contains`, `Url::host_str` (`proxy_host`, with and without a scheme) | `proxy_hosts_are_not_filtered`, `public_resource_cannot_reach_internal_service_by_{literal_address,hostname}` |
| `SocketAddr::ip` (`allowed_addresses`) | `public_resource_rejects_hosts_resolving_to_internal_addresses`, `mixed_answers_keep_only_allowed_addresses`, `every_resolution_is_filtered`, `base_host_*` (2 tests), `private_resource_allows_private_but_not_link_local_or_loopback` |

Not exercised by a `metadata_resolver` test: `prim::system_lookup` and `prim::proxy_env_values`
(N03 `new`), which the tests replace by `with_lookup` and `with_proxy_hosts`; they run in the 24
library-test calls of `AuthorizationManager::new`/`new_allowing_private_addresses`
(`crates/rmcp/src/transport/auth.rs`), whose results do not depend on the environment read.
`url::Url::parse`, `host` and `host_str` are opaque, so no test checks a model value; the tests
above exercise the Rust functions on the paths the targets take.

**Linkage of the address-policy targets** (plan Section 19). N01 `AddressClass::of` and N08
`MetadataAddressResolver::is_allowed` are ORIGINAL; the others and the helpers `with_base_url`,
`allowed_addresses`, `proxy_host`, `is_loopback_metadata_host` are `PATCH05_TARGETS`. For the
linkage run `scripts/check-original-linkage.sh` drops the nine patch-05 start points and the
opaque entries `…::metadata_resolver::Lookup` and `…::metadata_resolver::prim` from the copy's
Charon settings. Runs (2026-11-25, Aeneas `nightly-2026.11.24-fb44cb4`, Charon `0.1.324`, Rust
`nightly-2026-09-17`), in a scratch clone of the repository at `8b21c5e` with the working tree
of this change and the regenerated translation committed on top (scratch commit
`6f63761c96c78e717eff1482665f45e1efb688aa`; the scratch commit also bumps the `PINNED_DEPS` entry
`sha2 0.11.1` to `0.11.2`, because `sha2 0.11.2` was published on 2026-11-25 and a fresh
resolution picks it; `sha2` is opaque, so no generated file depends on it; evidence for the
bump in "`sha2 0.11.2`" below):

- `scripts/check-original-linkage.sh <scratch>/scr` on `6f63761`: **exit 0**. Source is upstream
  `7caec76`; 35 Phase 2 `start_from` entries, `exclude` `['serde']`, 33 opaque entries; 31 `_`
  globs match their expected items; all 40 ORIGINAL targets defined, no `sorry`; blocks identical
  up to `Source:`: `Funs.lean` 65/65, `Types.lean` 42/42, `FunsExternal_Template.lean` 37/37,
  `TypesExternal_Template.lean` 10/10.
- Run with the final text scan (2026-11-26, same toolchain): a scratch clone of `8b21c5e` with
  the working tree committed on top (scratch commit `64cb2fc`), then scratch commit `005e743` on
  it with the text scan's final form and `linkage-scan/` (step 5 was added later, on `2172dd3`,
  `960d6ce`, `c400112` and `5bb9384`, below). The External templates are git-ignored (untracked), so a clone has none
  until it is translated: first `scripts/aeneas-translate.sh` on `64cb2fc`: **exit 0**, `git
  status` clean apart from the `.aeneas` symlink (the committed translation reproduces); then
  `scripts/check-original-linkage.sh <scratch>/r5link2` on `005e743`: **exit 0**. Source is
  upstream `7caec76` (src tree `4efe696a…`, digests pinned), working tree clean; 35 Phase 2
  `start_from` entries, `exclude` `['serde']`, 33 opaque entries, `hide_marker_traits = true`;
  137 translated items, 35 patterns, 31 `_` globs match their expected items, all 40 ORIGINAL
  targets defined, no `sorry`; blocks identical up to `Source:`: `Funs.lean` 65/65, `Types.lean`
  42/42, `FunsExternal_Template.lean` 37/37, `TypesExternal_Template.lean` 10/10; "OK: the
  Phase 2 translation does not depend on any translation patch" (nothing refused as "cannot be
  scanned"). This run predates step 5 (below).
- Elaborated comparison, step 5 of `scripts/check-original-linkage.sh`, which decides `ORIGINAL`
  since 2026-11-26 (plan Section 19, amendment 2026-11-26 "elaborated comparison"; human
  decisions 2026-11-26 after the round-5 review a5: "compare elaborated Lean" and "refuse
  committed-only instances"). The unmodified-source translation (env0) and the committed one
  (env1) are built as Lean environments the same way (`scripts/linkage/make_env.py`, reusing
  `formal/.lake/packages` through Lake's `packagesDir`), each with its own generated External
  templates as externals (`scripts/linkage/repair_template.py` repairs the one known template
  printing bug, a fn item as `FnOnce` printed `A → R → A → R`, with the same rewrite on both
  sides; it keeps distinct types distinct, a wrong rewrite stops the build, and it reports
  "template repair: N of M candidate(s) rewritten"; `make_env.py` fails unless
  `formal/.lake/packages` has `Aeneas.olean` and `Mathlib.olean` built, so Lake never builds
  inside the repository). `scripts/linkage/Dump.lean` and `compare_env.py` require every
  non-auxiliary constant of `Rmcp.Types`/`Rmcp.Funs` of env0 in env1 with the same module, kind,
  universe parameters, canonical type and canonical body (binder names, hygiene and metadata
  dropped; auxiliary `_proof_N`/`_sizeOf_N`, matchers `match_N` and theorems replaced by their
  content, a theorem by its statement), every external of env0 with the same universe parameters
  and type in env1, and (extended after the round-6 review a6) what `Rmcp.Types`/`Rmcp.Funs`
  export besides constants to differ only as new declarations make it differ: instance entries
  (name, priority, scoped/global, class, head of the first argument) of env0 unchanged, a new
  entry only if default priority, global, in `Rmcp.Types`, and class `SizeOf` named
  `<T>._sizeOf_inst` or class `Aeneas.Std.Discriminant` named `instDiscriminant…`, with T a
  committed-only inductive; reducibility entries of env0's non-auxiliary constants unchanged, new
  ones only for new constants of the same module; the module-entry count of every persistent
  environment extension unchanged except the extensions measured on the real translations to
  grow with new declarations (`GROW_OK` in `compare_env.py`: compiler data, declaration ranges,
  docstrings, namespaces, structure/projection/recursor data, simp/grind/inline/implemented_by/
  elab_as_elim sets, Aeneas trait/loop tables, and instance and reducibility, whose content is
  checked), per module since round 7 (e.g. the instance extension only in `Rmcp.Types`);
  notation, macros, syntax, `export`, unification hints and unknown extensions may not grow; a
  dump with no export section is refused; and (round 7) every constant that only env1's translation modules declare, auxiliary ones included, must be under `rmcp.` (after Lean's private prefix `_private.Rmcp.{Types,Funs}.0.`) or be a generated root `instDiscriminant…` instance that passed the instance rule. Step 5 first runs `scripts/lean-guard.sh sources` and stops if it fails: it runs Lean on committed code, so its result means something only for code that cannot act at build time; the CI stale-translation check (the committed translation is exactly Aeneas output) is its other gate. Committed-only code of any form changes an
  unmodified block only by changing what it elaborates to, and importing code only through what
  the modules export or the names they add, so the type-directed forms (`linkage-scan/limits/l1`,
  `l2`) and the a5, a6 and a7 forms are covered here. Stated limits: (1) the hand-written `formal/trusted/Rmcp/*.lean`
  (the trusted base): both environments use the templates, because the trusted models use
  `Type` where the templates use `Type _`; (2) entries of the growing extensions that committed
  code attaches to existing constants (`attribute [simp]`, `[inline]`, `[implemented_by]`,
  `[elab_as_elim]` …), which change proof automation, compilation or elaboration hints, not what
  any constant is. Lean itself refuses a global reducibility change of a constant from another
  module (so that case was dropped). Limit (2) is narrowed in practice by `scripts/lean-guard.sh sources`: `implemented_by` is a banned word in every Lean file; `simp`, `inline`, `grind` and `elab_as_elim` are in `ATTR_ALLOWED` and remain within the limit. It also covers the reducibility hints of auxiliary constants, which step 5 ignores (the kernel ignores reducibility). Round-5 findings: a5-1 (code
  after a head line: indented or same-line `def`, `local notation`, `open`), a5-2 (`_root_`
  names, instances with unread names), a5-3 (instance resolution) covered by step 5, committed-only
  instances refused; a5-4 (`s! "…"` with a space) fixed in the pre-check; a5-5 (expected outcome
  per text case of `linkage-scan/run.sh`) deferred; a5-6 (records overclaim and one list incomplete: the records said the text scan reads "exactly one declaration whose head it reads" and refuses "a declaration other than an instance whose name is not read", which the code did not deliver, see a5-1 and a5-2; and formal/README.md and STATUS.md listed the header commands without `noncomputable section` and `public import`, which the code and the plan accept and the real `Funs.lean` uses) fixed in the records: the claims are now those of a pre-check, step 5 decides, and the lists are complete. Round-6 findings (review a6, one reviewer, 2026-11-26), fixed by
  the lead under the same human decisions: a6-1 (blocking: the generated-instance allowlist
  matched names only; a hand-written instance named `EvilP._sizeOf_inst` or
  `instDiscriminantEvil` passed steps 4 and 5 end to end) fixed by the per-entry instance check;
  a6-2 (blocking: scoped instances, `attribute [instance]` on imported constants, priority
  changes, `macro_rules` and other exported non-constant state invisible to step 5) fixed by the
  export comparison; a6-3 (`repair_template.py` rationale) corrected and its message counts
  rewrites; a6-4 (Lake could build inside the repository) fixed by the fail-fast check of
  `make_env.py`; a6-5 (`linkage-elab/run.sh` outcomes) classified by kind, `differs`,
  `instance`, `exports`, `reducibility` joined by `+`, `END` anchor added; a6-6 (the restored
  package cache, shared key with `lean-build.yml`, is code the job runs; both environments use
  it, so it cannot create a difference, but a poisoned cache could make the comparison
  meaningless) stated as a residual risk in `aeneas-translation.yml`, with the cache-free `check`
  job of `lean-build.yml` as the clean build. Round-7 findings (review a7, one reviewer, 2026-11-26; human decision 2026-11-26: "enforce in script, then sign off (no further review round)"), fixed by the lead: a7-1 (judgment, blocking: step 5 runs Lean on committed code, so code acting at build time, an `initialize` forging the dump or a `run_cmd` spoofing an instance entry, could beat it; such code was already stopped by `scripts/lean-guard.sh sources` and the CI stale-translation check, but this was not stated) fixed: step 5 first runs `scripts/lean-guard.sh sources` and stops if it fails, and its comment names the two gates it relies on, lean-guard sources (`initialize`, `run_cmd`, `#eval`, `IO`, `macro_rules` and `implemented_by` banned, attributes outside `ATTR_ALLOWED` refused in generated modules beyond the pinned lines) and the CI stale-translation check (the committed translation is exactly Aeneas output); the reviewer's build-time attacks x1 (`initialize`) and x3 (`run_cmd`) are refused by that gate and are not suite cases, because `linkage-elab/run.sh` bypasses lean-guard; a7-2 (a committed-only constant outside `rmcp.`, such as `_root_.Theorems.…`, could capture names in downstream specs) fixed: the dump also lists auxiliary constants, and every constant that only env1's translation modules declare, auxiliary ones included, must be under `rmcp.` (after Lean's private prefix `_private.Rmcp.{Types,Funs}.0.`) or be a generated root `instDiscriminant…` instance that passed the instance rule; a7-3 (`GROW_OK` was one list for both modules) fixed: it is per module, the growth measured for `Rmcp.Types` and for `Rmcp.Funs` (e.g. the instance extension may grow only in `Rmcp.Types`); a7-4 (the script header did not match the step-5 comment) aligned; a7-5 (`linkage-elab/run.sh` classified by loose patterns) fixed: exact `compare_env.py` message prefixes; a7-6 (`make_env.py` checks only that the oleans exist, not that they are current) recorded as a note, not changed; a7-7 (efficiency, about 20 s; the canonical form printed as trees, fine today) recorded. Negative controls:
  `formal/trusted/evidence/linkage-elab/` (git history at 9047c72; 20 cases: e1–e6, e8, e9, a6-x1, a6-x2, a6-x2b,
  a6-x2c, a6-x3, a6-x4, a6-x5, a6-x7, a7-x4-root-name-capture and a7-root-theorem attacks
  refused, e0 and e7 controls pass; table in its README). Runs (2026-11-26, same toolchain): scratch commit `2172dd3`, exit 0, text comparison
  65/65, 42/42, 37/37, 10/10, elaborated 520 constants and 41 externals identical, 40 generated
  instances of committed-only types. Run before round 6: a scratch clone of `8b21c5e` with the working
  tree (scratch commits `64cb2fc`, `005e743`, `2172dd3`, then `960d6ce` with the final
  `scripts/check-original-linkage.sh`, `scripts/linkage/*`, `linkage-elab/` and the CI
  workflow; `formal/.lake` of the clone linked to the repository's built packages, git-ignored):
  `scripts/check-original-linkage.sh <scratch>/r7link` on `960d6ce`: **exit 0**, source upstream
  `7caec76` (src tree `4efe696a…`, digests pinned), working tree clean; text comparison OK
  (`Funs.lean` 65/65, `Types.lean` 42/42, `FunsExternal_Template.lean` 37/37,
  `TypesExternal_Template.lean` 10/10); elaborated: 520 constants and 41 externals of the
  unmodified-source translation compared with the committed translation, all identical; 40
  generated instances of committed-only types; "OK: the Phase 2 translation does not depend on
  any translation patch". Then `linkage-elab/run.sh <scratch>/r7link <scratch>/elab3`: 8 cases,
  8 as expected (e0 pass, e1–e3 differs, e4 differs+instance, e5 instance, e6 differs, e7 pass).
  Run after round 6: scratch commit `c400112` on `960d6ce` with the round-6 fixes:
  `scripts/check-original-linkage.sh` **exit 0**; text comparison OK (65/65, 42/42, 37/37,
  10/10); template repair 1 of 1 candidate rewritten on each side; elaborated: 520 constants and
  41 externals compared, identical; 40 generated instances; "OK: the Phase 2 translation does not
  depend on any translation patch". `linkage-elab/run.sh` against it: 18 cases, all as expected;
  `linkage-scan/run.sh`: 57 cases rejected.
  **Final run** after round 7: scratch commit `5bb9384` on `c400112` with the round-7 fixes:
  `scripts/check-original-linkage.sh` **exit 0** (`scripts/lean-guard.sh sources` passed inside
  it); text comparison OK (65/65, 42/42, 37/37, 10/10); elaborated: 520 constants and 41
  externals identical; 40 generated instances; "OK: the Phase 2 translation does not depend on
  any translation patch". `linkage-elab/run.sh` against it: 20 cases, all as expected;
  `linkage-scan/run.sh`: 57 cases rejected.
- Text pre-check, step 4 (the shadow scan; plan Section 19, amendment 2026-11-25, patch 05; human decisions 2026-11-25, and
  2026-11-26 twice: "fix + one extra review round" after reviews a3-1 and b3-1, "fail closed +
  one fresh reviewer" after reviews a4-1, b4-1 and b4-2; since 2026-11-26 a fail-closed
  pre-check, not the guarantee). The comparison also fails if an
  identifier of an unpatched block could resolve, from the block's namespaces or the root, to a
  name of `EXTRA`: the names declared only in the committed (patched) translation, and for a
  committed-only structure, inductive or class `T` the generated `T.mk`, `T.mk.injEq`,
  `T.mk.inj`, `T.rec`, `T.recOn`, `T.casesOn`, `T.noConfusion`, `T.noConfusionType`, `T.below`,
  `T.brecOn`, `T.ctorIdx`, `T.toCtorIdx`, and per member line the projection `T.f` or the
  constructor `T.C` with `T.C.injEq`/`T.C.inj`. The scan reads the layout Aeneas emits (line by line; it does not read code after a head line, so these are the rules of a pre-check, reviews a5-1, a5-2, a5-6; step 5 decides) and, on
  both sides, stops with "cannot be scanned" (exit 1) on: a block that is neither a header block
  (every code line, comments and docstrings blanked, exactly one header command: `module`,
  `import M`, `public import M`, `@[expose] public section`, `open` of plain names without
  `in`, `renaming` or `hiding`, `set_option o v`, `namespace N`, `end [N]`, `section`,
  `noncomputable section`) nor exactly one declaration whose head it reads, preceded only by
  docstrings or comments (attributes; only the modifiers `noncomputable`, `private`, `partial`,
  `unsafe`; the keyword; the full name, `«…»` segments with spaces included, possibly on the next
  line), so also on two declarations in a block, on `protected`, `scoped`, `nonrec`, `public`,
  `irreducible_def`, `notation`, …, and on a command before a head or after a comment on its
  line (`/-- … -/ def …`, `open X in def …`, `open a.b.c` above `def …`); a committed header
  block that is not a header block of the matching unmodified-source file (`open a.b.c`); a non-instance
  declaration whose name it does not read; a `def`/`theorem`/`abbrev`/`opaque`/`impl_def`
  containing `where` or `let rec` (auxiliary declarations); a structure, class or inductive whose
  head contains `extends` or whose head `where` does not end a line, or whose member line is
  not `  f g : T` or `  C ::`
  (structure, class) or `| C : T` or `| C` (inductive; deeper lines continue a member), so on
  one-line forms and fields with binders; an interpolated string (a `!` directly before a
  string, `s!"…"`, `m!"…"`); a non-ASCII letter or digit Lean does not read as an identifier
  character. One lexer pass drops string literals (also raw `r#"…"#`), char literals, `--` and
  nested `/- … -/` comments; identifiers follow Lean's `isIdFirst`/`isIdRest`/`isLetterLike`/
  `isSubScriptAlnum` (Greek except `λ`, `Π`, `Σ`, Coptic, polytonic Greek, the Letterlike Symbols
  block, mathematical alphanumerics; subscripts after the first character; `«…»` segments) and
  are compared without guillemets. Exempt from the lookup check: the block's own declared name,
  the binding occurrences of the declaration's signature parameters, and an identifier whose
  first segment is such a parameter after its binder group has closed (binder groups at bracket
  depth 0 before the type colon, only when a depth-0 `:=` follows; not in earlier binders, its
  own type or its default value). Identifiers bound by `fun`, `let`, `match` or patterns are
  checked like free ones. Not read by the pre-check, and covered by step 5: names resolved
  through the type of a term (generalized field notation `t.a`, `(e).a`, `e |>.a`, the
  leading-dot `.a`), generated names beyond those listed (e.g. anonymous instance names), the a5
  forms. Negative controls (git history at 9047c72): `formal/trusted/evidence/linkage-scan/`
  (`run.sh <scratch-dir>`; 57 synthetic cases that must be rejected, as shadowing or as "cannot
  be scanned", and `limits/l1`, `limits/l2`, not read by the pre-check and covered by step 5,
  reported as accepted without affecting the exit status). Reviews a2-1 and b2-1 (2026-11-25) found 8 false negatives of a
  first version (cases a1, b1–b7, b7b; b0 a control); reviews a3-1 and b3-1 (2026-11-26) 10 of
  the second (cases c1–c10); reviews a4-1, b4-1 and b4-2 (2026-11-26) 26 of the third (cases
  a4-d1–a4-d4, a4-d6–a4-d8, a4-e1–a4-e9, a4-e16, a4-e17, b4-d01, b4-d02, b4-d04–b4-d07, b4-d17,
  b4-d21; table in the linkage-scan README); the records fix of round 4 (2026-11-26) found 9
  more in the fourth, fail-closed version (header-like blocks with code, committed-only `open`
  blocks, a command above a head, `extends`; cases r4-p1–r4-p5, r4-p11–r4-p13, r4-p21, r4-p31,
  with r4-p4 and r4-p22, already rejected, as regression controls), fixed by lead decision under
  the human decision "fail closed". The committed translation was affected by none of them. Run
  2026-11-26 (final scan): 57/57 rejected (29 as shadowing, 28 as "cannot be scanned"), l1 and
  l2 accepted, exit 0; the parameter exemption is still needed (the parameters
  of `is_allowed` are `base_classes` and `class`; `base_classes` would otherwise match the
  committed-only projection `MetadataAddressResolver.base_classes`).
- Negative test, scratch commit `3d75574a70447240533be13ef30fbf03455b0e12` (on `6f63761`, only
  `transport.auth.metadata_resolver.AddressClass.of`, the ORIGINAL target N01, added to
  `PATCH05_TARGETS`): **exit 1** with `[aeneas-translate] error: patch-04/05 target
  transport.auth.metadata_resolver.AddressClass.of is translated from the unmodified source;
  update PATCH04_TARGETS/PATCH05_TARGETS and check-original-linkage.sh` and `[linkage] error:
  translation of the unmodified source failed`.

**`sha2 0.11.2`** (`PINNED_DEPS` bump from `0.11.1`, 2026-11-25). Source comparison of the two
crates as published on crates.io (`diff -r` of `sha2-0.11.1` and `sha2-0.11.2` in the cargo
registry): `src/block_api.rs`, which holds the bit-length computation the HMAC exception cites
(line 66, `let bit_len = 8 * (buffer.get_pos() as u64 + bs * self.block_len);`), is
byte-identical. The other changes, per the 0.11.2 changelog, are backend selection and
refactoring: the `cfg` precedence of `sha2_backend` over `sha2_256_backend`/`sha2_512_backend`
(`src/sha256.rs`, `src/sha512.rs`; `src/lib.rs` fixes the SHA-512 `riscv-zknh` selection), refactored `soft` and `riscv_zknh` backends, a
faster SHA-512 `x86-avx2` backend, the round constants documented and renamed in
`src/consts.rs` (values unchanged; e.g. `K32` to `SHA256_RK`) and their uses in the `aarch64`, `loongarch64`, `wasm32` and `x86` backends, and
the manifest, README and changelog. Tests with `sha2 0.11.2` resolved (`cargo tree --prefix
depth` of `rmcp` in the translated configuration: `1sha2 v0.11.2`; `sha2 0.10.9` only through
`oauth2`), `cargo test -p rmcp --lib` with the features of the translated configuration plus
`macros` on the patched copy (patches 01–05), 2026-11-25: 847 passed, 0 failed, among them the
six HMAC-SHA256 tests `model::request_state_wire::tests::{rfc4231_hmac_sha256_vectors,
hmac_sha256_verify_rejects_wrong_length_tags, transcripts_match_incremental_hmac,
s16_prim_rfc4231_verify_accepts_only_the_exact_tag}` and
`model::request_state::tests::key_rotation::{rs1_known_answer_is_unchanged,
rs2_known_answer_matches_wire_specification}` (RFC 4231 cases 1–7 and the codec known answers)
and the five SHA-256 tests `model::skill::tests::sha256_digest::matches_the_digest_in_the_spec_example`
and `model::skill::tests::skill_resource_verify::*` (4).

**`sha2 0.11.3`** (`PINNED_DEPS` bump from `0.11.2`, human decision SH1, 2026-11-30). `sha2 0.11.2`
was yanked from crates.io on 2026-11-30, so a fresh resolution (CI resolves without a committed
lockfile) picks `0.11.3` and the pin check failed (BAIF PR #26, jobs "crate tests on the patched
copy" and "translation is not stale"). Source comparison of the two crates as published (`diff -rq`
of `sha2-0.11.2` and `sha2-0.11.3` in the cargo registry): `src/block_api.rs`, with the bit-length
computation the HMAC exception cites (line 66, `let bit_len = 8 * (buffer.get_pos() as u64 + bs *
self.block_len);`), is byte-identical, and so are the default `soft` and `x86` paths. The changes,
per the 0.11.3 changelog, are the `sha256/aarch64_sha2` and `sha512/aarch64_sha3` backends for
big-endian targets, a compilation error for the explicitly selected `aarch64-sha2` backend
(`src/sha256.rs` line 47, the `compress` signature inside `#[cfg(sha2_256_backend =
"aarch64-sha2")]`), the `sha512/riscv_zknh/unroll` backend for 32-bit RISC-V, and the manifest and
changelog; the dependencies are unchanged. `sha2` is opaque (not translated): the regenerated
translation is byte-identical and `Funs.lean` keeps its pin. Tests with `sha2 0.11.3` resolved
(`scripts/aeneas-translate.sh --check-deps`: `sha2 0.11.3`, `0.10.9` only through other crates),
`cargo test --locked` with the features of the translated configuration plus `macros` on the patched
copy (patches 01–13), 2026-11-30: 906 passed, 0 failed, among them the HMAC-SHA256 tests
`rfc4231_hmac_sha256_vectors`, `hmac_sha256_verify_rejects_wrong_length_tags`,
`s16_prim_rfc4231_verify_accepts_only_the_exact_tag`, `rs1_known_answer_is_unchanged` and
`rs2_known_answer_matches_wire_specification`.

**`serde_json 1.0.157`** (`PINNED_DEPS` bump from `1.0.154`, human decision SJ1, 2026-12-07).
`serde_json` 1.0.155, 1.0.156 and 1.0.157 were published (none yanked), so a fresh resolution (CI
resolves without a committed lockfile) picks `1.0.157` and the pin check of
`scripts/aeneas-translate.sh` failed on every translation run. Source comparison of the two crates
as published (`diff -r` of `serde_json-1.0.154` and `serde_json-1.0.157` in the cargo registry):
`src/map.rs`, `src/ser.rs`, `src/value/from.rs`, `src/value/de.rs`, `src/value/ser.rs` and every
other file under `src/` not listed here are byte-identical; outside `src/`, besides `build.rs` and
the manifest (item (5)), the crate's `tests/test.rs`, the new `tests/regression/issue1364.rs` and
the packaged `Cargo.lock` differ (none of them is built for rmcp). The changes: (1) `src/de.rs`:
`parse_whitespace` (line 255) becomes `pub(crate)`; an unreachable `self.scratch.pop()` fallback
(lines 1156–1159, now line 1156) is removed from `ignore_value` (`enclosing` is `None` only on the
first iteration, when `scratch` is empty), so lines 1160–1292 move up by 3; a new `ignore_raw_value`
(feature `raw_value` only) follows line 1292; and the map-key `deserialize_bool` (`MapKey`, 1.0.154
lines 2243–2276, 1.0.157 lines 2361–2396) peeks at the first byte of the key instead of consuming
it; the `t` and `f` branches now consume it with their own `eat_char` (lines 2376 and 2381) and
behave as before. A `bool` map key is `Ok` only for `true` and `false` and `Err` otherwise, in both
versions; for a key that does not start with `t` or `f` the error can change. With 1.0.154 the key's
first byte was lost before `parse_str`, so in every configuration the error text changes whenever
the key reads as a string (probe below: `{"yes": 1}` gives `invalid type: string "es", expected a
boolean at line 1 column 6` with 1.0.154 and `string "yes"` with 1.0.157, same position), and for
some keys also the category and position: for the 7-byte input `{"": 1}`, 1.0.154 gives `EOF while
parsing a string at line 1 column 7` (category `Eof`; the closing quote was taken as the first byte
and `parse_str` ran to the end of the input; column 6 for `{"":1}`), 1.0.157 `invalid type: string
"", expected a boolean at line 1 column 3` (category `Data`, for both spellings). With 1.0.154 a key
starting with a multi-byte character made `from_str` build a `&str` that starts with a UTF-8
continuation byte (`StrRead::parse_str`, `read.rs` lines 744–751, `str::from_utf8_unchecked`):
undefined behaviour, so 1.0.157 is a soundness fix (new upstream test
`tests/regression/issue1364.rs`); `from_slice` checks the bytes and gave `invalid unicode code point
at line 1 column 4` (category `Syntax`) for `{"éx": 1}`, where 1.0.157 gives `invalid type: string
"éx", expected a boolean at line 1 column 6` (`Data`) with both readers. A key whose string fails
after its first byte keeps its error (`{"a\x": 1}`: `invalid escape at line 1 column 5` in both
versions). No rmcp type has a map with `bool` keys. Probe (2026-12-07, a scratch binary outside the
repository, built once with `serde_json = "=1.0.154"` and once with `"=1.0.157"`, default features):
`from_str::<HashMap<bool, i32>>` and `from_slice::<BTreeMap<bool, i32>>` of the inputs above, of
`{"tx": 1}` (`expected ident at line 1 column 4`, category `Syntax`, in both versions) and of
`{"true": 1}` (`Ok` in both). The number parser (`parse_integer`, `f64_from_parts`, lines 639–672,
`parse_long_integer`, lines 714–738, the exponent check at line 867, `NumberOutOfRange` at lines 652
and 664) is unchanged, at unchanged lines; `check_recursion!` is unchanged in its body and moves
from line 1372 to 1490 (no citation gives its line); from line 1293 on the lines move by 118 to 120
(`from_trait` 2507–2518 to 2627–2638, `from_slice` 2667–2672 to 2787–2792, `from_str` 2709–2714 to
2829–2834). (2) `src/number.rs`: the `arbitrary_precision`-only `Number::from_string_unchecked`
moves into a hidden trait `NumberTestingExt`, and the `arbitrary_precision` `deserialize_any` of
`Number` (macro `deserialize_any!`, for `Number` and `&Number`) no longer accepts `f.to_string() ==
self.n` as a second test for calling `visit_f64` (1.0.154 line 562, 1.0.157 line 568: only the
`zmij` text counts; consequences below); the translated configuration, without
`arbitrary_precision`, is unchanged (`N`, `as_i64`, `as_f64`, `from_f32` lines 22–339 unchanged;
`Serialize for Number` 372–383 to 378–389, `impl_from_signed!` 762–791 to 768–797). (3)
`src/value/mod.rs`: `<Value as Display>::fmt` collects the serializer's writes in a 128-byte buffer
and passes it to the `Formatter` when the next write does not fit and at the end (a write longer
than the buffer goes through directly after a flush), so the text written is the same, in the same
order; only the `write_str` calls change (fewer, larger ones). Into a writer that never fails (a
`String`, as for `to_string` and the model `ExtModel.jsonText`) the outcome is the same; into a
failing `fmt::Write` the bytes it receives before the error can differ, and a writer whose failure
depends on the number or the size of the calls rather than on the bytes received can see another
`Ok`/`Err` (`fmt` 222–255 to 222–283; `as_str` 492–497 to 519–524, `to_value` 995–1000 to 1022–1027,
`from_value` 1037–1042 to 1064–1069; `pub enum Value` 116–176 and the derived `Clone` at line 115
unchanged; still no iterative `Drop`). (4) `src/raw.rs`, `src/read.rs`, `src/error.rs`: `RawValue`
validates its text (feature `raw_value` only, with two new `ErrorCode` variants under that feature;
`struct Error`, lines 17–22, unchanged). (5) `build.rs` and `src/lib.rs`: a generated hidden module
`__private157`; the manifest (a dev-dependency `trybuild` 1.0.125) and `.cargo_vcs_info.json`. The
dependencies and features are unchanged (`itoa`, `memchr`, `serde_core`, `zmij`, optional
`indexmap`/`foldhash`): the fresh resolution keeps `zmij 1.0.23`, `serde_core 1.0.229`, `itoa
1.0.19`, `memchr 2.8.4`, and no other pin is affected; `cargo tree -e normal,features -i serde_json`
in the translated configuration: `alloc`, `default`, `std`. Every current citation of `serde_json`
1.0.154 was re-checked against 1.0.157 and its line numbers updated (fix round 1 also corrected the
`as_str` model docstring to lines 519–524 and the `as_f64` range of the patch-09 table to 132–171,
which was wrong for both versions). Records that describe what was computed or run with 1.0.154 keep
that version: the expected-value notes of patch 02 and of the `d19_*` and `rp20_*` tests, the probes
and Rust vectors dated before 2026-12-07, and the `deps` of the reproducers of
`formal/trusted/issues/aeneas-meta.md`, `aeneas-reqparams.md`, `aeneas-tool.md` and
`aeneas-toolcall.md` (their `deps` markers are caret requirements, written as `serde_json =
"1.0.154"` by `scripts/aeneas-issues.sh`, so a re-run resolves the latest version; the "(1.0.154)"
next to them records what resolved then), and the DD1–DD6 row of `formal/docs/DECISIONS.md`; the
reproducer `initialization-4`, which names the versions of the rmcp translation, now pins 1.0.157
(re-run 2026-12-07: still present). `serde_json` is opaque (not translated): the regenerated
`Funs.lean` and `Types.lean` are byte-identical (`Funs.lean` keeps its pin), and `translation.json`
changes only in the 12 source paths (`serde_json-1.0.154` to `serde_json-1.0.157`) and the line
ranges of `from_slice` (2787–2789), `from_str` (2829–2831), `as_str` (519) and `from_value`
(1064–1066). Tests with `serde_json 1.0.157` resolved (`scripts/aeneas-translate.sh --check-deps`),
`RUSTUP_TOOLCHAIN=nightly-2026-11-25 cargo test --locked` with the features of the translated
configuration plus `macros` on the patched copy (patches 01–21), 2026-12-07: 991 passed, 0 failed;
that build has `arbitrary_precision` on (rmcp's dev-dependencies). The meta probe (`meta-probe/`,
without `arbitrary_precision`, `serde_json = "=1.0.157"`): its lock seeded from the checked
`.llbc/work/Cargo.lock` as in CI, `cargo test --locked`, 7 passed, 0 failed,
`no_arbitrary_precision` among them (`cargo tree -e features -i serde_json`: `alloc`, `default`,
`std`). The probe of the `annotated.rs` float facts (ANR1, ANR2; a scratch binary outside the
repository on the upstream `rmcp` source, built once with `serde_json = "=1.0.154"` and once with
`"=1.0.157"`, each with and without `arbitrary_precision`) prints the same output for both versions
in each configuration: `f32::MAX` written `3.4028235e+38` directly and `3.4028234663852886e+38`
through `to_value` (without `arbitrary_precision`; `3.4028235e+38` with it); NaN and `±inf` written
`null` and read back as `None`; `1e39`, `-1e39` and the midpoint minus 1 read as `±inf`; without
`arbitrary_precision` `1e400`, `2e308`, `1e2147483648`, `1.7976931348623158e308` and
`1.797693134862315649e308` rejected with `number out of range` and `1.79769313486231581e308` read as
`f64::MAX`, narrowing to `inf`; with it the first three are still rejected, the next two read as
`Some(inf)` and `1.79769313486231581e308` is rejected. The one difference in number handling, with
`arbitrary_precision` only, is change (2): a `Value` number whose text equals Rust's `Display` of
its `f64` but not `zmij`'s text (e.g. `0.0000001`, `zmij` `1e-7`, or the 40-digit `10^39`, `zmij`
`1e+39`; not every 40-digit integer: `1234567890123456789012345678901234567890` fails both tests in
both versions) is no longer visited as an `f64` by `deserialize_any` of the owned `Value` or of
`&Value`, but as the `arbitrary_precision` number map. So an untagged enum, an internally tagged
enum or a `#[serde(flatten)]` struct with an `f64` field goes from `Ok` to `Err` (fails closed), and
`from_value::<Value>` keeps the text (`0.0000001`) instead of rewriting it as `zmij`'s (`1e-7`).
Probe (2026-12-07, scratch binaries outside the repository, `serde_json` `=1.0.154` and `=1.0.157`
with `arbitrary_precision`, `serde` derive): for `0.0000001` and `10^39`, `from_value` into each of
the three types and `U::deserialize(&value)` of the untagged enum `U` are `Ok` with 1.0.154 and
`Err` with 1.0.157, and `from_value::<Value>` and `Value::deserialize(&value)` give `1e-7`/`1e+39`
with 1.0.154 and the original text with 1.0.157; `1e-7` and `0.5` behave the same in both. This is
reachable in rmcp through D07 `CallToolResult::into_typed` (`crates/rmcp/src/model.rs` lines
4371–4391 at `7caec76`, `serde_json::from_value` at line 4376) when a downstream build enables
`arbitrary_precision`; rmcp's own float fields go through `json_float` (`serde_impl.rs` lines 11–43:
`Number::deserialize`, then `as_f64`) and read the same `f64` in both versions. It changes no
statement and no model; the translated configuration has no `arbitrary_precision`.

**`serde_json 1.0.158`** (`PINNED_DEPS` bump from `1.0.157`, human decision SJ2, 2026-12-31).
`serde_json` 1.0.158 was published on crates.io on 2026-12-30 at 18:25 UTC (2026-12-31 at 01:25
local time, UTC+7; `pubtime` `2026-12-30T18:25:27Z` of its entry in the crates.io sparse index, as
cached by cargo under `~/.cargo/registry/index`; 1.0.157 is not yanked), so a fresh
resolution (CI resolves without a committed lockfile) picks `1.0.158` and the pin check of
`scripts/aeneas-translate.sh` failed on every translation run (`BAD serde_json on rmcp edges
resolves to ['1.0.158'], pinned 1.0.157`) and would fail in CI, which resolves afresh; with the pin
bumped it passes and every other pin is unchanged. Source comparison of the two crates as published
(`diff -r` of `serde_json-1.0.157` and `serde_json-1.0.158` in the cargo registry): every file under
`src/` other than `de.rs`, `value/ser.rs` and `lib.rs` is byte-identical, and so is `build.rs`; the
manifest changes only in `version` (the same features, and the same dependencies: `itoa`, `memchr`,
`serde_core` `1.0.220`, `zmij`, the optional `indexmap` and `foldhash`, and `serde` `^1.0.220` under
`cfg(any())`, re-checked as decision SP1 asks); outside `src/`, `tests/test.rs` (two new tests,
`test_recursion_limit_after_error` and `test_some_map_key`), the packaged `Cargo.lock`,
`Cargo.toml.orig` and `.cargo_vcs_info.json` differ (none of them is built for rmcp). The changes:
(1) `src/de.rs`: in the macro `check_recursion!` (line 1490) the branch that returns
`RecursionLimitExceeded` first restores the counter (`$this.remaining_depth += 1;`, new line 1495),
so lines 1–1494 are unchanged (the number parser, lines 639–672 and 714–738, lines 652, 664 and 867,
the initial `remaining_depth: 128` at line 63) and every later line moves down by one (`from_trait`
2627–2638 to 2628–2639, `from_slice` 2787–2792 to 2788–2793, `from_str` 2829–2834 to 2830–2835).
With 1.0.157 the level whose descent failed kept its decrement (each enclosing level adds its own 1
back), so a `Deserializer` used again after the error allowed one nesting level less: the upstream
test (254 `[` then 254 `]`; the first `Value::deserialize` fails at column 128) gives, for a second
`Value::deserialize` on the same deserializer, `Err` at column 254 with 1.0.157 and `Ok` with
1.0.158. Only a caller that descends again with the same deserializer after that error can see this:
one that keeps a `Deserializer` and deserializes again, or a `StreamDeserializer` whose item type
swallows the error and returns `Ok`. `next` (lines 2572–2616) ends the stream only after an `Err`
item (`set_failed`: the slice and string readers truncate their input, the I/O reader sets `failed`;
`read.rs` 426–432, 692–699 and 814–820), so after an `Ok` item the stream goes on with the same
deserializer, at the `[` or `{` whose descent failed, and with 1.0.157 that next item allows one
nesting level less (probe of fix round 1 below). `from_str`, `from_slice` and `from_reader` build a
new deserializer and drop it after the call (`from_trait`, lines 2628–2639). Within one such call
the reading goes on after a swallowed error (the visitor that swallowed it reads on, the enclosing
levels check their closing `]` or `}`, and `from_trait` checks the end of the input), but no second
descent follows, so the counter is not read again: the `[` or `{` whose descent failed is not
consumed (`peek_error`), a `SeqAccess` or `MapAccess` resumed after it needs `,`, `]`, `:` or `}`
first (`has_next_element`, `has_next_key`, `parse_object_colon`, `end_seq`, `end_map`), and a
`Deserializer` handed to a visitor is consumed by its one call. So the outcome of every `from_str`,
`from_slice` and `from_reader` call is the same in both versions for every `Deserialize` impl that
reaches changed `serde_json` code only through the deserializer it is given, also one that swallows
the error. An impl that reaches it otherwise can change the outcome of the outer call (through
`json!`, which unwraps the error of 1.0.157, a panic there with 1.0.157): one that builds a
`serde_json` deserializer of its own and descends again with it after a recursion-limit
error of that deserializer, and so is, inside the outer call, the caller of one of the two cases
above (a `Deserializer` used again: probe of fix round 2 below; a `StreamDeserializer` whose item
type swallows the error: probe of fix round 3 below), or one that serializes a map with a key
`Some(k)` into a `Value` (change (2): `to_value`, which `json!` calls for an interpolated value, or
`serde_json::value::Serializer`; probe of fix round 3 below). No file under `crates/rmcp/src` at
`7caec76` and no translation patch has such an impl: none builds a `serde_json::Deserializer` or a
`StreamDeserializer` (no `Deserializer::new` or `Deserializer::from_*`, hence no `into_iter` on one,
and no `StreamDeserializer`, `IoRead`, `SliceRead` or `StrRead`), and none of the 22 hand-written
`Deserialize` impls, the 7 `deserialize_with` helpers, the one `try_from` conversion of a derived
impl (`ElicitRequestParamsWire` to `ElicitRequestParams`), the `Default` impls and the functions
they call contains `to_value`, `json!` or `value::Serializer` (read in fix round 3, at `7caec76` and
with patches 01–30 applied, which add none of these items and change none to call one); the owned
and borrowed `Value` deserializers (`value/de.rs`, byte-identical) have no recursion limit.
(2) `src/value/ser.rs`: `MapKeySerializer::serialize_some` (lines 591–596, the same lines)
serializes the inner value instead of returning `Err(key_must_be_a_string())`, so `to_value` of a
map with a key `Some(k)` now writes the key of `k` (`{"k":1}` for `Some("k")`, `{"42":1}` for
`Some(42)`) where 1.0.157 gave `Err` ("key must be a string"); a `None` key and the other non-key
types still fail, and the map-key serializer of `ser.rs` (`to_string`, `to_vec`, `to_writer`; lines
1092–1101, unchanged) already wrote `Some(k)` as `k` in both versions, so `to_value` now agrees with
it. No `rmcp` type has a map with an `Option` key (the map keys under `crates/rmcp/src` are
`String`, `&str`, `Cow<'static, str>`, `HeaderName`, `TypeId`, `RequestId`, `ProgressToken`, session
and request ids, `ResourceKey` and `CacheKey`), no target calls `to_value` on a caller's type
(`to_value` is reached only inside the `prim` wrappers of patches 09, 17, 22 (the `json!` of hunk
J1) and 27), and so the exact `ExtModel.encodeNumberOrString`, the opaque `encodeImplementation`,
`encodeClientCapabilities` (string keys only, so never `Err`), `toolsCallName` and
`standardHeadersOutcome` (`to_value(message)` on a message whose maps all have string keys) describe
the same values. (3) `src/lib.rs`: the documentation URL (line 302); `build.rs`, unchanged, names
the hidden module `__private158` (from `CARGO_PKG_VERSION_PATCH`). Neither (1) nor (2) depends on a
feature; the translated configuration has `alloc`, `default` and `std` (`cargo tree -e
normal,features -i serde_json`; no `unbounded_depth`, `arbitrary_precision`, `raw_value` or
`preserve_order`), the test configuration also `arbitrary_precision`. No model and no statement
changes: the models of `from_slice` and `from_str` are opaque outcomes of the instance and the bytes
(`ExtModel.serdeJsonFromSlice`, `ExtModel.serdeJsonFromStr`), the same function in both versions by
(1) and (2) for every instance but the impls excepted in (1), and opaque in the instance either way
(so they fit both versions for those impls too), and their stated exceptions (a panicking or
non-terminating caller `Deserialize` impl; the limit of 128 nested levels turns deep input into
`Err`) hold as written; `from_value`, `Map`, `Value` and its accessors, `Number` and the JSON text
of `ExtModel.jsonText` are byte-identical code. Probe (2026-12-31, a scratch binary outside the
repository, built once with `serde_json = "=1.0.157"` and once with `"=1.0.158"`, `serde =
"=1.0.230"` with `derive`, default features, a debug build with overflow checks): the outputs differ
only in the second `Value::deserialize` on the reused deserializer and in `to_value` of the keys
`Some("k")` and `Some(42)`. The same in both:
`from_str` and `from_slice` into `Value` of 127 nested arrays `Ok`, of 128 and 200 `Err` "recursion
limit exceeded at line 1 column 128", of 128 and 200 nested objects `Err` at column 636; a type
whose sequence visitor swallows an element error and returns `Ok` (also one that then asks for the
next element) `Ok` at 127 levels and `Err` "trailing characters at line 1 column 128" at 128 and
200; the `StreamDeserializer` ends after the error (an `Err` item); `to_value` and `to_string` of a
`None` key `Err`; `to_string` of `Some("k")` `{"k":1}`; `from_str` and `from_value` of `{"k":1}`
into `BTreeMap<Option<String>, i32>` `Ok`; `to_value` of a `String` key `{"k":1}`. Probe of fix
round 1 (2026-12-31, the same set-up, `serde = "=1.0.230"` without `derive`; on 254 `[` then 254
`]`; a type whose `Deserialize` swallows every error, that of `deserialize_any` included, and whose
sequence visitor asks for up to three elements, swallowing each error): `from_str`, `from_slice` and
`from_reader` give `Err` "trailing characters at line 1 column 128" in both versions; a
`StreamDeserializer` of this type, over a string, a slice and an I/O reader, gives the same first
item in both (`Ok`, with that error swallowed) and reads its second item from the `[` at column 128:
with 1.0.158 all 127 remaining levels (`Ok`, depth 127), with 1.0.157 the descent fails at column
254, one level earlier (`Ok`, with the error "trailing characters at line 1 column 254" swallowed),
and the later items differ accordingly; a `StreamDeserializer` of `Value` gives one `Err` (recursion
limit, column 128) and ends, in both. Probe of fix round 2 (2026-12-31, the same set-up, `serde =
"=1.0.230"` without `derive`): a type whose `Deserialize` reads a `String`, builds
`serde_json::Deserializer::from_str` on it, reads a `Value` with it (254 `[` then 254 `]`: `Err` at
the recursion limit, column 128), swallows that error, reads a second `Value` with the same
deserializer (`Err` at column 254 with 1.0.157, `Ok` with 1.0.158) and returns whether that read
succeeded; `from_str`, `from_slice` and `from_reader` of that text as a JSON string give `Ok(false)`
with 1.0.157 and `Ok(true)` with 1.0.158. Probe of fix round 3 (2026-12-31, the same set-up,
`serde = "=1.0.230"` without `derive`, built offline): a type whose `Deserialize` reads any value
(`IgnoredAny`), then calls `to_value` on a `BTreeMap` with the key `Some("k")` and returns whether
that call succeeded: `from_str`, `from_slice` and `from_reader` of `0` give `Ok(false)` with 1.0.157
and `Ok(true)` with 1.0.158; a type whose `Deserialize` reads a `String`, builds on it a
`StreamDeserializer` (`Deserializer::from_str`, then `into_iter`) and returns its first five items,
with an item type that swallows every error (that of `deserialize_any` included), asks in its
sequence visitor for up to three elements, swallowing each error, and records the nesting depth it
read: `from_str`, `from_slice` and `from_reader` of 254 `[` then 254 `]` as a JSON string give `Ok`
in both versions, with five `Ok` items of the depths 0, 127, 0, 0, 0 with 1.0.158 and 0, 0, 1, 0, 0
with 1.0.157. Every current citation of `serde_json` 1.0.157 was updated to 1.0.158, with the moved
`de.rs` lines (`from_slice`
and `from_str` in `FunsExternal.lean`, their docstrings and `Source:` lines, and in the tables of
the sections "Public `request_state.rs` API externals" and "Tool-call API externals" of this file);
every other cited range (`map.rs`, `ser.rs`, `number.rs`, `error.rs`, `macros.rs`, `value/mod.rs`,
`value/de.rs`, `value/from.rs`, `value/ser.rs`, `de.rs` before line 1495) reads the same in 1.0.158.
Updated: `PINNED_DEPS` and its two comments, the meta probe (`Cargo.toml`, `README.md`,
`tests/probe.rs`), the YD6 comment of `patched-tests.yml`, `TOOLCHAIN.md`, `TRUSTED_BASE.md`,
`FINDINGS.md`, `specs/README.md`, `FunsExternal.lean` (45 lines) and `TypesExternal.lean` (9 lines),
module docstrings only under `formal/specs` and `formal/proofs` (`specs/Defs/Meta.lean`, which lists
it under "Since sign-off", `specs/Specs/Model.lean`, `specs/Specs/Model/Annotated.lean`, which lists
it among the edits of its module docstring, `specs/Specs/Model/Capabilities.lean`,
`specs/Specs/Model/Skill.lean`, `proofs/Proofs/Defs/ParamHeaders.lean`,
`proofs/Proofs/Internal/Transport/Common/McpHeaders.lean`; no theorem docstring and no statement
cites the version), the header of translation patch 22 (its citations of `value/mod.rs` line 116 and
`macros.rs` lines 278–280, and, in fix round 1, a sentence that the error of J1 was measured with
1.0.157 and that the reproducer `http-checks-9` shows it with 1.0.158; header text only, the hunks
byte-identical), this file, and the nine reproducers whose markers pinned `serde_json==1.0.157`
(`initialization-4`, `http-checks-5`, `http-checks-6`, `http-checks-9`, `param-headers-1`,
`param-headers-7`, `param-headers-8`, `param-headers-9`, `param-headers-10`). Kept at 1.0.157, as
records of runs and computations made with it: the SJ1 paragraph above and the SP1 paragraph below,
the rows of `formal/docs/DECISIONS.md`, the probe record of 2026-12-07 in
`specs/Specs/Model/Annotated.lean`, the expected-value notes of patch 02 (its header and the comment
of the `pa_*` module, a hunk body) and of the PA tests in this file, and the PA differential test
`pa-param-headers-diff/` with its record: its `Cargo.toml` requires `=1.0.157` and its committed
`Cargo.lock` resolves it, which is not yanked, so the pin does not affect it, and its result carries
over to 1.0.158: it reaches only `serde_json::from_str` of four number texts (top-level numbers,
which never reach the recursion check; the `de.rs` code it runs is the same in both versions apart
from line numbers) and the `Value`, `Map` and `Number` code, which the two versions share, so
neither changed hunk; run on 2026-12-31 as its README says (`make.sh` with the patched copy of this
run, the `mcp_headers.rs` blobs `9882884`, `29b0e77` and `2aca670` as recorded; `cargo test
--release --offline`, `serde_json` 1.0.157 from its lock): the five tests pass with the recorded
`--nocapture` counts (`mutants.py` not re-run); run again in fix round 1 (2026-12-31) on a scratch
copy built by `make.sh` from the same three blobs, with its `Cargo.toml` requirement and its lock
moved to `=1.0.158` (`cargo update --offline -p serde_json --precise 1.0.158`, which changes only
the `serde_json` entry of the lock, its version and checksum): the five tests pass with the same
counts (`validate` 80 600 `Ok` and 119 400 `Err`, each of the seven messages at least 298 times,
97 650 schemas with annotations; `value_at` 1 622 values found on a nonempty path; `extract_name`
5 091 names; `validate_request_headers` 34 067 `Ok`), as with 1.0.157 in the same scratch run.
Reproducers (`scripts/aeneas-issues.sh`, bundle `nightly-2026.12.24-e70d34e`): the nine moved ones
(the marker change under the standing rule SJ2a for pin bumps, `formal/docs/DECISIONS.md`, row SJ2a;
re-run in fix round 1, once at `ae0162d0` with the markers of 1.0.157 and once at `6c0f2ca7` with
those of 1.0.158, exit 0 each; per hunk in both runs: J and T of patch 27 and A and P of patch 30
keep, H of patch 27 and C, H and O of patch 30 not decided (`http-checks-8`, `param-headers-4`,
`param-headers-5` and `param-headers-11` were not in the run); no retirement candidate) STILL
PRESENT with the markers of 1.0.157 and of 1.0.158, the same Charon and Aeneas exit
codes and messages; the ten with a caret requirement (`serde_json=1.0.154` in `aeneas-meta.md`,
`aeneas-reqparams.md`, `aeneas-tool.md` and `aeneas-toolcall.md`), which now resolve 1.0.158:
`meta-1` FIXED (a `patch=none` reproducer since AU13b, as recorded), the other nine STILL PRESENT,
as in the run of 2026-12-29. `serde_json` is opaque (not translated): the regenerated `Funs.lean`
and `Types.lean` are byte-identical (`Funs.lean` keeps its pin in `translation-pins.txt`), and
`translation.json` changes only in the 24 source paths (`serde_json-1.0.157` to
`serde_json-1.0.158`: 13 `map.rs`, 7 `value/mod.rs`, 2 `de.rs`, 1 `number.rs`, 1 `error.rs`) and the
line ranges of `from_slice` (2787–2789 to 2788–2790) and `from_str` (2829–2831 to 2830–2832); with
these mapped back it is byte-identical. Of the `Source:` lines of the 24 `serde_json` models (18 in
`FunsExternal.lean`, 6 in `TypesExternal.lean`), 22 are byte-equal to those of the regenerated
templates; the other two, of the `Iterator::next` models of `map::Iter` and `map::Values`, cite the
same file and range (`map.rs` 582:12–582:52) and name the macro invocation (lines 1077 and 1159) in
their own words, since the `sources` guard bans that word in `trusted/` (checked in fix round 1
against the templates of a translation run of `6c0f2ca7` in a scratch clone, exit 0, the tree left
clean). Tests with
`serde_json 1.0.158` resolved (`scripts/aeneas-translate.sh --check-deps`, exit 0; the lock:
`serde_json` 1.0.158 with the dependencies `itoa` 1.0.19, `memchr` 2.8.4, `serde` and `serde_core`
1.0.230 and `zmij` 1.0.23; `cargo update -p serde_json --precise 1.0.158` on a lock that resolves
1.0.157 changes that entry only), `RUSTUP_TOOLCHAIN=nightly-2026-11-25 cargo test --locked` with the
features of the translated configuration plus `macros` on the patched copy (patches 01–30),
2026-12-31: 1179 passed, 0 failed; the same at `ae0162d0` with 1.0.157 (resolved offline from a
cargo cache without 1.0.158): 1179 passed, 0 failed. The meta probe (the steps of
`patched-tests.yml`, "Run the meta probe", run locally: the lock seeded from the checked
`.llbc/work/Cargo.lock`, the graph, source and pin checks, `cargo test --frozen`): 7 passed, 0
failed (`cargo tree -e features -i serde_json`: `alloc`, `default`, `std`). `lake build --wfail Defs
Proofs Specs Rmcp RmcpExternal` (4063 jobs) and the guards `sources`, `build-log`, `axioms` (0
trusted and 0 native-code axioms), `claims` (20 claims, 0 problems) and `aeneas-archive` pass; every
`theorem` statement under `formal/specs`, `formal/proofs` and `formal/SPEC` is identical to
`ae0162d0` (comments stripped, whitespace normalised; 229 files, 0 differences). The `ORIGINAL`
linkage check passes on a throwaway clone of the committed tree (after `scripts/aeneas-translate.sh`
there, which left the tree clean): `Funs.lean` 722 blocks of the unmodified source, 714 identical
and 8 std trait instances equal up to committed-only fields, 3354 constants and 152 externals
elaborated alike; `scripts/linkage/controls.py`: 111 of 111 controls.

**`serde`, `serde_core`, `serde_derive` 1.0.230** (`PINNED_DEPS` bump of `serde_core` from
`1.0.229`, human decision SP1, 2026-12-09). `serde`, `serde_core` and `serde_derive` 1.0.229 were
yanked from crates.io and 1.0.230 published (none yanked); `serde` 1.0.230 requires `serde_core =
"=1.0.230"`, so a fresh resolution (CI resolves without a committed lockfile) picks 1.0.230 for all
three crates and the pin check of `scripts/aeneas-translate.sh --check-deps` failed (`BAD serde_core
on rmcp edges resolves to ['1.0.230'], pinned 1.0.229`); the reproducer `initialization-4`, which
pinned `serde ==1.0.229`, no longer resolved (Charon exit 1: "version 1.0.229 is yanked"). `serde`
and `serde_derive` are not in `PINNED_DEPS` (lead decision): the models rely on the derived
(de)serializers, but the pins fix both crates. `serde_core` 1.0.230 requires `serde_derive =
"=1.0.230"` and `serde_json` 1.0.157 requires `serde = "^1.0.220"`, both as
`[target."cfg(any())".dependencies]`, which Cargo resolves on every platform, and every `serde` from
1.0.220 on requires `serde_core` of its own version; a bump of `serde_core` or `serde_json`
re-checks this. Only `serde_core` is in `PINNED_DEPS`, for its translated trait declarations. Source
comparison of the crates as published (`diff -r` of `serde-1.0.229`/`-1.0.230`,
`serde_core-1.0.229`/`-1.0.230` and `serde_derive-1.0.229`/`-1.0.230` in the cargo registry; git
commits `7fc3b4c` to `0233d41`; `serde/src/core` is a copy of `serde_core/src`, identical to it in
both versions). The minimum Rust version goes from 1.56 to 1.71 (`serde`, `serde_core`) and the
build scripts stop emitting the cfgs for compilers older than 1.71 (`no_core_cstr`, `no_std_atomic`,
`no_std_atomic64`, `no_target_has_atomic`, `no_serde_derive`); the pinned `nightly-2026-11-25` never
set them, so the code they guard is compiled the same: (1) `serde_core/src/crate_root.rs`,
`de/impls.rs`, `ser/impls.rs`, `private/mod.rs` and `de/mod.rs` line 1258: the `cfg`s lose those
names (the `CStr`/`CString` and atomic impls, merged into one `atomic_impl!` list; `Content` and
`__deserialize_content_v1`); (2) `serde_core/src/lib.rs` and `serde/src/lib.rs`: the documentation
URL, and the `unstable` feature no longer enables `feature(never_type)` (in `serde` only under
`docsrs`; `unstable` is off in the translated configuration: `cargo tree -e features -i serde_core`
gives `alloc`, `default`, `rc`, `result`, `std`, and `-i serde` `alloc`, `default`, `derive`, `rc`,
`serde_derive`, `std`); (3) `serde_core/src/de/mod.rs`: `Display for Unexpected` (lines 405–410) and
the `i128`/`u128` messages (lines 1410, 1472) use inline format arguments (`{b}` for `{}`, `{s:?}`
for `{:?}`), the same text; the file keeps its 2392 lines and every line number, so the five trait
declarations that `Types.lean` and `translation.json` cite (`Error` 165 and its macro invocation at
304, `Deserialize` 554, `DeserializeOwned` 632, `Deserializer` 945, `Visitor` 1317) stay at their
lines; (4) `serde/src/private/de.rs` (one message in inline-argument form, the same text, and
`map_or(false, …)` replaced by `is_some_and(…)`; 1.0.229 lines 3247 on move up by 3),
`private/ser.rs` (one message, the same text), `private/mod.rs` and `serde/src/lib.rs` (cfgs as in
(1)), `integer128.rs` (the deprecation note of `serde_if_integer128!`); (5)
`serde_derive/src/ser.rs` and `de.rs`: the inherent impl generated for `#[serde(remote = "…")]` no
longer carries `#[automatically_derived]` (rmcp has no `serde(remote)`; the trait impls generated
for rmcp's types keep it), and `lib.rs` the documentation URL; (6) the manifests, the packaged
`Cargo.lock` (all three crates), `README.md` (`serde`, `serde_derive`) and `.cargo_vcs_info.json`.
No model, docstring or statement relies on any changed line: the trusted base cites only
`serde_core` (`DeserializeOwned`, `Deserialize`, the `Error` trait, whose supertrait is
`core::error::Error`), whose declarations are unchanged. Every current citation of `serde_core
1.0.229` was updated (`PINNED_DEPS`, `TOOLCHAIN.md`, three `FunsExternal.lean` docstrings, and the
pinned-crate citations of this file (the Aeneas and `rust-src` versions next to them are those of
the modelling run), sections "Public `request_state.rs` API externals", "`_meta` helper externals"
and its meta-probe paragraph); the reproducer `initialization-4` now pins `serde` and `serde_derive`
`=1.0.230` (re-run 2026-12-09: still present, the same messages). Records of runs made with 1.0.229
keep it (the `serde_json 1.0.157` paragraph above). `serde_core` is opaque and `serde` excluded: the
regenerated `Funs.lean` is byte-identical (it keeps its pin in `translation-pins.txt`), and
`Types.lean` and `translation.json` change only in the 5 source paths of the `serde_core` trait
declarations (`serde_core-1.0.229` to `serde_core-1.0.230`, at the same lines); with that path
mapped back both files are byte-identical. Tests with 1.0.230 resolved (`scripts/aeneas-translate.sh
--check-deps`), `RUSTUP_TOOLCHAIN=nightly-2026-11-25 cargo test --locked` with the features of the
translated configuration plus `macros` on the patched copy (patches 01–22), 2026-12-09: 1006 passed,
0 failed. The meta probe (`meta-probe/`, lock seeded from the checked `.llbc/work/Cargo.lock` as in
CI, no entry outside the seed; `serde`, `serde_core`, `serde_derive` 1.0.230, `serde_json` 1.0.157):
`cargo test --locked`, 7 passed, 0 failed (`cargo tree -e features -i serde_json`: `alloc`,
`default`, `std`).

**`chrono 0.4.46`** (`PINNED_DEPS` bump from `0.4.45`, human decision CP1, 2026-12-11). `chrono`
0.4.46 was published on crates.io on 2026-12-10 (0.4.45 is not yanked), so a fresh resolution picks
0.4.46 and the pin check of `scripts/aeneas-translate.sh --check-deps` failed
(`BAD chrono on rmcp edges resolves to ['0.4.46'], pinned 0.4.45`); with the pin bumped it passes
and every other pin is unchanged. Source comparison of the crates as published (`diff -r` of
`chrono-0.4.45` and `chrono-0.4.46`, each `.crate` downloaded from crates.io with the sha256 of the
index and of the cargo registry; minimum Rust version 1.62 in both, the same features, the same
dependencies): (1) the wasm cfg `target_arch = "wasm32"` becomes `target_family = "wasm"`
(`Cargo.toml`, `src/offset/utc.rs` lines 10, 90 and 103, `src/datetime/mod.rs` lines 1957, 1968 and
1979, `src/offset/local/mod.rs`; neither file changes length); on the translated
`x86_64-unknown-linux-gnu` configuration the same code is compiled, and the wasm branch of
`Utc::now` (lines 102–111) is now selected by `target_family = "wasm"` instead of
`target_arch = "wasm32"`, still only with chrono's `wasmbind` feature and not on emscripten, wasi or
linux (CP1b); (2) `src/format/formatting.rs`: `OffsetFormat::format` with `OffsetPrecision::Minutes`
rounds to at most `23:59` (`((off + 30) / 60).min(24 * 60 - 1)`, lines 412–418, two lines longer),
so an offset from ±23:59:30 to ±23:59:59 is written `±23:59`, not `±24:00`; every later line moves
down by 2 (`write_rfc3339` 504–564 to 506–566, `OffsetFormat::format` 395–469 to 395–471,
`write_hundreds` 614–623 to 616–625), the code unchanged; the docstrings of `ExtModel.rfc3339` and
`DateTime::to_rfc3339` state this (CP1a, trusted text only, no definition changes; rmcp reaches only
the offset `0` of `Utc`, whose text is unchanged); (3) `src/naive/date/mod.rs`: the ISO-week
constructor returns `None` instead of overflowing at the years `i32::MIN`/`i32::MAX`, and
`NaiveDateDaysIterator`/`NaiveDateWeeksIterator` gain an `end` bound (a corrected `next_back`, a new
`nth_back`); lines after 322 move (the cited `MAX_YEAR` 2446 to 2514, `MIN_YEAR` 2451 to 2519),
lines 102–104 (`NaiveDate`) stay; neither function is reached by rmcp; (4) `src/offset/local/*`
(tzdata index chunks, saturating transitions, time zone names up to 31 bytes and `_`): only `Local`,
which rmcp does not reach; (5) `src/lib.rs`: a documentation banner (CP1c): taken from the crate's
own text, chrono 0.4.46 declares itself deprecated and unmaintained and names the advisory
RUSTSEC-2026-0543; the advisory (rustsec.org, read 2026-12-11) is of type INFO "Unmaintained",
reported 2026-09-14 and issued 2026-11-17, "all versions are affected", no patched versions,
recommended alternatives `jiff` and `time`; (6) test-only edits (the new test
`test_offset_minute_rounding_no_24h_rollover` of `src/format/formatting.rs`, lines 954–989 in
`mod tests`; `datetime/serde.rs`, `naive/date/tests.rs`, `datetime/tests.rs`, `tests/wasm.rs`) and
the packaging files. `Utc::now`, the `Utc` instances, `FixedOffset`, the leap-second formatting and
the serde (de)serialization of `DateTime<Utc>` are unchanged, and the source of `to_rfc3339`
unchanged (its text changes only for offsets from ±23:59:30 to ±23:59:59, CP1a; rmcp formats only
the offset `0` of `Utc`); `src/format/parse.rs`, `naive/time/mod.rs`, `naive/datetime/mod.rs`,
`offset/mod.rs`, `offset/fixed.rs` and `traits.rs` are byte-identical, and `offset/utc.rs` and
`datetime/mod.rs` keep every line number. Every current citation of `chrono 0.4.45` was updated with
the re-derived lines (`PINNED_DEPS`, `TOOLCHAIN.md`, `FunsExternal.lean`, `TypesExternal.lean`,
`Proofs/External/Chrono.lean`, the `Annotated` and `RequestState` module and theorem docstrings,
`Defs/Annotated.lean`, `FINDINGS.md`, this file and the two comment citations of patch 02, whose
`annotated.rs` blob after the patch becomes `85af88c`); the record of the probe run of 2026-12-06
with `chrono = "=0.4.45"` keeps it. The regenerated `Funs.lean`, `Types.lean` and `translation.json`
change only in the `chrono` source paths (`chrono-0.4.45` to `chrono-0.4.46`, at the same lines: 22
in `translation.json`, 4 `Source:` lines in `Funs.lean` and 2 in `Types.lean`); with that path
mapped back all three are byte-identical (the `Funs.lean` hash in `translation-pins.txt` updated,
its two pinned lines (9713, 14783) unchanged). Tests with 0.4.46 resolved, 2026-12-11:
`RUSTUP_TOOLCHAIN=nightly-2026-11-25 cargo test --locked` with the features of the translated
configuration plus `macros` on the patched copy (patches 01–23): 1057 passed, 0 failed (the six
`an_*` included); upstream `cargo test -p rmcp --lib` with the same features: 742 passed, 0 failed;
the meta probe (lock seeded as in CI, no entry outside the seed, `chrono` 0.4.46): 7 passed, 0
failed. The `ORIGINAL` linkage check (`scripts/check-original-linkage.sh` on the committed tree)
passes, and its controls (`scripts/linkage/controls.py`) give 97 of 97 cases their expected outcome.

**`tracing 0.1.45`** (`PINNED_DEPS` bump from `0.1.44`, human decision TP1, 2026-12-15). `tracing`
0.1.45 was published on crates.io (its changelog is dated 2026-12-14; 0.1.44 is not yanked), so a
fresh resolution (CI resolves without a committed lockfile) picks 0.1.45 and the pin check of
`scripts/aeneas-translate.sh --check-deps` failed (`BAD tracing on rmcp edges resolves to
['0.1.45'], pinned 0.1.44`), and with it the translation, the linkage check and CI; with the pin
bumped it passes and every other pin is unchanged. Source comparison of the crates as published
(`diff -r` of `tracing-0.1.44` and `tracing-0.1.45` in the cargo registry, the sha256 of each
`.crate` equal to the checksum of the crates.io index, `9261c4c3…` for 0.1.45; git commits `2d55f6f`
to `d7c901a`): (1) `src/macros.rs` (3342 to 3319 lines): in the `span!` arms (0.1.44 lines 34–37,
65–68), the six `event!` arms with a `{ fields }` block (lines 627–630, 680–683, 737–740, 790–793,
842–845, 897–900) and `enabled!` (lines 1230–1232), the test `!interest.is_never()` moves into
`__macro_support::__is_enabled`, and `__CALLSITE.metadata()` is evaluated before
`__CALLSITE.interest()` instead of after it; `level_to_log!` calls the new function
`__macro_support::__level_to_log` (feature `log` only). (2) `src/lib.rs`: `__is_enabled(meta,
interest)` is `!interest.is_never() && (interest.is_always() || dispatcher::get_default(|d|
d.enabled(meta)))` (lines 1014–1018) instead of the same without the first conjunct, every caller of
0.1.44 having tested `!interest.is_never()` itself; the new `__level_to_log` (`cfg(feature =
"log")`); the lint `no_mangle_generic_items` leaves the `deny` list; documentation (the minimum Rust
version, an HTML warning block). (3) `src/instrument.rs`: a new method
`Instrumented::span_and_inner_pin_mut`; `src/span.rs`: documentation only (the
`await-holding-invalid-types` lint). (4) The manifest: minimum Rust version 1.65 to 1.71 (the pinned
`nightly-2026-11-25` is newer), `tracing-attributes` `0.1.31` to `0.1.32` (already the resolved
version before the bump), `tracing-core` `0.1.36` and the features unchanged; `CHANGELOG.md`,
`README.md`, the packaged `Cargo.lock` and `.cargo_vcs_info.json` change, and the directory
`test-macros` is no longer packaged. So every event of the translated configuration is enabled,
dispatched and skipped exactly as before: `level_enabled!` is unchanged, the `&&` keeps the short
circuit, the same `Interest` is read, and `DefaultCallsite::metadata` is a field read
(`tracing-core-0.1.37` `src/callsite.rs` lines 368–370), so moving it before `interest()` (which
registers the callsite on first use, lines 347–354) changes no value and no side effect; the feature
`log` is off (`cargo tree -e features -i tracing` in the translated configuration and in the test
configuration: `attributes`, `default`, `std`, `tracing-attributes`). The `__CALLSITE` static that
hunks S1 and V1 of patch 22 move out of the translation keeps its text, 14 lines higher
(`src/macros.rs` 885:8–896:10 to 871:8–882:10, the static of the event arm `(target: $target:expr,
$lvl:expr, { $($fields:tt)* })`), and with it the `name:` of the callsite (`"event <file>:<line>"`),
at 871–877 instead of 885–891; the `enabled` test of that event arm (lines 897–900) becomes lines
883–884. Patch 22's header (hunk S1, which also covers the V1 events),
`formal/trusted/issues/aeneas-handler.md` and the 06 H5c row of "Hunk-deletion trials of 2026-12-12
(AU7)" give both versions: the Aeneas errors of S1 and V1 were measured with 0.1.44, the pin then,
and re-measured by review on 2026-12-15 with 0.1.45 (Aeneas nightly-2026.12.08-0a8562f, Charon
0.1.338): the same error on this static at 871:8-882:10 (S1 with both events inline and its `prim`
module kept, as in AU7: Aeneas exit 2, "Detected groups of mixed mutually recursive definitions" on
`negotiate_protocol_version::__CALLSITE`, from `server.rs` 488:8-491:9 and 499:4-503:5, then 378
"Internal error" lines, as in AU7, then "Can't get the list of fields of this adt" for
`tracing_core::callsite::Identifier`; V1 with the original events of `issue_tool_name_warning`
inline, `prim` kept: the same mixed groups on the same static; a control run with 0.1.44 forced
gives the same lines, compared as sets, apart from line ranges and LLBC ids); the 06 H5c row is not
re-measured. The `name()` citation of V1 in "Why the behaviour is unchanged" gives 0.1.45 only
(updated). Every current citation of `tracing 0.1.44` was updated (`PINNED_DEPS`, `TOOLCHAIN.md`,
the patch-22 header, this file, `aeneas-handler.md`); the HSD1–HSD8 row of
`formal/docs/DECISIONS.md` and the records of the runs of 2026-12-07 keep it. Lock changes in the
fresh resolution of 2026-12-15 against the lock of 2026-12-14 (`tracing` 0.1.44): `tracing` 0.1.44
to 0.1.45, the only change in the normal-edge tree of the translated configuration
(`x86_64-unknown-linux-gnu`, 138 packages); `cargo update -p tracing --precise 0.1.45` on the lock
of 2026-12-14 changes nothing else. Independently of the pin, a fresh resolution now also gives
`tracing-subscriber` 0.3.24 (0.3.23; a dev-dependency of rmcp that no library test uses: no file
under `src/` of the patched copy names it; the event-capturing tests install their own `Subscriber`;
its `src/fmt/format/mod.rs` is byte-identical to 0.3.23's, so the subscriber-side note of H74, which
cites its lines 1332–1338, holds unchanged) and `httpdate` 1.0.4 (1.0.3; dev and build edges of the
test configuration only: its RFC 850 parser now requires the space before the time, `src/date.rs`
line 336), and, for other targets only, `jni`, `jni-macros` 0.22.4 to 0.22.5, a third `windows-link`
version, 0.100.0 (the lock of 2026-12-14 already had 0.2.1 and 0.101.0), and `combine`, `same-file`,
`walkdir`, `winapi-util` no longer resolved; `tracing-core` stays 0.1.37 and `tracing-attributes`
0.1.32. `tracing` and `tracing_core` are opaque in the Charon settings and no translated body names
them: the regenerated `Funs.lean`, `Types.lean` and `translation.json` are byte-identical to the
committed ones (no source path names `tracing`; `Funs.lean` keeps its pin, and
`translation-pins.txt` is unchanged), and two runs are byte-identical, the two git-ignored templates
included. Tests with 0.1.45 resolved, 2026-12-15: `RUSTUP_TOOLCHAIN=nightly-2026-11-25 cargo test
--locked` with the features of the translated configuration plus `macros` on the patched copy
(patches 01–25, the tree with the `ToolRouter` cycle): 1082 passed, 0 failed (among them
`hs_negotiate_tracing_events` and `hs_validate_and_warn_tool_name`, which capture the level, target
and fields of the events of S1 and V1); the upstream, unpatched `cargo test --locked -p rmcp
--no-default-features --features <F>,macros --lib`, `<F>` the features of the translated
configuration (toolchain from `rust-toolchain.toml`, `tracing` 0.1.45; run by both reviewers): 742
passed, 0 failed, the same count as CP1; the meta probe, run as the CI step does (lock seeded from
`.llbc/work/Cargo.lock`, no entry outside the seed, every `PINNED_DEPS` crate of its graph at its
pin, `tracing` 0.1.45): 7 passed, 0 failed. On that tree the `ORIGINAL` linkage check
(`scripts/check-original-linkage.sh` on the committed tree) passes, and its controls
(`scripts/linkage/controls.py`) give 98 of 98 cases their expected outcome. On BAIF `main` `29d09e1`
with the pin (before the `ToolRouter` cycle, patches 01–24): the translation is unchanged (637
targets), the build and the four guards pass, 1061 patched-copy tests pass, 0 failed, and the
linkage check passes with its controls 97 of 97.

## Auth metadata externals (translation patch 06, targets A04–A10)

Translation patch 06 (`formal/trusted/patches/06-auth-metadata.patch`; human decisions
2026-11-26 and 2026-11-27, AD1–AD8) lets the OAuth metadata URL and issuer checks of
`crates/rmcp/src/transport/auth.rs` translate: A04 `is_http_url`, A05
`is_disallowed_metadata_host`, A06 `is_allowed_metadata_url`, A07
`resolve_resource_metadata_url`, and A08–A10 through the patch-06 helpers
`check_authorization_response_issuer`, `check_authorization_metadata_issuer` and
`check_resource_metadata_resource` (the `validate_*` wrappers, which map the mirror enum
`IssuerError` to `AuthError` or read a field of the opaque `AuthorizationManager`, stay
unverified glue, AD1). It adds the module `auth::prim` (ten functions, opaque in the translation)
and makes the remaining code call only the standard-library and `url` functions below. Every
model is a definition in `formal/trusted/Rmcp/FunsExternal.lean` (section "`auth.rs` OAuth
metadata URL and issuer checks"), with its source cited in its docstring; `TypesExternal.lean`
is unchanged; `axioms.lock` stays empty. Seven new `opaque` constants (human decision AD4), which
add no axiom; their laws are not stated and are taken as hypotheses by the statements that need
them (as for patch 05):

| Opaque constant | Stands for | Why it is not computed |
|---|---|---|
| `ExtModel.urlScheme : Url → Str` | `Url::scheme` (`url-2.5.9/src/lib.rs` lines 902–904) | `url.Url` is abstract |
| `ExtModel.urlPath : Url → Str` | `Url::path` (lines 1390–1397) | as above |
| `ExtModel.urlFragment : Url → Option Str` | `Url::fragment` (lines 1544–1549) | as above |
| `ExtModel.urlPort : Url → Option U16` | the field `port`, `Url::port` (lines 1268–1270) | as above |
| `ExtModel.urlSerialization : Url → String` | the field `serialization` (line 237) | as above; its relation to the other components is not stated |
| `ExtModel.urlJoin : Url → List U8 → Result Url ParseError` | `Url::join` (lines 470–472) | the URL parser is not modelled (as `urlParse`) |
| `ExtModel.issuerUrl : Url → List U8 → String` | `auth::prim::issuer_url` (clone, `set_query(None)`, `set_fragment(None)`, `set_path`, `to_string`) | the `url` setters are not modelled |

Exact models (computable, so they can be evaluated; examples in
`formal/proofs/Proofs/External/Auth.lean`), with their Rust source (`nightly-2026-09-17` `rust-src` unless stated):

| Model | Source |
|---|---|
| `Url::port_or_known_default`: `urlPort`, else `ExtModel.defaultPort (urlScheme)` (`http`/`ws` 80, `https`/`wss` 443, `ftp` 21, else `None`) | `url-2.5.9/src/lib.rs` lines 1300–1302, `src/parser.rs` lines 185–192 |
| `<Url as PartialEq>::eq`: equality of `urlSerialization` | `url-2.5.9/src/lib.rs` lines 2830–2836 |
| `<Url as Clone>::clone`: the same value | `url-2.5.9/src/lib.rs` line 226 (`#[derive(Clone)]`) |
| `Url::scheme`, `path`, `fragment`, `join`: `ok` of the opaque value | `url-2.5.9/src/lib.rs` as in the table above |
| `Option::zip` | `core/src/option.rs` lines 1983–1992 |
| `str::eq_ignore_ascii_case`: equal bytes after `ExtModel.asciiLowercase` | `core/src/str/mod.rs` lines 2859–2861; `core/src/slice/ascii.rs` lines 66–87 (length test, then the path chosen by the `cfg` of lines 71–74), both paths: the chunked `eq_ignore_ascii_case_chunks::<16>`, lines 125–171, taken for at least 16 bytes on `x86_64` with `sse2` (the translated target) and `aarch64` with `neon`, and the simple loop `eq_ignore_ascii_case_simple`, lines 92–109, otherwise; `core/src/num/mod.rs` lines 737–739. The model covers both: each compares every index of the equal-length slices with `u8::eq_ignore_ascii_case` (the chunked path all full chunks, lines 145–152, then the last 16 bytes, lines 162–168) and returns `true` exactly when all pairs match |
| `prim::trim`: `ExtModel.trimWhitespace` (strip the UTF-8 encodings `ExtModel.whitespaceUtf8` of the 25 `White_Space` code points `ExtModel.whitespaceCodePoints` from both ends) | `core/src/str/mod.rs` lines 2186–2188 and 2377–2394, `core/src/str/pattern.rs` lines 265–273, 330–338, 684–721, 775–808, 902–933, 943–948, `core/src/char/methods.rs` lines 1088–1094, `core/src/unicode/unicode_data.rs` lines 148 and 906–929 |
| `prim::starts_with`: byte prefix (`<+:`) | `core/src/str/mod.rs` lines 1420–1422, `core/src/str/pattern.rs` lines 983–985 |
| `prim::strip_suffix`: byte suffix, then `take` | `core/src/str/mod.rs` lines 2486–2491, `core/src/str/pattern.rs` lines 1030–1050 |
| `prim::strip_dir_prefix`: byte prefix `prefix ++ "/"`, then `drop` | `format!` of `prefix` and `/`; `core/src/str/mod.rs` lines 2458–2460 with the pattern `&String`, whose `Pattern` impl, `alloc/src/string.rs` lines 2691–2711, forwards to the `&str` pattern (`strip_prefix_of`, lines 2709–2711); `core/src/str/pattern.rs` lines 1019–1026 and 983–985 |
| `prim::trim_start_slashes`: `dropWhile` of the byte 47 | `core/src/str/mod.rs` lines 2424–2431, `core/src/str/pattern.rs` lines 265–273 and 401–477; `'/'` is the single UTF-8 byte 47 |
| `prim::issuer_url`: `ok` of the opaque `issuerUrl` | `crates/rmcp/src/transport/auth.rs` lines 4567–4577 of the patched copy |
| `prim::debug_empty_resource_metadata`, `debug_unparsable_resource_metadata`, `warn_downgraded_resource_metadata`, `warn_disallowed_resource_metadata`: `ok ()` | `crates/rmcp/src/transport/auth.rs` lines 4579–4602 of the patched copy (`debug!`/`warn!` with `target: "rmcp::transport::auth"`, AD2) |

New trusted helpers (namespace `ExtModel`): `defaultPort`, `whitespaceCodePoints`,
`whitespaceUtf8`, `matchedPrefixLength`, `dropEncodedPrefixes`, `trimWhitespace`, with the
length lemmas `length_dropEncodedPrefixes_le`, `length_trimWhitespace_le`,
`length_trimWhitespace_le_max` and `length_dropWhile_le_max`. Stated exceptions (also in the
docstrings): the four logging functions do not model their side effect (a `tracing` event, which
changes no value of the translated code; a subscriber that panics or blocks is not modelled);
`Url::join` is assumed to return and not to panic (as `Url::parse`): its parser stores every
offset with `to_u32(..)?` (`url-2.5.9/src/parser.rs` lines 1752–1758), so an offset beyond
`u32::MAX` gives `Err(Overflow)`, and the assumption covers its internal panic sites
(`unwrap` at lines 554, 905, 941, 1053, 1405, `assert!` at 1465, 1485, `panic!` at 1525,
`debug_assert!`s at 404, 445, 509, 710, 754, 1620, 1626), with one stated exception (human
decision AD8, 2026-11-27): the `debug_assert!` at `src/parser.rs` line 1304
(`self.serialization.as_bytes()[segment_start - 1] == b'/'`, double-dot arm of `parse_path`),
active in the translated configuration, fails for a `file:` base whose last path segment is a
normalized Windows drive letter (`pop_path`, lines 1403–1415, does not pop it) joined with a
leading `..` or `%2e%2e` (or other percent-encoded double-dot) segment, so `Url::join` panics
where the model returns `ok`. Reproduced 2026-11-27 (scratch program, url 2.5.9, kept outside the
repository): `Url::parse("file://h/x/C:").unwrap().join("..")` and `.join("%2e%2e")` panic at
`parser.rs:1304:21` in a debug build and return `Ok(file://h/x/C:)` in a release build; a
reviewer's fuzzing found 595 such panics, all with a `file:` base, all at line 1304, none for
another scheme. A07 statements assume that the base URL's scheme is `http` or `https` (AD8).
`prim::issuer_url` returns `ok` also where Rust panics, for a discovery URL with neither query
nor fragment whose serialization is longer than `u32::MAX` bytes (stated exception, human
decision AD7; A09 statements take a premise bounding the URL). The setters
store lengths with `to_u32(self.serialization.len()).unwrap()` (`url-2.5.9/src/lib.rs` lines
1589, 1610, 1768, 1804). With `None`, `set_query` and `set_fragment` only truncate (1646 and 1589
are on the `Some` branches; 1610 converts a length cut at the old query or fragment start, a
`u32`); `set_path` converts at 1768 the length `L` without query and fragment and at 1804 the
length with the new path, which is shorter than the old one in every branch (the new path is
`""` or `/` and a substring of the old path without the 33- or 40-byte well-known segment; the
path parser writes serialized bytes back unchanged, only removes dot segments, and adds at most
two bytes), so 1804 never panics after 1768 passed. 1768 panics exactly when `L > u32::MAX`,
possible only without query and fragment, because `Url::parse` and `Url::join` check only the
start offsets of the components, not the total length. The `debug_assert!`s of the setters
(lines 1584, 1600, 1641: `#` and `?` at the stored starts) and the `assert!` of line 1609 hold
for every `Url` the parser and the setters build; `restore_after_path`'s `adjust` is not called.
The AD8 panic is not known to be reachable through the path parser that `set_path` runs: the new
path is `/` followed by a substring of a serialized path, and a scratch fuzz run (2026-11-27, url
2.5.9 debug build) of the `issuer_url` setter sequence on `file:` URLs built from drive letters
and dot segments, about 2.9 million paths, found no panic.
`prim::trim` is defined on every `Str` and equals Rust's char-level trim on valid
UTF-8 (every Rust `&str`): at a char boundary the bytes begin with the encoding of a char exactly
when that char is there (UTF-8 is prefix-free), and they end with it exactly when it is the last
char (an encoding is a lead byte followed by continuation bytes). Each external has a proved spec
theorem `<generated name>_spec` in `Proofs.External.Auth` (no `sorry`; the axiom audit accepts
the build with 0 trusted axioms), plus `whitespaceUtf8_eq` (the byte strings of
`whitespaceUtf8` are `utf8` of the one-char strings of `whitespaceCodePoints`, by kernel
evaluation) and `decide` examples of `trimWhitespace` and `defaultPort`. The root
`formal/proofs/Proofs.lean` needs `public import Proofs.External.Auth`.

**White_Space table check** (2026-11-26, scratch program compiled with the pinned
`rustc 1.100.0-nightly (923c95cdf 2026-09-16)`, kept outside the repository): the set of all
`char`s `c` (U+0000–U+10FFFF) with `c.is_whitespace()` equals the 25 code points of
`ExtModel.whitespaceCodePoints`, in order; `char::encode_utf8` of each gives exactly the bytes of
`ExtModel.whitespaceUtf8`; and `str::trim` of `"{l}{r}a\u{200b}b{r}{l}"` is `"a\u{200b}b"` for
all 625 pairs `l`, `r` of these chars (U+200B, not `White_Space`, kept).

Tests (all in `crates/rmcp/src/transport/auth.rs`, `mod tests`, unchanged by patch 06; the
`d5_*` tests are the boundary tests that `02-phase2-tests.patch` adds for these targets, AD5;
they pass on the patched copy: `cargo test --locked -p rmcp --lib --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros`
in a copy of `.llbc/work/` after `scripts/apply-patches.sh` with patches 01–06, 2026-11-27, repository toolchain 1.96: 860
passed, 0 failed, including the thirteen AD5 tests; the same 860 pass on the patch-01..05 copy and
on the upstream copy with patches 01 and 02 only):

| Models | Exercised by |
|---|---|
| `Url::scheme`, `Url::host_str` (A04 `is_http_url`) | `rejects_non_http_resource_metadata_parameter` (`file:`), `parses_resource_metadata_parameter` |
| `Option::zip`, `str::eq_ignore_ascii_case`, `Url::port_or_known_default` (`is_same_origin`, A07) | `parses_resource_metadata_parameter`, `parses_cross_origin_resource_metadata_parameter`, `parses_loopback_resource_metadata_parameter_for_loopback_resource` (explicit ports 9000 and 8080), `discovery_get_follows_same_origin_redirects` |
| `prim::trim`, `Url::parse`, `Url::join` (A07) | `parses_relative_resource_metadata_parameter`, `keeps_same_origin_resource_metadata_parameter_for_private_resource` (relative values joined to the base) |
| `prim::warn_downgraded_resource_metadata` (A07) | `rejects_http_resource_metadata_parameter_for_https_resource`, `resource_metadata_parameter_rejects_https_downgrade` (5 cases) |
| `prim::warn_disallowed_resource_metadata`; A05/A06 hosts, `metadata_resolver::prim::{ends_with, trim_end_dots}` | `rejects_disallowed_host_resource_metadata_parameter` (4 cases, among them `localhost`), `cross_origin_private_resource_metadata_parameter_follows_policy`, `metadata_url_checks_bracketed_ipv6_literals`, `metadata_url_allows_private_literals_only_when_opted_in`, `metadata_url_allows_http_authorization_server_for_https_resource` |
| A08: `IssuerError` and its mapping, `str::to_owned` | `validate_authorization_response_issuer_accepts_valid_cases`, `validate_authorization_response_issuer_rejects_invalid_cases`, `invalid_issuer_does_not_consume_authorization_state` |
| A09: `prim::strip_dir_prefix`, `prim::strip_suffix`, `prim::trim_start_slashes`, `prim::issuer_url`, `trim_root_slash`/`is_root_url` | `authorization_metadata_accepts_oidc_path_inserted_issuer`, `authorization_metadata_accepts_oidc_path_appended_issuer`, `authorization_metadata_rejects_mismatched_issuer`, `authorization_metadata_allows_missing_issuer_when_configured`, `authorization_metadata_rejects_missing_issuer_by_default`, `authorization_metadata_allows_only_root_trailing_slash_equivalence`, `protected_resource_metadata_preserves_non_root_issuer_trailing_slash`, `protected_resource_metadata_supports_authorization_server_path_insertion` |
| A10: `Url::fragment`, `<Url as PartialEq>::eq`, `<Url as Clone>::clone`, `prim::starts_with`, `metadata_resolver::prim::ends_with` | `protected_resource_discovery_rejects_{mismatched_resource, missing_resource, resource_that_is_not_a_url, resource_with_fragment}`, `resource_identifier_matching_allows_matching_host_or_parent_path` |

Boundary tests of patch 02 (AD5; a mutation of the code, such as a renamed host or an
ASCII-only trim, makes them fail): `d5_a05_metadata_host_names` (the cloud-metadata host names
and the `.localhost` suffix of hunks H1/H2), `d5_a07_resolve_trim_empty_unparsable`
(`prim::trim` on a value with surrounding whitespace, also checked above against `str::trim`;
`prim::debug_empty_resource_metadata` and `prim::debug_unparsable_resource_metadata`),
`d5_a07_same_origin` (hosts that differ only in ASCII case, and the port cases of
`is_same_origin`), `d5_a09_issuer_root_slash` (`trim_root_slash`, `is_root_url`),
`d5_a08_response_issuer_paths` and `d5_a09_metadata_issuer_paths` (every `IssuerError` and
`AuthError` path of A08 and A09, including the OIDC path-appended form),
`d5_a09_expected_issuer_forms` (every discovery-URL form of
`expected_issuer_for_authorization_metadata_url`, including repeated leading slashes for
`prim::trim_start_slashes`), `d5_a06_private_ip_targets` (private and loopback IPv4/IPv6 literals
through H4, with and without `allow_private`), `d5_a10_resource_identifier_port` (the port
clause of `is_resource_identifier_valid`, and the exact `ResourceMismatch` payload),
`d5_a06_non_http_target` (an `ftp:` target is refused by A06 with and without `allow_private`,
and an absolute `ftp:` parameter makes A07 return `None`: the `is_http_url` check of the
target), `d5_a06_loopback_base_target` (with a loopback base, a cloud-metadata IP literal or
host name is still refused, while a loopback target is allowed: the order of the metadata-host
check and the loopback exemption), `d5_a07_resolve_parse_before_join` (the parameter
`https:public.example/x`, which `Url::parse` accepts as an absolute URL and `Url::join` would
resolve against the base, gives `https://public.example/x`: H5 tries `Url::parse` first and
joins only on its error) and `d5_a10_resource_identifier_scheme` (an `http:` resource for an
`https:` base with the same host, port and path is refused: the scheme clause of
`is_resource_identifier_valid`). Reviewers' mutation runs (2026-11-27; one run of 60 mutants of
the patch-06 targets plus earlier, smaller runs): after the AD5 extensions every non-equivalent
mutant tried is killed. The surviving mutants are equivalent: m01 (`host_str().is_some()` in
A04: every `http(s)` URL has a host), m18 (`is_http_url` in A07's same-origin branch: equivalent
under the AD8 premise that the base is `http` or `https`), m20 (the downgrade check written
`== "http"`: the same return value; it differs only in which `tracing` event is emitted, a
stated exception), m39 (`set_path("/")` for an empty issuer path: for special schemes the path
is never empty), m40 (`|| path == oidc_prefix`), m51 and m60 (equality fast paths), and the
unreachable `None` arm of H4. The opaque values are not
checked by any test (they are not computed); the tests exercise the Rust functions on the paths
the targets take.

**Clippy.** The property checked is that patch 06 adds no warning. `cargo clippy -p rmcp --lib
--no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth`
(the translated feature configuration), with and without `macros`, on the patch-01..05 copy and
on the patch-01..06 copy (2026-11-26, with the AD5 tests in patch 02): the same set of warnings
on both copies (same lint, file and message; only line numbers in `auth.rs` move), none of them
`clippy::nonminimal_bool` (AD3) or `clippy::enum_variant_names` (AD6: `IssuerError`'s variants
copy the names of the `AuthError` variants exactly, so all begin with `Authorization`; without
the allow clippy reports "all variants have the same prefix"). The totals depend on the
toolchain, not on `macros`: 10 with the repository toolchain 1.96 (clippy 0.1.96; nine dead-code
warnings and the patch-05 `redundant_closure`), 29 with the pinned `nightly-2026-09-17` (the
same ten plus 18 `clippy::result_large_err` and one `clippy::question_mark` on the
`else { return None; }` chain of `expected_issuer_for_authorization_metadata_url`, which H7
keeps), each on both copies, with and without `macros`.

**Linkage of the auth metadata targets** (plan Section 19). A04–A10 and their helpers are
`PATCH06_TARGETS` (linkage `patch-06`, AD1; A04 and `is_same_origin` translate unmodified, but
A04's Lean does not build without hunk H3 and `is_same_origin` is reached only from A07). For the
linkage run `scripts/check-original-linkage.sh` drops the seven patch-06 start points and the
opaque entry `rmcp::transport::auth::prim` from the copy's Charon settings. Runs (2026-11-26,
Aeneas `nightly-2026.11.24-fb44cb4`, Charon `0.1.324`, Rust `nightly-2026-09-17`), in a scratch
clone of the repository at `94a3c1b` with this change and the lead-owned Charon settings,
script and pin changes committed on top (scratch commit
`70d7787619defc3e0e88886b277db0b1720f00b7`, without this evidence section): `scripts/apply-patches.sh`
exit 0; `scripts/aeneas-translate.sh` exit 0 (all 100 targets defined, no `sorry`, `Funs.lean`
matches its pin, re-translation byte-identical to the committed output); `lake build --wfail Defs
Proofs Specs Rmcp RmcpExternal` exit 0; `scripts/lean-guard.sh` `build-log`, `sources` and
`axioms` exit 0 (0 trusted axioms, 0 native-code axioms); `scripts/check-original-linkage.sh`
exit 0 (65/42/37/10 blocks identical; 520 constants and 41 externals elaborated identically).

## Header-value externals (translation patch 07, targets G01–G04)

Translation patch 07 (`formal/trusted/patches/07-mcp-headers.patch`; human decisions GD1 and GD2,
2026-11-27) lets the SEP-2243 header-value encoding of
`crates/rmcp/src/transport/common/mcp_headers.rs` translate: G01 `requires_base64`, G02
`is_tchar`, G03 `encode_header_value` and G04 `decode_header_value` (linkage `patch-07` for all
four). It adds the private module `mcp_headers::prim` (eight functions, opaque in the translation,
each the original expression) and makes the remaining code call only the standard-library
functions below. Every model is a definition in `formal/trusted/Rmcp/FunsExternal.lean` (section
"`mcp_headers.rs` header-value encoding"), with its source cited in its docstring;
`TypesExternal.lean` is unchanged; there is no new `opaque` constant, and `axioms.lock` stays
empty. Stated exceptions: none.

Exact models, with their Rust source (`nightly-2026-09-17` `rust-src` unless stated; `Source:`
lines of the `prim` functions refer to the patch-01..07 copy):

| Model | Source |
|---|---|
| `prim::has_control_or_non_ascii` (`mcp_headers.rs` lines 415–419): some byte below `0x20` or above `0x7E` (`ExtModel.isControlOrNonAsciiByte`), on every `Str` (GD2) | `value.chars().any(\|c\| (c as u32) < 0x20 \|\| (c as u32) > 0x7E)`: `core/src/str/mod.rs` lines 1079–1081, `core/src/str/iter.rs` lines 35–43, `core/src/iter/traits/iterator.rs` lines 2897–2910 |
| `prim::starts_with`, `prim::ends_with` (lines 421–427): byte prefix (`<+:`), byte suffix (`<:+`) | `core/src/str/mod.rs` lines 1420–1422 and 1445–1450, `core/src/str/pattern.rs` lines 983–985 and 1030–1035 |
| `prim::strip_prefix`, `prim::strip_suffix` (lines 429–435): byte prefix then `drop`, byte suffix then `take` | `core/src/str/mod.rs` lines 2458–2460 and 2486–2491, `core/src/str/pattern.rs` lines 1019–1026 and 1030–1050 |
| `prim::wrap_sentinel` (lines 437–439): `"=?base64?" ++ t ++ "?="` for the string `t` of the argument, `ExtModel.growString`; `fail undef` off UTF-8 | `format!`, `alloc/src/macros.rs` lines 113–119, `alloc/src/fmt.rs` lines 651–662; the constants, `crates/rmcp/src/transport/common/http_header.rs` lines 13–14 |
| `prim::base64_encode` (lines 441–443): `ExtModel.b64StdPad` of the bytes, one ASCII `Char` per byte, `ExtModel.growString` | `base64-0.23.1`: `src/prelude.rs` line 19, `src/engine/general_purpose/mod.rs` lines 337–343, 436, 487, `src/engine/mod.rs` lines 148–164, `src/encode.rs` lines 101–146, `src/alphabet.rs` lines 251–262 |
| `prim::base64_decode` (lines 445–447): `fail panic` if the buffer estimate `ExtModel.b64StdDecodedLenEstimate` exceeds `isize::MAX` (GD2), otherwise `ExtModel.b64StdPadDecode` of the bytes | `base64-0.23.1`: `src/engine/mod.rs` lines 277–301, `src/engine/general_purpose/decode.rs` lines 15–21, 37–90, 184–217, `src/engine/general_purpose/decode_suffix.rs` lines 13–170, `src/engine/general_purpose/mod.rs` lines 341–342 |
| `char::is_ascii_alphanumeric`: code point in 48–57, 65–90 or 97–122 | `core/src/char/methods.rs` lines 2184–2186 |
| `<[T]>::last`: `getLast?` | `core/src/slice/mod.rs` lines 283–285 |
| `Option<&T>::copied`: the identity (a shared borrow is its value in the translation) | `core/src/option.rs` lines 2135–2145 |

New trusted helpers (namespace `ExtModel`): `isControlOrNonAsciiByte`, `urlToStd`, `stdToUrl`,
`b64StdPad`, `padBody`, `b64StdPadDecode`, `b64StdDecodedLenEstimate`, with the length lemmas
`length_padBody_le` and `b64StdPadDecode_length_le`. Padded standard Base64 renames the alphabet of
the reviewed Base64url models `ExtModel.b64` and `ExtModel.b64Decode`, which are unchanged (GD2):
`STANDARD` and `URL_SAFE` share the 62 symbols of the values 0–61 and differ only in 62
(`+`/`-`) and 63 (`/`/`_`), and the engine code is the same for both. Each external has a proved
spec theorem `<generated name>_spec` in `Proofs.External.Base64Std` (no `sorry`; the
models that can fail also have `_fail` theorems, and `wrap_sentinel_not_utf8` gives the
`fail undef` of `prim::wrap_sentinel` off UTF-8), and the module proves the laws: the round trip
`b64StdPadDecode_b64StdPad` (`b64StdPadDecode (b64StdPad x) = some x`), canonicity
`b64StdPadDecode_eq_some_iff` (the decoder accepts exactly the outputs of `b64StdPad`),
`visible_of_mem_b64StdPad` (every encoded byte is in `0x21`–`0x7E`), `length_b64StdPad`
(`4 ⌈n / 3⌉` bytes, Rust's `encoded_len(n, true)`), and the byte-vs-char lemma
`any_isControlOrNonAsciiByte_utf8`: on the UTF-8 bytes of a string the byte model equals the
char-level test of Rust (GD2), so `has_control_or_non_ascii_spec_utf8` states the Rust behaviour
for every `&str`. The root `formal/proofs/Proofs.lean` needs
`public import Proofs.External.Base64Std`.

**Base64 differential check** (2026-11-27, scratch program with `base64 = "=0.23.1"`, compiled
with the repository toolchain 1.96, kept outside the repository): `BASE64_STANDARD` gives exactly
the values of the `decide` vectors of `Proofs.External.Base64Std` (`""`, `Zg==`, `Zm8=`,
`Zm9vYmFy`, `+/8=` from `[251, 255]`; `decode` of `""` is `Ok([])`, of `+/8=` is `[251, 255]`,
and `Zg`, `Zg=`, `Z===`, `-_8=`, `Zh==`, `Zg==Zg==`, `====` are errors). Canonicity on the Rust
side: for every input of length at most 7 over the bytes `AQgw+/-_=!` (11,111,111 inputs, 1,465
accepted) and of length at most 8 over `Ag/=-!` (2,015,539 inputs, 8,611 accepted), whenever
`decode(s)` is `Ok(y)`, `encode(y)` is `s`; and for 64 inputs of lengths 0–63, `encode` has
`(n + 2) / 3 * 4` bytes, all in `0x21`–`0x7E`, and `decode` returns the input. This is the Rust
side of `b64StdPadDecode_eq_some_iff` and `b64StdPadDecode_b64StdPad`.

**Differential checks by the reviewers** (2026-11-27; a reviewer record: the reviewers' programs
are not in the repository, and these figures were not re-run by the author of this record).
Review round 1 of the translation stage: 586,638 outputs of the translated Lean functions
G01–G04 and of the models above were byte-identical to those of `base64` 0.23.1 and of the Rust
functions on the same inputs; and on 51,580 strings the Rust side satisfies
`decode_header_value(&encode_header_value(v)) == Some(v)`, `HeaderValue::from_str` accepts every
encoding, and no encoding starts or ends with SP or HTAB or has a byte outside `0x20`–`0x7E`.
Review round 3, with fresh seeds 4242027 and 777001: 169,802 and 1,118,076 output lines of the
translated Lean functions were byte-identical to those of the upstream Rust functions with
`base64 = "=0.23.1"`; and the patched Rust functions (patches 01–07) against the upstream ones:
1,188,404 comparisons, 0 differences.

Blob ids of `crates/rmcp/src/transport/common/mcp_headers.rs` (`git hash-object`, abbreviated):
upstream `9882884`; after patches 01–06 `4ee60aa` (patch 02 appends the five GD3 tests; patches
01 and 03–06 do not touch the file); after patches 01–07 `a8f6185` (the `index` line of patch
07).

Tests (all in `crates/rmcp/src/transport/common/mcp_headers.rs`, `mod tests`: the upstream tests
and the five GD3 tests `g07_*` that patch 02 appends; patch 07 changes no test). They pass on
both patched copies. Recorded run (2026-11-27, repository toolchain 1.96): a copy of `.llbc/work/`
after `scripts/apply-patches.sh`; the script deletes `Cargo.lock` in the copy, so the workspace
`Cargo.lock` is copied into it (or `cargo generate-lockfile` is run there) before `cargo test
--locked -p rmcp --lib --no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros`:
865 passed, 0 failed with patches 01–07, and 865 passed, 0 failed with patches 01–06 (both
copies carry patch 02 and so the GD3 tests); among them the 64 tests of `mcp_headers`, 5 of them
GD3 tests. The integration test `rejects_decoded_base64_param_mismatch_with_32020` named in the
table (`crates/rmcp/tests/`) is not part of these `--lib` runs.

| Models (and target paths) | Exercised by |
|---|---|
| G01: `<[T]>::first`, `<[T]>::last`, `Option<&u8>::copied` (leading/trailing space or tab) | `encode_header_value::wraps_leading_whitespace`, `wraps_trailing_whitespace`; `decode_header_value::round_trips_with_encode` (`" padded "`); `g07_requires_base64_boundaries` (`""`, `" "`, `"\t"`, `"a b"`, `"a\tb"`); `g07_round_trip_and_header_safe` (`" a"`, `"a "`, `"\t"`) |
| G01: `prim::has_control_or_non_ascii` | `encode_header_value::wraps_non_ascii` (`café`), `wraps_control_characters` (`\n`), `wraps_crlf_injection_attempt` (`\r\n`); `passes_plain_ascii_through`, `passes_internal_spaces_through` (false on printable ASCII); `g07_requires_base64_boundaries` (U+001F, DEL, U+0080, `é` true; `~` false) |
| G01: `prim::starts_with`, `prim::ends_with` | `encode_header_value::wraps_sentinel_collision`; the passing cases above (false); `g07_requires_base64_boundaries` (sentinel exactly, with a payload, overlapping `=?base64?=`; prefix or suffix alone, prefix not at the start, suffix not at the end) |
| G02: `char::is_ascii_alphanumeric`, `char::from(u8)` and the `==` chain | `validate_param_header_annotations::accepts_primitive_types` (`Region`, `Count`, `Flag`), `rejects_non_token_header_name` (`bad:name`); all fifteen punctuation tchars (`-` among them) are pinned by `g07_is_tchar_boundaries` (each punctuation tchar, the alphanumeric bounds, the delimiters and other non-tchars, the count 77 over ASCII); `g07_mutation_vectors` (the count 77 over all chars `U+0000`–`U+10FFFF`) |
| G03: `prim::base64_encode`, `prim::wrap_sentinel`, `str::to_owned` | every `encode_header_value::*` test (`assert_wrapped` checks the prefix; the passing cases compare the value) and `decode_header_value::round_trips_with_encode` (six values, three of them wrapped: `café`, `" padded "`, `"line1\nline2"`; all six decoded back); `g07_round_trip_and_header_safe` (thirteen values, round trip and header safety); `g07_mutation_vectors` (the standard alphabet in encoding: `é?` gives `=?base64?w6k/?=`, `é>` gives `=?base64?w6k+?=`, `\t~~` gives `=?base64?CX5+?=`) |
| G04: `prim::strip_prefix`, `prim::strip_suffix`, `prim::base64_decode`, `String::from_utf8`, `?` | `decode_header_value::round_trips_with_encode`, `decode_header_value::rejects_invalid_base64` (`!!!not-base64!!!` inside the sentinel gives `None`); the `validate_request_headers` tests (`accepts_matching_method_and_name`, `rejects_name_mismatch`, `accepts_matching_param`, `rejects_param_mismatch`, `accepts_matching_nested_param`) decode plain values (no sentinel); the integration test `rejects_decoded_base64_param_mismatch_with_32020` (`crates/rmcp/tests/test_streamable_http_standard_headers.rs`, sentinel `=?base64?ZXUtY2VudHJhbDE=?=`); `g07_decode_header_value_boundaries` (inner `None` arm, non-UTF-8, invalid and non-canonical Base64, untrimmed white space); `g07_round_trip_and_header_safe`; `g07_mutation_vectors` (standard alphabet `Pz8/`, `fn5+` decoded, URL-safe `Pz8_`, `fn5-` give `None`; suffix stripped at the end only, prefix stripped once; trailing NUL of `AA==` kept) |

Paths that no upstream test reaches, and the GD3 test of patch 02 that pins each (expected values
computed from the upstream source, not from the Lean model):

- G01 on the empty string (`false` before any byte is read): `g07_requires_base64_boundaries`
  (`""` is `false`); `g07_round_trip_and_header_safe` (`""` encodes to itself and decodes back).
- G01 on U+001F (the bound of the control test): `g07_requires_base64_boundaries` (`"\u{1f}"`
  and `"a\u{1f}b"` are `true`; also DEL, U+0080 and `é` `true`, `~` (0x7E) `false`).
- G01 sentinel placement: `g07_requires_base64_boundaries` (`=?base64??=`, `=?base64?abc?=` and
  the overlapping `=?base64?=` are `true`; `=?base64?abc`, `=?base64?`, `abc?=`,
  `x=?base64?abc?=`, `=?base64?=x` and `=?base64?a?=b` are `false`: the prefix must start and
  the suffix must end the value).
- G02 for the fifteen punctuation chars (`!#$%&'*+-.^_\`|~`), in particular the quote of
  the GD1 workaround `char::from(b'\'')`: `g07_is_tchar_boundaries` (each of the fifteen
  punctuation tchars, the quote again on its own, the alphanumeric bounds, the delimiters
  `"(),/:;<=>?@[\]{}`, space, tab, NUL, DEL, `é`, U+FF07, and exactly 77 tchars among the 128
  ASCII chars).
- G04 for a value with the prefix but without the suffix (the inner `None` arm of hunk M4):
  `g07_decode_header_value_boundaries` (`=?base64?abc`, `=?base64?`, `=?base64?=` and
  `=?base64?/w==` are returned unchanged, as are values without the prefix: `us-west1`, `""`,
  `abc?=`, ` =?base64?YQ==?=`).
- G04 for a sentinel whose Base64 decodes to bytes that are not UTF-8 (`String::from_utf8`
  error): `g07_decode_header_value_boundaries` (`/w==` = `FF`, `wyg=` = `C3 28` give `None`).
- G04 for invalid or non-canonical Base64: `g07_decode_header_value_boundaries` (`!!!!`, `abc`,
  `YQ=`, `YQ===`, `YQ`, and the non-zero trailing bits `YR==`, `YWJ=` give `None`; the empty
  payload gives `Some("")`, `YQ==` gives `Some("a")`).
- G04 with white space around the payload (not trimmed before decoding):
  `g07_decode_header_value_boundaries` (`=?base64? YQ==?=`, `=?base64?YQ== ?=` give `None`).
- G01 sentinel placement, further look-alikes: `g07_mutation_vectors` (`=?base64?a=`, `=?x?=`,
  `=?base64x?=` are `false`: the suffix is `?=`, not `=`, and the prefix is exactly `=?base64?`).
- G03 and G04 with the two symbols of the standard alphabet that differ from Base64url (`+`,
  `/`): `g07_mutation_vectors` (`é?` encodes to `=?base64?w6k/?=`, `é>` to `=?base64?w6k+?=`,
  `\t~~` to `=?base64?CX5+?=`; `=?base64?Pz8/?=` decodes to `???`, `=?base64?fn5+?=` to `~~~`;
  the URL-safe `=?base64?Pz8_?=` and `=?base64?fn5-?=` give `None`).
- G04 suffix stripped at the end only, prefix stripped once: `g07_mutation_vectors`
  (`=?base64?YQ==?=x` and `=?base64?YQ==?= ` are returned unchanged; `=?base64?YQ==?=?=` and
  `=?base64?=?base64?YQ==?=` give `None`).
- G04 with a trailing NUL byte in the decoded bytes: `g07_mutation_vectors` (`=?base64?AA==?=`
  gives `Some("\0")`).
- G02 over all chars: `g07_mutation_vectors` (exactly 77 of the chars `U+0000`–`U+10FFFF` are
  tchars, so no non-ASCII char is one).
- G03 with G04, round trip and header safety: `g07_round_trip_and_header_safe` (for `""`, `" a"`,
  `"a "`, `"\t"`, `"\r\n"`, `"x\ny"`, `"é"`, four sentinel look-alikes, `"a'b"` and a 1200-byte
  ASCII string: decoding the encoding gives the value back, the encoding has only bytes
  `0x20`–`0x7E`, neither starts nor ends with SP or HTAB, is accepted by
  `http::HeaderValue::from_str`, and differs from the value exactly when `requires_base64`
  holds).

Mutation check (the record of the header of `formal/trusted/patches/02-phase2-tests.patch`;
re-run on 2026-11-27 after the last cases were added, scratch copy with patches 01–07, the same
`cargo test` command filtered to `transport::common::mcp_headers`, 64 tests; each mutant alone;
the failing tests are listed exactly). Kills of patch 07's rewrites: dropping the
`c == char::from(b'\'')` disjunct of `is_tchar` fails `g07_is_tchar_boundaries` and
`g07_mutation_vectors`; changing the inner `None` arm of `decode_header_value` to `None` fails
`g07_decode_header_value_boundaries`, `g07_round_trip_and_header_safe` and
`g07_mutation_vectors` (no upstream test); replacing `prim::strip_suffix` or `prim::strip_prefix`
by `Some(s)` fails those three g07 tests and the upstream `round_trips_with_encode`; `> 0x7F` for
`> 0x7E` in `prim::has_control_or_non_ascii` fails `g07_requires_base64_boundaries` alone; `||`
for `&&` in the sentinel test of `requires_base64` fails `g07_requires_base64_boundaries` and
`g07_mutation_vectors`. Three mutants of the `prim` bodies that a review mutation run found
surviving every `mcp_headers` test are killed by cases added on 2026-11-27 (each fails exactly
one test): `< 0x1F` for `< 0x20` in `prim::has_control_or_non_ascii` and `s.contains(suffix)`
for `s.ends_with(suffix)` in `prim::ends_with` fail `g07_requires_base64_boundaries` (on
`"\u{1f}"` and `"=?base64?=x"`); `BASE64_STANDARD.decode(value.trim())` in
`prim::base64_decode` fails `g07_decode_header_value_boundaries` (on `"=?base64? YQ==?="`). Five
further mutants that a second review mutation run found surviving are killed by
`g07_mutation_vectors` (each fails it alone): `URL_SAFE` imported as `BASE64_STANDARD` in `prim`
(encode and decode; on `é?`), `prim::strip_suffix` as `s.rfind(suffix).map(|i| &s[..i])` or as
`s.find(suffix).map(|i| &s[..i])` (both on `"=?base64?YQ==?=x"`), `ends_with(value, "=")` for the
suffix in `requires_base64` (on `"=?base64?a="`) and `prim::base64_decode` dropping trailing NUL
bytes (on `AA==`). Seven further mutants are killed by the cases of the further round (each
fails `g07_mutation_vectors` alone): in `prim::has_control_or_non_ascii`, `c as u8` for
`c as u32` in the `> 0x7E` test or in both (truncating cast; on `Ł`; changing only the `< 0x20` cast is
equivalent), the `> 0x7E` test limited to the BMP
(`&& (c as u32) <= 0xFFFF`; on U+1F600), `.chars().take(256).any(..)` (on the 257-char value)
and NUL allowed (`(1..0x20)` for `< 0x20`; on `"\0"`); `prim::starts_with` and
`prim::strip_prefix` comparing the prefix ASCII-case-insensitively (on `=?BASE64?x?=` and
`=?BASE64?YQ==?=`); `prim::base64_decode` removing CR and LF before decoding (on
`=?base64?YQ\n==?=`). Ten mutants survive every test and are equivalent: in
`prim::has_control_or_non_ascii`, `c.is_control() || !c.is_ascii()` and
`c.is_ascii_control() || !c.is_ascii()` (the same set: below `0x20`, `0x7F`, above `0x7F`);
`trim_start` before `starts_with` or `trim_end` before `ends_with` in `prim` (`requires_base64`
has returned `true` before on any value whose first or last char is white space: space and tab
are checked, every other white space char is a control or non-ASCII char); dropping the tab
from the first-byte test, from the last-byte test, or from both, in `requires_base64` (a tab is
below `0x20`, so `prim::has_control_or_non_ascii` returns `true` on any value holding one);
dropping the `is_empty` early return of `requires_base64` (the empty value has no first or last
byte, no char, and does not start with the prefix: `false` either way); stripping the suffix
before the prefix in `decode_header_value` (both orders succeed exactly when the value is the
9-byte prefix, then any text, then the 2-byte suffix, the two not overlapping, and give the same
inner part; otherwise both return the value unchanged); and `value.trim().to_owned()` in the
else branch of `encode_header_value` (reached only when `requires_base64` is false, so the value
has no leading or trailing space or tab and no control or non-ASCII char, and `trim`, which
removes Unicode White_Space chars, removes nothing).

**Clippy.** The property checked is that patch 07 adds no warning. `cargo clippy --locked -p rmcp
--lib --no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth`
(the translated feature configuration), with and without `macros`, on the patch-01..06 copy and
on the patch-01..07 copy (2026-11-27): the same set of warnings on both copies (same lint, file
and message), none of them in `mcp_headers.rs`. The totals depend on the toolchain, not on
`macros`: 10 with the repository toolchain 1.96 (clippy 0.1.96: nine dead-code warnings and the
patch-05 `redundant_closure`), 29 with the pinned `nightly-2026-09-17` (the same ten plus 18
`clippy::result_large_err` and the patch-06 `clippy::question_mark`), each on both copies, with
and without `macros` (as for patch 06).

**Linkage of the header-value targets** (plan Section 19). G01–G04 are `PATCH07_TARGETS`
(linkage `patch-07`, GD1). For the linkage run `scripts/check-original-linkage.sh` drops the four
patch-07 start points and the opaque entry `rmcp::transport::common::mcp_headers::prim` from the
copy's Charon settings. Runs (2026-11-27, Aeneas `nightly-2026.11.24-fb44cb4`, Charon `0.1.324`,
Rust `nightly-2026-09-17`), in a scratch clone of the repository at `42b7ab9` with this change, the
lead-owned Charon settings, script and pin changes and the root import committed on top
(scratch commit `851c38aea391a15f3332aebaf7ab121f31b9494e`, without this run record):
`scripts/apply-patches.sh` exit 0 (patches 01–07 apply with `-F 0`); `scripts/aeneas-translate.sh`
exit 0 (all 104 targets defined, no `sorry`, `Funs.lean` matches its new pin, re-translation
byte-identical to the committed output); `lake build --wfail Defs Proofs Specs Rmcp RmcpExternal`
exit 0; `scripts/lean-guard.sh` `sources`, `build-log` and `axioms` exit 0 (0 trusted axioms, 0
native-code axioms); `scripts/check-original-linkage.sh` exit 0 (65/42/37/10 blocks identical;
520 constants and 41 externals elaborated identically, as before patch 07).

## Elicitation schema externals (translation patch 08, targets X01–X75)

Translation patch 08 (`formal/trusted/patches/08-elicitation-schema.patch`; human decision XD1,
2026-11-28) lets the elicitation schema builders of `crates/rmcp/src/model/elicitation_schema.rs`
translate. 65 of the 75 targets translate from the unmodified source (linkage `ORIGINAL`,
certified by `scripts/check-original-linkage.sh` with the XD2 extension below); ten need the
patch (linkage `patch-08`): X29 `enum_titles`, X32/X35 `with_default`, X33/X38 `build`, X36
`min_items`, X37 `max_items`, X40 `ElicitationSchema::new`, X74 `ElicitationSchemaBuilder::build`
and X75 `build_unchecked` (in no hunk, but it calls X74). The patch adds the private module
`elicitation_schema::prim` (two functions, opaque in the translation, each the original
expression) and the private translated helper `const_titles`, and makes the remaining code call
only the standard-library functions below. Every model is a definition in
`formal/trusted/Rmcp/FunsExternal.lean` (section "Elicitation schema builders"), with its source
cited in its docstring; `TypesExternal.lean` adds the structure `BTreeMap` and the root types
`F64`, `F32` (human decision XD3, below). No new axiom; `axioms.lock` stays empty. New `opaque`
constants: `ExtModel.F64Carrier : NonemptyType` and `ExtModel.F32Carrier : NonemptyType` (XD3;
non-empty since review finding TR6, as `ExtModel.LookupCarrier`, with the instances
`instNonemptyF64` and `instNonemptyF32`), none for the functions.

Models, with their Rust source (`nightly-2026-09-17` `rust-src`; `Source:` lines of the `prim`
functions refer to the patch-01..08 copy):

| Model | Source |
|---|---|
| type `BTreeMap<K, V, A>`: the entries in iteration order, ascending by `K`'s `Ord`, keys pairwise distinct (as `serde_json::Map`); node structure and allocator not modelled | `alloc/src/collections/btree/map.rs` lines 189–203 |
| `BTreeMap::default`: no entries | `alloc/src/collections/btree/map.rs` lines 2606–2611 (`BTreeMap::new`) |
| `BTreeMap::insert`: `ExtModel.btreeInsert`, a walk over the sorted entries comparing `k.cmp(key)` (`Greater` go on, `Equal` replace the value and keep the stored key, return the old value, `Less` insert before, end: append); failures of `cmp` propagate | `alloc/src/collections/btree/map.rs` lines 1047–1058 (`entry`, `Occupied`/`Vacant`), `alloc/src/collections/btree/search.rs` lines 225–242 (`find_key_index`: `key.cmp(k)`) |
| `<String as Ord>::cmp`: `ExtModel.bytesCmp` of the UTF-8 bytes (built on the reviewed `ExtModel.bytesLt`) | `alloc/src/string.rs` line 350 (`#[derive(Ord)]` on `String { vec: Vec<u8> }`), `core/src/slice/cmp.rs` (`Ord for [u8]`) |
| `<String as PartialOrd>::partial_cmp`: `some` of the `Ord` result | `alloc/src/string.rs` line 350 (`#[derive(PartialOrd)]`); `PartialOrd for [u8]` is `Some(Ord::cmp)` |
| `Vec::default`: the empty vector | `alloc/src/vec/mod.rs` lines 4417–4419 |
| `<str as Debug>::fmt`: `Ok(())`, formatter unchanged (total, not exact; stated exception, as `<ParseIntError as Debug>::fmt`) | `core/src/fmt/mod.rs` lines 2916 ff.; `core::fmt::Formatter` is opaque in the Aeneas library |
| `<slice::Iter<'_, T> as Iterator>::all`: `ExtModel.sliceIterAll` (the reviewed model of `<Bytes as Iterator>::all`), on the remaining elements | `core/src/slice/iter/macros.rs` lines 304–313, instantiated by `iterator!` in `core/src/slice/iter.rs` lines 140–148 |
| `prim::titles_mismatch_message` (lines 1814–1819): the literal text with both counts in decimal (`toString` of the `Nat` values) | `format!`, `alloc/src/macros.rs` lines 113–119, `alloc/src/fmt.rs` lines 651–662; `Display for usize`, `core/src/fmt/num.rs` |
| `prim::sorted_keys` (lines 1821–1825): `ExtModel.collectVec 24` of the keys of the entries, in order | `BTreeMap::keys` and `Keys` (`alloc/src/collections/btree/map.rs` lines 2767–2769 and 2005–2050, `TrustedLen` at 2050), `Cloned` (`core/src/iter/adapters/cloned.rs` line 138), `Vec::from_iter` of a `TrustedLen` iterator (exact capacity; `24 * len > isize::MAX` is the capacity-overflow panic) |

Stated exceptions (listed in `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external
models"): `BTreeMap::insert` assumes the entries are sorted with distinct keys and that `Ord::cmp`
is a total, consistent, non-failing order (true of `Ord for String`, the only instance used;
`Proofs.External.ElicitationSchema` proves that every map built from `BTreeMap::default` by
`BTreeMap::insert` with it stays sorted); the B-tree compares `k` with fewer keys, which gives the
same result under these assumptions. `<str as Debug>::fmt` is total, not exact: its only caller is
the `expect` of X75, whose `Err` path is `fail panic` whatever the formatter holds, so the panic
message is not modelled. Allocation failure is not modelled (module convention). Two
consequences of patch 08 that the models make visible or hide (review findings TR2, TR3):
`prim::sorted_keys` runs before the validation of X74 (hunk E7), so the translated X74 returns its
validation `Err` only when `24 * properties.entries.length ≤ isize::MAX` (else the
`ExtModel.collectVec` capacity panic); a spec of that `Err` path states this premise (unreachable
for a map that exists). `const_titles` (hunk E8) builds the `one_of`/`any_of` vectors by `push`,
so their capacity differs from upstream's exact `TrustedLen` collect (for one titled value: 4
patched, 1 upstream); the elements and their order are the same, the capacity is visible only
through `Vec::capacity` and memory use, and is not modelled (a Lean `Vec` is its elements).

New trusted helpers (namespace `ExtModel`): `btreeInsert` and `bytesCmp`. Laws and specs, proved
in `formal/proofs/Proofs/External/ElicitationSchema.lean` (no `sorry`; the root
`formal/proofs/Proofs.lean` imports it): `bytesCmp_eq_lt_iff`, `bytesCmp_eq_eq_iff`,
`bytesCmp_eq_gt_iff`, `Ordering.swap_bytesCmp` (a total order agreeing with `bytesLt` and
equality), `bytesCmp_utf8_eq_eq_iff`; `btreeInsert_stringOrd_eq_ok`: with the generated `Ord`
instance of `String`, `btreeInsert` is the reviewed `serde_json::Map` insertion
`ExtModel.mapInsert`, so `sortedByKey_mapInsert` and `mapInsert_fst_of_sortedByKey`
(`Proofs.External.Skill`) give the sorted invariant and the returned old value; a `_spec`
theorem for each of the nine models (`BTreeMap.insert_string_spec` for `String` keys), and
`prim.sorted_keys_eq_fail`.

**`F64` and `F32` (human decision XD3).** The pinned Aeneas library defines no type for `f32` and
`f64`, but Aeneas prints them as `F32` and `F64`: the committed `Rmcp.Types` already had
`model.annotated.Annotations.priority : Option F32`, and patch 08's targets bring
`model.elicitation_schema.NumberSchema` with `minimum`, `maximum`, `default : Option F64`. With
Lean's default `autoImplicit`, an undefined `F32` in a structure field is bound as an implicit
argument of the field: the committed `Annotations.priority` elaborated to `{F32 : Type} → Option
F32` (only `none` inhabits it) and lifted `Annotations` to `Type 1` (measured on a minimal file with
the pinned Lean, 2026-11-28). XD3 declares the root types `F64 := ExtModel.F64Carrier.type` and `F32
:= ExtModel.F32Carrier.type` in `TypesExternal.lean` over two `opaque` carriers of type
`NonemptyType` (no axiom; with the instances `Nonempty F64` and `Nonempty F32` from the carriers'
property, as for `Lookup`; review finding TR6) and turns `autoImplicit` off for the library `Rmcp`
(`formal/lakefile.toml`; `scripts/lean_guard.py` allows exactly this extra option for `Rmcp` and,
since XD9, `RmcpExternal`), so any undefined name in the translation is now a build error. Decision
XD9 (2026-11-28) sets the same option for `RmcpExternal`, so an undefined name in a trusted model is
a build error too. So that this does not depend on Aeneas never emitting the option (review finding
TR7), `scripts/lean-guard.sh sources` also refuses the option names `autoImplicit` and
`relaxedAutoImplicit` anywhere in `formal/translation/` (any value, the `… in` form, `«…»` quoting,
templates included), `set_option` of either with a value other than `false` in the hand-written
files (five proof files set it to `false`; `Defs`, `Proofs` and `Specs` otherwise keep Lean's
default, so this rule only refuses writing `true` explicitly), and a comment between `set_option`
and its value in any file.

Guard rules for `set_option` (review findings TR11, TR12; `scripts/lean_guard.py`, `RULE_LINTER`,
`RULE_AUTOIMPLICIT_ON`, `RULE_SETOPT_COMMENT`). What Lean v4.36.0 (the pinned toolchain) accepts,
tried on scratch files with `lean` 2026-11-28: the option name may follow `set_option` without
whitespace when quoted (`set_option«autoImplicit» true in` takes effect) and the value may follow a
closing `»` directly (`set_option«autoImplicit»false`); each name component may be quoted
(`«linter».unusedVariables`, `linter.«unusedVariables»`, `«linter».«unusedVariables»` switch the
linter off; `«linter.unusedVariables»` is an unknown option); a comment may stand between the name
and the value (`set_option linter.unusedVariables /- c -/ false in` switches the linter off,
`set_option autoImplicit /- c -/ true in` switches it on); the value is the token `true` or `false`
(`«false»` and `true.x` are syntax errors, `"true"` and `0` type errors for a `Bool` option);
`«auto»Implicit` and `_root_.autoImplicit` are not the option. The rules: in hand-written files,
`set_option` with a name whose first component is `linter` or `«linter»` (later components plain or
quoted) and the value `false` is refused (the one `dupNamespace` line of `FunsExternal.lean`
excepted); `set_option autoImplicit`/`relaxedAutoImplicit` (plain or `«…»`-quoted, with or without
whitespace after `set_option`) is refused unless the next token after whitespace (line breaks
included) is `false`; in every file, a comment (`--`, `/-`) between `set_option` and its value,
before or after the option name, is refused. Before this round, `set_option«autoImplicit» true`,
`set_option «linter».unusedVariables false` and a comment between the name and the value passed, and
`set_option «relaxedAutoImplicit» false` was wrongly refused. The elicitation stage added 34
`lean_guard.py selftest` cases (13 before, 47 now; 5 of them for the generated-code rule) (47
sources cases and 12 leanOptions cases in all, all passing on 2026-11-28). Control: the same
selftest with the round-2 patterns of the three rules swapped back in fails exactly ten of the new
cases (the comment between name and value in a generated and in a hand-written file, the linter
options with a quoted first component or all components quoted, the two comment-before-`false`
linter cases, `set_option«autoImplicit» true`, `set_option«relaxedAutoImplicit» true in`, and the
two quoted-name-with-`false` cases refused).

Justification: no translated target
and no external model creates, reads or compares a float; the targets only move the `Option`
fields of `NumberSchema` and `Annotations` values they are given (the `f64` builders of
`NumberSchema` are not targets), so an abstract carrier is exact for them. No statement may
inspect a value of these types (none can: no operation on them is declared). Checked (scratch
`#check`, 2026-11-28): `model.annotated.Annotations.mk : Option (Vec model.Role) → Option F32 →
Option String → model.annotated.Annotations`, `NumberSchema.mk : … → Option F64 → Option F64 →
Option F64 → NumberSchema`, `Annotations`, `NumberSchema`, `PrimitiveSchemaDefinition` and
`ElicitationSchema` in `Type`, `F64`/`F32` the root definitions; `lake build --wfail Defs Proofs
Specs Rmcp RmcpExternal` passes with nothing else changed (no existing proof mentions
`Annotations`). The upstream defect is recorded in
`formal/trusted/issues/aeneas-elicitation-schema.md` (draft issue, not filed).

Blob ids of `crates/rmcp/src/model/elicitation_schema.rs` (`git hash-object`, abbreviated):
upstream `929b446`; after patches 01–07 `ca78a8d` (patch 02 appends the seven XD tests; no
other patch touches the file); after patches 01–08 `3c55487` (the `index` line of patch 08).

Tests. The upstream tests of `elicitation_schema.rs` (`mod tests`) and
`crates/rmcp/tests/test_elicitation.rs`, and seven XD tests `x08_*` that patch 02 appends at the
end of `mod tests` (human decision XD1; expected values computed from the upstream source, not
from the Lean model): `x08_enum_titles_count_mismatch_message`,
`x08_titled_options_pair_titles_with_values_in_order`, `x08_multi_select_default_membership`,
`x08_property_order_is_the_byte_order_of_the_names`,
`x08_build_required_names_must_be_property_names`, `x08_build_unchecked_panics_with_the_error`,
`x08_build_unchecked_returns_the_built_schema`. Recorded run (2026-11-28, repository toolchain
1.96, the workspace `Cargo.lock` copied into each copy): `cargo test --locked -p rmcp --lib
--no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros`:
872 passed, 0 failed with patches 01–07 and 872 passed, 0 failed with patches 01–08 (865 before
plus the seven XD tests); `cargo test --locked -p rmcp --test test_elicitation --features
elicitation,client,server`: 56 passed, 0 failed on both copies.

| Models (and target paths) | Exercised by |
|---|---|
| `BTreeMap::default`, `Vec::default` (the derived `Default` of `ElicitationSchemaBuilder`, X45/X46) | every builder test: `test_elicitation_schema_builder_simple`, `test_elicitation_schema_builder_complex`, `test_elicitation_schema_serialization`; `test_elicitation.rs` `test_build_validation_required_field_not_in_properties`, `test_build_validation_required_field_exists`; `x08_property_order_is_the_byte_order_of_the_names` (empty builder: no properties, `required` `None`) |
| `BTreeMap::insert`, `<String as Ord>::cmp` (X47–X70) | the builder tests above (two and four properties); `x08_property_order_is_the_byte_order_of_the_names` (seven names inserted out of order, among them `""`, `"B"`, `"a"`, `"aa"`, `"~"`, `"é"`: the map iterates them in byte order; inserting `"a"` again replaces its value and keeps one entry) |
| `<String as PartialOrd>::partial_cmp` | not called by a target: it is the `partialOrdInst` field of the generated `Ord for String` instance; consistent with `cmp` (derived) |
| `<slice::Iter as Iterator>::all` (X35 `with_default`, X74 `build`) | `test_enum_schema_invalid_multi_default`, `test_enum_schema_multi_select_with_default`, `test_enum_schema_multi_select_empty_default_means_no_default`; `test_elicitation.rs` `test_build_validation_required_field_not_in_properties`, `test_build_validation_required_field_exists`; `x08_multi_select_default_membership` (empty, reordered, repeated defaults accepted; a non-member first, last, differing in case or by a space rejected; membership checked before `max_items`); `x08_build_required_names_must_be_property_names` (no, reordered, repeated required names accepted; a missing name first or last, `"A"`, `""` rejected) |
| `<str as Debug>::fmt` (X75 through `Result::expect`) | `test_elicitation.rs` `test_build_unchecked_panics_on_invalid`; `x08_build_unchecked_panics_with_the_error` (the exact panic message, the error `Debug`-quoted: not modelled); `x08_build_unchecked_returns_the_built_schema` |
| `prim::titles_mismatch_message` (X29) | `x08_enum_titles_count_mismatch_message` (2 vs 1, 0 vs 3, multi-select 2 vs 0, 1000 vs 10; equal counts accepted); no upstream test |
| `prim::sorted_keys` (X40, X74) | `test_elicitation_schema_with_schema_setter_serializes_dialect` (`ElicitationSchema::new` of the empty map); `x08_property_order_is_the_byte_order_of_the_names` (`property_order` of `build` and of `ElicitationSchema::new` is the byte order of the names; empty map and empty builder give `Some([])`); no upstream test checks the `property_order` of `build` |
| `const_titles` (translated, X33/X38) | `test_enum_schema_titled_single_select_serialization`, `test_enum_schema_titled_multi_select_serialization`, `test_enum_schema_titled_with_default`; `x08_titled_options_pair_titles_with_values_in_order` (three, one and zero pairs, single and multi select) |

Mutation check (2026-11-28, scratch copy with patches 01–08, `cargo test` as above filtered to
`elicitation_schema`, 40 tests; each mutant alone; failing tests listed exactly): swapping the
two counts in `prim::titles_mismatch_message` fails `x08_enum_titles_count_mismatch_message`
alone; `any` for `all` in X35 fails `test_enum_schema_invalid_multi_default`,
`test_enum_schema_multi_select_empty_default_means_no_default` and
`x08_multi_select_default_membership`; `|_| true` for `names.contains` in X74 fails
`x08_build_required_names_must_be_property_names` and `x08_build_unchecked_panics_with_the_error`;
`any` for `all` in X74 fails `x08_build_required_names_must_be_property_names` alone; reversed
values in `const_titles` fails `test_enum_schema_titled_multi_select_serialization`,
`test_enum_schema_titled_single_select_serialization`, `test_enum_schema_titled_with_default` and
`x08_titled_options_pair_titles_with_values_in_order`; `prim::sorted_keys` reversed, and
`property_order` of X40 dropped for fewer than two keys, each fail
`x08_property_order_is_the_byte_order_of_the_names` alone (no upstream test). Equivalent, survive:
dropping `!self.required.is_empty() &&` in X74 (`all` of the empty list is true), and `None =>
continue` for `None => break` in `const_titles` (the values are exhausted; every later `next` is
`None`).

**Clippy.** `cargo clippy --locked -p rmcp --lib --no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth`,
with and without `macros`, on the patch-01..07 and patch-01..08 copies (2026-11-28, repository
toolchain 1.96): the same 10 warnings on all four runs (same lint, file and message), none in
`elicitation_schema.rs`; with `--tests` and `macros`, no warning in `elicitation_schema.rs` (the XD
tests included).

**Linkage of the elicitation targets** (plan Section 19; human decision XD2). The eight patch-08
start points (the `Type::method` patterns `EnumSchemaBuilder::{enum_titles, with_default, build,
min_items, max_items}`, `ElicitationSchema::new`, `ElicitationSchemaBuilder::{build,
build_unchecked}`) and the opaque entry `rmcp::model::elicitation_schema::prim` are dropped from
the copy's Charon settings; the other 65 targets stay start points and are translated from the
unmodified source. XD2 extends the check in two ways. (a) In the name-shadowing pre-check, a
one-segment identifier directly before a `:=` of a declaration's body is no lookup when it is a
binder or a field name: after `let`, `let mut`, `have` or `(`, or a structure-instance field
(innermost bracket `{`, no `:` before it in that brace, after `{`, `,`, `with` or first on its
line); without it the field `min_items := none` of X34 `single_select` read as the committed-only
X36 `min_items`. (b) A std trait-instance block (`@[reducible, rust_trait_impl …]`, `Source:
'/rustc/…'`) of the unmodified source may differ from the committed one by fields only the
committed block sets (Aeneas emits a field only for a method the translated code reaches; the
others are the Aeneas structure's defaults), `def` becoming `impl_def` only when such a field
refers to the instance itself; and a token `P.m` that could read as field access on a
committed-only std trait instance `P` whose field is `m := P.m` names the same function either
way. Step 5 then requires the elaborated values of those instances to be the same structure
constructor with the same binders, levels and parameters, differing exactly at those fields
(`scripts/linkage/Dump.lean` dumps the constructor arguments, `compare_env.py` compares them);
every other constant must still elaborate identically. Without (b), X47–X70 failed: patch 08's
code reaches `Eq::assert_fields_are_eq` and `Ord::min` of `String`, and the `Clone` instance of
`String`. Run (2026-11-28, scratch clone with this change and the lead-owned changes committed):
`scripts/check-original-linkage.sh` exit 0 (Funs.lean 140 blocks: 138 identical, 2 std trait
instances equal up to committed-only fields, `CoreCmpEq` (`assert_fields_are_eq`) and
`CoreCmpOrd` (`min`, `impl_def`); Types.lean 72, the templates 45 and 11, identical; 926
constants and 50 externals elaborated, 2 std trait instances equal up to committed-only fields).
Negative controls (2026-11-28): end to end, a scratch clone whose committed `CoreCmpOrd` has
`cmp := …CoreCmpPartialOrdString.partial_cmp` fails the check (exit 1, `DIFFERS in committed
Funs.lean: alloc.string.String.Insts.CoreCmpOrd`); on the extracted text step, each fails with the
expected message: a committed-only `…EnumSchemaBuilderMultiSelect.none` (a value position), a
changed field value of X34, `let y : min_items := 0` (a type before `:=`), a `:` inside the
brace, a changed shared field of `CoreCmpOrd`, a field only the unmodified `CoreCmpEq` sets,
`impl_def` without a self-referring field, a changed instance type, and a committed-only `Clone`
instance whose `clone` field names another function; the unedited translations pass. On the
step-5 dumps of the run, `compare_env.py` fails without the instance list, when the shared field
`cmp` of `CoreCmpOrd` differs, when the listed field is wrong (`max`) and when the list names no
constant, and passes when only the listed field differs.

Committed-only instance fields (review finding TR4, 2026-11-28). Rule (b) assumed that a field only
the committed block sets either equals what the unmodified side gets (the Aeneas structure's
default, which Lean fills in) or is read by nothing the unmodified side runs. Step 5 now checks it
(`scripts/linkage/Widen.lean`, decided in `compare_env.py`): for each listed field, either the
kernel finds the committed value definitionally equal to the env0 value (transported exactly as a
JSON expression tree, closed, all constants present, reaching no listed instance) in env2, the
committed translation built with the hand-written `formal/trusted/Rmcp/*External.lean` (as `lake
build Rmcp RmcpExternal` builds it; env1's templates leave `String.Insts.CoreCmpEq.assert_fields_are_eq`
an axiom), or no definition reachable from env0's four modules and none reachable from the
hand-written external models projects the field (projection function, `Expr.proj` at its index,
or an eliminator of the structure such as `casesOn`, `noConfusion` or a `match`; the structure's
own generated declarations are not counted; theorems are not followed); otherwise the check
fails. Run (scratch clone, 2026-11-28; historical: since patch 09, `CoreCmpOrd.min` is accepted
by the "projected by nothing" branch instead, see "`_meta` helper externals", decision YD5): both
fields are definitionally equal,
`CoreCmpEq.assert_fields_are_eq` (`Aeneas.Std.core.cmp.Eq`, index 1; committed: the external
`ok ()`, unmodified: the default `fun _ => ok ()`) and `CoreCmpOrd.min` (`core.cmp.Ord`, index 4;
committed `Ord.min.trait_default CoreCmpOrd`, unmodified `Ord.min_body (PartialOrd.lt
CoreCmpPartialOrdString)`), and neither is projected by any reachable definition of env0 or of
the external models. Stated limit (script header): code outside both environments (formal/specs,
formal/proofs, downstream users) is not inspected; it sees the committed values.

Executable controls (reviews TR4, TR10): `python3 -I scripts/linkage/controls.py <linkage-dir>
<controls-dir>` after a passing run, exit 0 iff every case has its expected outcome; 34 of 34 on
2026-11-28. Group A runs the text step (the step-4 Python extracted from the script) on edited
copies of both translations: the unedited translations, a value shadowed, a changed field value,
a `let` type, a brace with a colon, the instance cases above, and for the binder rule (TR10) a
`let mut` binder and a `have` binder (pass), a `have` type and a `have` value (fail), a named
argument `(min_items := none)` and one inside a structure-instance brace (pass), a named-argument
value `(x := min_items)`, an application `(f min_items := none)` and a dotted name in binder
position (fail). Group B runs `compare_env.py` on the run's dumps and `Widen.lean` results: the
cases above, and for TR4: results missing or incomplete, field index differing (fail), not
definitionally equal and projected by nothing (pass), not definitionally equal and projected in
env0 or only by an external model (fail), definitionally equal though projected (pass). Group C
builds a synthetic translation with `make_env.py` (env0, env1 with templates, env2 with a
hand-written model) and runs `Dump.lean`, `Widen.lean` and `compare_env.py` end to end: a field
`ok (x + 0)` against the default `ok x` (definitionally equal, accepted), `ok (x + 1)` projected by
nothing (accepted), projected by an env0 definition, by an env0 `match` (`uses5.match_1`) or only
by the hand-written model (each refused); with only the first two committed the check passes.

Translation runs (2026-11-28, Aeneas `nightly-2026.11.24-fb44cb4`, Charon `0.1.324`, Rust
`nightly-2026-09-17`, scratch clone of the repository at `1de63fd` with this change and the
lead-owned changes): `scripts/apply-patches.sh` exit 0 (patches 01–08 apply with `-F 0`);
`scripts/aeneas-translate.sh` exit 0 twice (all 179 targets defined, no `sorry`; the 73
`Type::method` start points each name exactly one local function, `EnumSchemaBuilder::with_default`
and `EnumSchemaBuilder::build` exactly their `SingleSelect` and `MultiSelect` methods, review
finding TR9; `Funs.lean` sha256
`eef79934a10cb94ba4c4d2ce2a5ca98ede7211b8da67a311c593d233137c3900` matching its new pin; the
second run byte-identical, the generated files unchanged by the XD tests of patch 02); every
target X01–X75 has a `def` with a body in `Funs.lean`. Controls of the `Type::method` count (TR9; the step-5b
Python of the script extracted and run on edited copies of the committed `translation.json`,
2026-11-28): unedited, pass; the `MultiSelect` `with_default` removed, a third instantiation
`EnumSchemaBuilder<Other>::build` added, a second `StringSchema<u8>::email` added, and
`StringSchema::email` made non-local, each fail with the pattern named; a closure below
`StringSchema::email` added, pass (a method's own items are not counted). Count of the `Type::method` patterns (review finding TR16): the step-5b check
now derives them from `start_from` itself (no `_` element; the element before the last starts with
an upper-case ASCII letter, a Rust type), requires that each reaches its methods only through the
type of an inherent impl (one that also matches an item by its own path is an error, no longer
skipped), that no other pattern does so, and that their number equals the derived one: 73 of 73 in
the full translation, 65 of 65 in the phase2 set of `scripts/check-original-linkage.sh` (logged by
both runs). Controls (the step-5b Python extracted and run on edited copies of the committed
`translation.json`, beside the round-2 version, 2026-11-28): unedited, and with the eight patch-08
patterns removed from `start_from` (65 of 65), pass; a function named exactly
`…::StringSchema::email`, one below that path, and a non-local item of that name each fail with
"also matches a translated item by its own path" and "72 … expected 73" (the round-2 check passed
all three, counting 72); a pattern `rmcp::model::lowmod::lowty::f` reaching a method through a
lower-case type fails (round 2: pass); a `Type::method` pattern matching nothing fails (as before).

## `_meta` helper externals (translation patch 09, targets Y01–Y27)

Translation patch 09 (`formal/trusted/patches/09-meta.patch`; human decisions YD1 and YD2,
2026-11-29) lets the `_meta` helpers of `crates/rmcp/src/model/meta.rs` translate. Three of the 27
targets translate from the unmodified source (linkage `ORIGINAL`, certified by
`scripts/check-original-linkage.sh` with the YD2 extension below): Y01 `MetaObject::new`, Y09
`RequestMetaObject::new`, Y24 `NotificationMetaObject::new`. The other 24 need the patch (linkage
`patch-09`): the getters and setters of the three types, their `extend`, `with_progress_token`,
`with_client_context` and `missing_required_keys` (Y10, Y11, Y22, Y23 and Y27 are in no hunk but
call rewritten helpers). The patch adds the private module `meta::prim` (13 one-line wrappers,
opaque in the translation, each the original expression) and makes the remaining code call only
the external functions below. Not targets (decision YD3): `JsonRpcMessage::insert_extension` and
the `pub(crate)` `static_empty` functions.

Every model is a definition in `formal/trusted/Rmcp/FunsExternal.lean` (section "`_meta`
helpers"), with its source cited in its docstring. `TypesExternal.lean` replaces the abstract
`serde_json::Value` (over the opaque carrier `ExtModel.SerdeJsonValue`, removed) by the inductive
mirror of the Rust enum (`Null`, `Bool`, `Number`, `String`, `Array`, `Object`; nested through
`alloc.vec.Vec` and the sorted-entries `serde_json.map.Map`) and adds the inductive
`serde_json::Number` (`posInt : U64`, `negInt : I64`, `float : F64`, the private enum `N` of
`number.rs` lines 26–34 without `arbitrary_precision`). No new axiom; `axioms.lock` stays empty.
New `opaque` constants (5; one removed, so 30 in all): `ExtModel.f64IntegralToI64 : F64 → Option
I64` (float rule XD3), `ExtModel.decodeImplementation`, `ExtModel.decodeClientCapabilities` (`Value
→ Option T`), `ExtModel.encodeImplementation`, `ExtModel.encodeClientCapabilities` (`T → Value`;
their `:= fun _ => Value.Null` only shows the type inhabited: compiled evaluation returns `Null`, so
evaluating anything that reaches them is meaningless, as for `sha256`). No existing proof or
statement inspects a `Value`; changing its definition required no change to any proof file (`lake
build --wfail Defs Proofs Specs Rmcp RmcpExternal` passes with only `Proofs.External.Meta` added).

Models, with their Rust source (`serde_json 1.0.158`, `serde_core 1.0.230`, `rust-src` of
`nightly-2026-09-17`; `rmcp` lines refer to `7caec76`, where `model.rs` and `meta.rs` before
`mod tests` are upstream):

| Model | Source |
|---|---|
| type `serde_json::Value`: the six constructors | `value/mod.rs` lines 116–176 |
| type `serde_json::Number`: `N::PosInt(u64)`, `N::NegInt(i64)` ("always less than zero"), `N::Float(f64)` ("always finite"); invariants not in the type | `number.rs` lines 22–24 (`struct Number`), 26–34 (`enum N`, `not(feature = "arbitrary_precision")`) |
| `<str as Ord>::cmp`: `ExtModel.bytesCmp` of the bytes | `core/src/str/traits.rs` lines 18–23 |
| `<str as PartialOrd>::partial_cmp`: `some` of `cmp` | `core/src/str/traits.rs` lines 46–51 |
| `Option::and_then`: the body | `core/src/option.rs` lines 1539–1547 |
| `Map<String, Value>::get` (`Q = str`): `ExtModel.HashMap.find` (first entry with an equal key), equal to the `BTreeMap` search for sorted distinct keys and `Ord` agreeing with `Eq` | `map.rs` lines 83–89 |
| `Map<String, Value>::default`: no entries | `map.rs` lines 396–401, 51–55 |
| `Value::as_str`: the string of `Value::String`, else `None` | `value/mod.rs` lines 519–524 |
| `prim::string_value`: `Value::String(value)` | patch 09 |
| `prim::extend_map`: each entry of `other`, ascending, inserted with the reviewed `ExtModel.mapInsert` (a key of `other` replaces the value) | `map.rs` lines 568–575; `alloc/src/collections/btree/map.rs` lines 2568–2574 (`BTreeMap::extend` = `insert` per pair) |
| `prim::decode_progress_token`, `prim::decode_request_id`: `ExtModel.decodeNumberOrString` (`PosInt(u)`: `Number(u)` if `u ≤ i64::MAX`, else error; `NegInt(i)`: `Number(i)`; `Float(f)`: `f64IntegralToI64 f`; `String(s)`: `String(s.into())`; other: error, i.e. `None`) | `rmcp` `model.rs` lines 361–397 (`NumberOrString::deserialize`, `integral_f64_to_i64`), 428–432 (`ProgressToken`, transparent); `value/de.rs` lines 36–90 (the copy of the `&Value`), 820–832; `number.rs` lines 132–171 (`as_i64`, `as_u64`, `as_f64`) |
| `prim::decode_protocol_version`: `Value::String(s)` only; a known version gives its `Cow::Borrowed` constant, any other string `Cow::Owned(s)` | `rmcp` `model.rs` lines 281–298; `value/de.rs` lines 918–933 |
| `prim::decode_logging_level`: a variant name, as `Value::String(name)` or as the only entry `(name, null)` of an object; anything else `None` | `rmcp` `model.rs` lines 2730–2748 (derived, `rename_all = "lowercase"`); `value/de.rs` lines 857–877, 770–800 (`&Map` `deserialize_enum`), 1066–1071 (`unit_variant`), 953–960 (`deserialize_unit`) |
| `prim::decode_implementation`, `prim::decode_client_capabilities`: `ok` of the opaque outcome | the derived `Deserialize` impls (not modelled) |
| `prim::encode_progress_token`, `prim::encode_request_id`: `ExtModel.encodeNumberOrString` (`Number(i)`: `Value::Number(numberOfI64 i)`, `numberOfI64` = `NegInt` for `i < 0`, else `PosInt(i as u64)`; `String(s)`: `Value::String(s.to_owned())`) | `rmcp` `model.rs` lines 349–359; `value/ser.rs` lines 92–94, 168–170; `number.rs` lines 768–797; `value/mod.rs` lines 1022–1027 (`to_value`) |
| `prim::encode_logging_level`: `Value::String` of the variant name | derived `Serialize`; `value/ser.rs` lines 188–195 (`serialize_unit_variant` = `serialize_str`) |
| `prim::encode_implementation`, `prim::encode_client_capabilities`: `ok` of the opaque outcome (never `Err`, so the `expect` never panics: all map keys are `String`s) | the derived `Serialize` impls; `value/ser.rs` (only non-string map keys make it fail) |

Stated exceptions (listed in `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external
models", entry **serde_json**): (1) a stack overflow of a recursive traversal of a deeply nested
array or object is not modelled (it aborts the process): in the `Value` deserialization that
`NumberOrString::deserialize` performs first (the exact models of
`prim::decode_progress_token`/`decode_request_id`), and in the derived (de)serializers of
`ClientCapabilities`, which recurse through the arbitrary `JsonObject`s of `experimental`,
`extensions` and sampling `tools`/`context` (`model/capabilities.rs` at `7caec76`; the opaque
outcomes `decodeClientCapabilities`, `encodeClientCapabilities`; review finding MR2);
`Implementation` holds strings and icons only and needs no such exception; nor is a stack
overflow modelled when a deeply nested `Value` is dropped (`serde_json` 1.0.158 has no iterative
`Drop` for `Value`): a value replaced by `Map::insert` or `prim::extend_map` in the setters and
the `extend` targets, or the copy that `NumberOrString::deserialize` consumes; likewise dropping
any value one of the listed traversals has just visited, e.g. the decoded `ClientCapabilities` in
`missing_required_keys` or the argument consumed by its encoder; (2)
`serde_json::to_value` of `Implementation` and `ClientCapabilities` is assumed to return `Ok`
(the four opaque outcomes say nothing else); (3) `Map::get` assumes sorted entries with
distinct keys (the `serde_json::Map` model's invariant;
`Proofs.External.Meta.sortedByKey_extend_map` and
`Proofs.External.Skill.sortedByKey_mapInsert` show that `insert` and `extend` keep it);
(4) the float rule covers `Number.float` and `f64IntegralToI64` (no statement inspects a float);
(5) `arbitrary_precision`: the models describe `serde_json` without that feature, as the translated
configuration builds it (`cargo tree -e normal,features -i serde_json` on the translated features:
`default`, `std`, `alloc`); the crate's dev-dependencies enable it, so `cargo test` of `rmcp`
links a `Number` that stores the decimal text (see "Tests").

What a statement may say about the five opaque constants is bounded by the review rule "serde
outcomes" of `formal/docs/TRUSTED_BASE.md` ("Review rules"; human decision YD1): their facts, such
as the round trips the YD tests back, enter a statement only as explicit premises (laws or domain
facts).

New trusted helpers (namespace `ExtModel`): `numberOfI64`, `decodeNumberOrString`,
`encodeNumberOrString`, `loggingLevelOfName`, `loggingLevelName`. Laws and specs, proved in
`formal/proofs/Proofs/External/Meta.lean` (no `sorry`; imported by `formal/proofs/Proofs.lean`):
most externals have a theorem named after them with `_spec` (or `_eq` for an equation that holds
for every input); the others have equations for the cases the targets need: `Option::and_then`
(`and_then_none`, `and_then_some`), `Value::as_str` (`as_str_string_spec`, `as_str_eq_none`),
`Map::get` at the translation's instances (`get_str_spec`), `prim::decode_logging_level` (the
string form only, `decode_logging_level_string_eq`) and `prim::decode_protocol_version`
(non-strings and unknown version strings, `decode_protocol_version_eq_none`,
`decode_protocol_version_string_eq`: an unknown version string decodes to `Owned` of it; no lemma
for the five known versions). Further: `lt_str_eq` (`a < b` on `&str` at the generated instance
is `bytesLt`); `find_str` and `MapStringValue.get_str_spec` (the lookup at the translation's
instances is `List.find?` on the UTF-8 bytes of the keys); `loggingLevelOfName_loggingLevelName`,
`decode_logging_level_encode_logging_level` (a log level round-trips);
`numberOfI64_eq_negInt_iff` (the `NegInt` invariant);
`decodeNumberOrString_encodeNumberOrString_number` and `…_string` (a `NumberOrString`
round-trips; for a string, its bytes are those of a `String`, as
for every Rust `Arc<str>`); `sortedByKey_extend_map`. None is about an opaque constant.

Blob ids of `crates/rmcp/src/model/meta.rs` (`git hash-object`, abbreviated): upstream `6a63784`;
after patches 01–08 `99a1733` (patch 02 appends the ten YD tests; no other patch touches the
file); after patches 01–09 `0dad0be` (the `index` line of patch 09).

Tests. The twelve upstream tests of `meta.rs` (`mod tests`: `trace_context_round_trip`,
`absent_field_is_none`, `non_string_value_is_none`, `trait_setter_inserts_meta_when_absent`,
`request_meta_derefs_to_general_helpers`, `subscription_id::{returns_none_when_absent,
round_trips_number_id, round_trips_string_id}`, `missing_required_keys::{is_empty_for_pre_draft_protocols,
lists_all_draft_keys_for_empty_meta, treats_malformed_values_as_missing,
is_empty_when_draft_keys_are_present}`) and ten YD tests `y09_*` that patch 02 appends at the end of
`mod tests` (decision YD2; expected values computed from the upstream source, not from the Lean
models; each holds with and without `arbitrary_precision`). Recorded run (2026-11-29, toolchain
`nightly-2026-09-17` as in `patched-tests.yml`, the workspace `Cargo.lock` in each copy, overflow
checks and debug assertions on): `cargo test --locked --no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros --lib`:
882 passed, 0 failed with patches 01–08 and 882 passed, 0 failed with patches 01–09 (872 before plus
the ten YD tests).

| Models (and target paths) | Exercised by |
|---|---|
| `Map::get`, `Option::and_then`/`match`, `Value::as_str` (Y02, Y04, Y06) | `trace_context_round_trip`, `absent_field_is_none`, `non_string_value_is_none`; `y09_get_str_reads_only_string_values` (each of the three keys; empty and non-ASCII strings read back; null, bool, integer, float, array, object give `None`; only the own key; keys case-sensitive) |
| `prim::string_value`, `Map::insert` (Y03, Y05, Y07, Y15) | `trace_context_round_trip`, `trait_setter_inserts_meta_when_absent`; `y09_set_str_writes_a_string_value` (overwrite of a number, other entries kept, white space kept); `y09_set_protocol_version_writes_its_string` |
| `prim::extend_map` (Y08, Y23, Y27) | `y09_extend_inserts_every_entry_and_overwrites` (overwrite also by `null` and by a number under `traceparent`; empty argument or receiver; the three types); no upstream test |
| `prim::decode_progress_token`, `prim::decode_request_id` (Y12, Y25) | `request_meta_derefs_to_general_helpers`, `subscription_id::*`; `y09_number_or_string_decoding` (0, `i64::MAX`, `i64::MAX + 1`, `u64::MAX`, −1, `i64::MIN`; 7.0, 1e2, −0.0, −3.0, ±(2^53 − 1) accepted; ±2^53, 1.5, −0.5, 1e300, `f64::MIN_POSITIVE` rejected; `""`, `"7"`; null, bool, array, object) |
| `prim::encode_progress_token`, `prim::encode_request_id` (Y10, Y13, Y26) | `subscription_id::round_trips_*`; `y09_number_or_string_encoding` (`i64::MIN`, −1, 0, 1, `i64::MAX` stored as `Value::from(n)`, `is_u64` exactly for `n ≥ 0`, never `is_f64`; strings stored as `Value::String`) |
| `prim::decode_protocol_version`, `<str as PartialOrd>`, `<str as Ord>` (Y14, Y22) | `missing_required_keys::*`; `y09_protocol_version_decoding` (the five constants, borrowed; other strings owned; non-strings `None`); `y09_missing_required_keys_cases` (seven key combinations; versions at or after `2026-07-28` in byte order, among them `"2026-07-28-rc"`, `"2026-7-28"`, `"draft"`, and before it, among them `""`, `"2026-07-2"`) |
| `prim::decode_logging_level`, `prim::encode_logging_level` (Y20, Y21) | `y09_logging_level_decoding_and_encoding` (eight names, string and `{name: null}` forms; other case, white space, unknown, non-null payload, two entries, `{}`, number, null, array give `None`; each level stored as its name); no upstream test |
| opaque outcomes of `Implementation`/`ClientCapabilities` (Y11, Y16–Y19): backing the intended laws `decode (encode x) = some x` and "`encode x` is an object" | `missing_required_keys::is_empty_when_draft_keys_are_present`; `y09_client_info_and_capabilities_round_trip` (three `Implementation`s, every optional field and icon field set, empty strings and icons; two `ClientCapabilities`, every field set, with a float, a negative integer and `u64::MAX` in an experimental object: stored value = `to_value`, an object, decoded back to the argument; null, number, string and an `Implementation` without `version` decode to `None`; `with_client_context` stores exactly three entries) |

Translated configuration (no `arbitrary_precision`; human decision YD6). The crate
`formal/trusted/evidence/meta-probe/` (not in the rmcp workspace, not translated; `README.md` there)
runs the same vectors, and the representation facts the models rely on (`Value::from(i64)` is
`NegInt` exactly for negative values, `from_f64` gives a float, `set_progress_token` stores
`Number::from(i64)`, the opaque round trips), against the patched copy `.llbc/work/crates/rmcp` with
exactly the translated features (passed as `rmcp/<feature>`) and `serde_json = "=1.0.158"` without
`arbitrary_precision` (no rmcp dev-dependency is involved; the test `no_arbitrary_precision` checks
it: `"1.50"` parses to a `Number` that prints `1.5`). CI: `patched-tests.yml`, step "Run the meta
probe", after the library tests (review finding MR3): it refuses a `.cargo/config(.toml)` in the
probe directory and in every ancestor up to `/` (as `scripts/aeneas-translate.sh`), so one above the
workspace root is refused too; seeds the probe's `Cargo.lock` from the checked
`.llbc/work/Cargo.lock` and requires every entry of the probe's lock (except the probe's own entry,
`meta-probe` 0.0.0 without a source) to be in the seed with the same version and source; runs `cargo
tree` with `--frozen` (`--locked` and `--offline`, after `cargo metadata` fetched the index and the
crates); requires every crates.io package of that dependency graph (normal, build and dev edges; any
line of another form fails) to be in the seed with the same version, since a dependency that only an
rmcp feature enables (`uuid`, `hmac`, `base64`, `url`, `tower-http`, …) is not in the probe's lock
and so escapes the lock check and `--locked` (decision MP1); checks that the probe's dependencies
come from crates.io except the path crate rmcp (and the probe itself, by name and path) and that
each `PINNED_DEPS` crate in the graph is present at its pinned version (`serde_json` 1.0.158 and
`serde_core` 1.0.230 required); and only then runs `cargo test` with `--frozen`, which fetches
nothing and resolves the feature-only crates offline from the same shared registry cache, which
`cargo metadata` completed, as the checked `cargo tree` (in the recorded run of the MP1 checks
below, the 143 packages compiled are exactly those of the checked graph: the 141 crates.io packages,
rmcp and the probe). Before seeding it requires the probe's `rust-version` and resolver to equal the
workspace's `[workspace.package]` `rust-version` and `[workspace]` `resolver` (MP1); in the pinned
tree every member that declares a `rust-version` inherits that one, which the step does not check; a
member with a lower one can change the seed: a pinned crate on rmcp's edges then fails the pin check
of `--check-deps`, a feature-only crate the graph check. A crates.io release of a feature-only crate
(or a yank of the seed's version) between the `--check-deps` step and this step makes the graph
check fail with no fault in the change under test (`cargo metadata` fails instead when the yanked
version is the only one the requirement admits, as for `hmac` 0.13.0); a re-run resolves afresh, and
for a `PINNED_DEPS` crate then fails `--check-deps` (its pin check, or its resolution after such a
yank) until the pin is updated. Recorded run (2026-11-29, the CI step's script run locally on the
patch-01..09 copy after `scripts/aeneas-translate.sh --check-deps`, `nightly-2026-09-17`): exit 0, 6
passed; controls: a `.cargo/config.toml` in `formal/trusted/evidence/` and a lock entry changed
after seeding (itoa 9.9.9) each make the step fail. Control: with `serde_json/arbitrary_precision`
added, `no_arbitrary_precision` fails (5 passed, 1 failed); the other five vectors hold in both
representations. Recorded run of the MP1 checks (2026-12-11, the CI step's script run locally on
aarch64-apple-darwin on the patch-01..23 copy after `scripts/aeneas-translate.sh --check-deps`,
`nightly-2026-11-25`, empty `CARGO_HOME` and target directory): exit 0, 141 crates.io packages
checked, 143 packages compiled, 7 passed; only `cargo metadata` updates the index. Controls, each
exit 1: the probe manifest without `rust-version` and resolver (as at the first CI run of the
transport area) fails the equality check, and the workspace manifest without its resolver fails the
same Python check (missing key); the seed's `uuid` changed to 1.26.0 fails the graph check (`uuid
v1.26.1`), which the step before MP1 passed; a path dev-dependency named `rmcp-macros` 3.10.0 fails
the source check, and one named `meta-probe` 9.9.9 the lock check; and the graph check alone rejects
a line with an extra token, a trailing space, the `name@version` form and an output without a
crates.io package.

Mutation check (2026-11-29, scratch copy with patches 01–09, the same `cargo test` filtered to
`model::meta::`, 22 tests; each mutant alone): all 14 mutants killed (list in the header of
`02-phase2-tests.patch`): M1 `Some(_) => None`; `set_str`'s key uppercased; `prim::extend_map`
keeping existing entries (killed only by `y09_extend_inserts_every_entry_and_overwrites`);
`decode_value` returning `None`; `insert_serialized`'s key lowercased; `set_protocol_version`
uppercasing (only `y09_set_protocol_version_writes_its_string`); M6 pushing the same key twice;
`prim::decode_protocol_version` always `Owned`, `prim::decode_logging_level` strings only,
`prim::decode_progress_token` `as_i64` only, `prim::decode_request_id` rejecting floats,
`prim::encode_logging_level` writing the `Debug` name (each killed by one YD test alone);
`prim::string_value` trimming; `prim::encode_request_id` writing the `Display` string.

**Clippy.** `cargo clippy --locked --no-default-features --features <translated>,macros --lib`,
with the `dev` and the `test` profile, on the patch-01..08 and patch-01..09 copies (2026-11-29,
`nightly-2026-09-17`): exit 0, the same warning locations on both copies (30 lines starting with
`warning` with `dev`, 22 with `test`), none in `meta.rs`. With `-W clippy::redundant_closure -W
clippy::redundant_closure_for_method_calls` the only `meta.rs` warning is the upstream line 54
(`|m| m.get_progress_token()`); the decoder closures `|value| prim::decode_X(value)` of hunk M4 do
not trigger `redundant_closure`, so the patch needs no `#[allow]`.

**Linkage of the meta targets** (plan Section 19; human decision YD2). The 24 patch-09 start
points and the opaque entry `rmcp::model::meta::prim` are dropped from the copy's Charon settings;
Y01, Y09 and Y24 stay start points and are translated from the unmodified source. YD2 extends rule
XD2(b): when a std trait-instance block becomes `impl_def` (a committed-only field names the
instance itself), its head (docstring, attribute and declaration lines up to `:= {`) is compared
token by token. Without it, the committed `alloc.string.String.Insts.CoreCmpPartialOrdString`
(patch 09's code reaches `PartialOrd::lt` of `String`, so the committed block sets `lt` and becomes
`impl_def`, and Aeneas breaks the head line before the type instead of after
`core.cmp.PartialOrd`) failed as `DIFFERS`. The head is compared as the `lex` token streams of
`scripts/check-original-linkage.sh`, with comments (the docstring included) dropped and string
literals compared exactly (since review finding MR1; before, tokens split at white space), so a
changed, split or joined token still differs, and the rule applies only to the `def` to
`impl_def` case. Run (2026-11-29, scratch clone with this change and
the lead-owned changes committed): `scripts/check-original-linkage.sh` exit 0 (Funs.lean 146
blocks: 143 identical, 3 std trait instances equal up to committed-only fields, `CoreCmpEq`
(`assert_fields_are_eq`), `CoreCmpOrd` (`min`, `impl_def`), `CoreCmpPartialOrdString` (`lt`,
`impl_def`); Types.lean 74, the templates 46 and 11, identical; 934 constants and 51 externals
elaborated). Step 5 (review finding TR4): `CoreCmpEq.assert_fields_are_eq` and
`CoreCmpPartialOrdString.lt` are definitionally equal to the unmodified side's default;
`CoreCmpOrd.min` is now accepted because no definition of env0 or of the external models projects
`Ord.min` (its env0 value reaches the listed instance `CoreCmpPartialOrdString`, so Widen.lean no
longer decides it definitionally equal, as it did at patch 08; human decision YD5 accepts this, and
the patch-08 run above that found both fields definitionally equal is historical). Controls (`python3 -I
scripts/linkage/controls.py <run> <controls-dir>`, 2026-11-29): 40 of 40 cases have their expected
outcome, among them six new YD2 cases (a rewrapped `impl_def` head of `CoreCmpOrd` passes; a
rewrapped head with a changed token, a split token or joined tokens, a rewrapped `impl_def` head
without a self-reference, and a rewrapped head that stays `def` each fail with `DIFFERS`). Review
finding MR1 replaced the comparison "up to white space" by a comparison of the `lex` token streams
with comments (the docstring included) dropped and string literals exact; three more cases (43
in all, all passing on 2026-11-29): a `--` comment boundary moved so that a type argument falls
into the comment fails, the same comment kept at its token boundary passes, white space changed
inside the `rust_trait_impl` string fails; with the earlier rule the two failing cases passed
(41 of 43); the
case "TR4 defeq, projected (accepted)" now sets its `defeq` verdict explicitly instead of taking
the run's.

## Tasks API externals (translation patch 10, targets Q01–Q16)

Translation patch 10 (`formal/trusted/patches/10-task.patch`; human decisions QD1–QD3,
2026-11-29) lets the Tasks API of `crates/rmcp/src/model/task.rs` translate. Fifteen of the 16
targets translate from the unmodified source (linkage `ORIGINAL`, certified by
`scripts/check-original-linkage.sh` with the QD1 extension below): Q01–Q04 `Task::{new,
with_status_message, with_ttl_ms, with_poll_interval_ms}`, Q05 `TaskPayload::status`, Q06/Q07
`DetailedTask::{new, status}`, Q08 `From<DetailedTask> for DetailedTaskWire`, Q10/Q11
`CreateTaskResult::{new, with_meta}`, Q12 `GetTaskResult::new`, Q13 `Default for
TaskAckResult`, Q14 `TaskAckResult::new`, and Q15/Q16 `ResultType::{is_complete, is_task}` of
`model.rs` (with the constants `ResultType::{COMPLETE, TASK}`, translated as globals). Q09
`TryFrom<DetailedTaskWire> for DetailedTask` needs the patch (linkage `patch-10`, hunk T1): its
three error literals contain `"`, which Aeneas prints unescaped into Lean
(`formal/trusted/issues/aeneas-task.md`); the patch moves each literal into a function of the
private module `task::prim` (opaque in the translation, each the original closure body). Not
covered (decision QD3): the `resultType` checks inside the custom `Deserialize` impls of
`CreateTaskResult` and `TaskAckResult` (generic serde code; their logic is Q16 and Q15),
`Default for ResultType`, `ResultType::{as_str, is_input_required}`, and the hand-written
`Serialize`, `Deserialize` and `JsonSchema` impls of `DetailedTask` (`task.rs` lines 247–270,
generic serde and schemars code; the conversions they call are Q08 and Q09).

The enum `InputRequest` of `model/mrtr.rs` (the values of `TaskPayload::InputRequired` and of
`DetailedTaskWire::input_requests`) is opaque in the Charon settings, the type only (decision QD1):
its request envelopes carry `Extensions`, a map of `Box<dyn ..>` trait objects (`model/extension.rs`
lines 14 and 43–47; Aeneas "Dynamic trait types are not supported yet"). Its model in
`formal/trusted/Rmcp/TypesExternal.lean` is an abstract type over the new `opaque` carrier
`ExtModel.InputRequestCarrier : NonemptyType` (31 `opaque` constants in all), as `Lookup` (patch
05). Q06, Q08, Q09 and Q12 move `InputRequests` maps; Q05 and Q07 only read the variant or the
status; none inspects, compares or clones an `InputRequest`. Q09 takes the wire by value and drops
the maps and objects that do not match the status (the `InputRequests` map unless the status is
`input_required`, the `result`/`error` objects, and the whole wire on the `Err` path), Q11 the
previous `_meta`. Every function model is a definition in `formal/trusted/Rmcp/FunsExternal.lean`
(section "`task.rs` Tasks API"), with its source cited in its docstring; all are exact. No new
axiom; `axioms.lock` stays empty.

Models, with their Rust source (`rust-src` of `nightly-2026-09-17`; `rmcp` lines refer to
`7caec76`):

| Model | Source |
|---|---|
| type `InputRequest`: abstract (`NonemptyType` carrier) | `rmcp` `model/mrtr.rs` lines 66–73, 91 (`InputRequests`); `model/extension.rs` lines 14 and 43–47 |
| `Option::ok_or_else`: `Some v ↦ Ok v`; `None ↦ Err` of the closure's `call_once` (its failure propagates) | `core/src/option.rs` lines 1361–1369 |
| `<Cow<str> as PartialEq<&str>>::eq`: byte equality of the dereferenced `str` (borrowed bytes, or the UTF-8 bytes of the owned `String`) and `other` | `alloc/src/string.rs` lines 2735–2742 (`impl_eq!`), 2768 (`Cow<'_, str>, &'_ str`); `alloc/src/borrow.rs` lines 343–355 (`Deref for Cow`); `string.rs` lines 1073–1077 (`as_str`); `core/src/str/traits.rs` lines 27–32 (`str` equality) |
| `prim::missing_input_requests`, `prim::missing_result`, `prim::missing_error`: `ok` of the literal (60, 48, 44 bytes) | patch 10 (the closure bodies of `task.rs` lines 225–237 upstream) |

The `?` of Q09 translates to `Try::branch` and `FromResidual::from_residual` of `Result` with
`From<String> for String` (`core.convert.FromSame`), all in the Aeneas library; the closures to
`FnOnce` instances in `Rmcp.Funs`. `str::to_owned` of a literal never hits the capacity panic.

Stated exceptions (to be listed in `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external
models"): Rust drop glue is not modelled. (1) Dropping a deeply nested `serde_json::Value` recurses
(`serde_json` 1.0.158 has no iterative `Drop`), so a stack overflow is possible: in Q09 when the
`InputRequests` map, `result` or `error` object that does not match the status, or the whole wire on
the `Err` path, is dropped, and in Q11 when the previous `_meta` (a `MetaObject` map) is replaced.
(2) Dropping an `InputRequest` runs the destructors of its `Extensions` values (`Box<dyn ..>` trait
objects, `model/extension.rs` lines 14 and 43–47), which the abstract type does not model: in Q09
when the `InputRequests` map is dropped because the status is not `input_required`, or with the wire
on the `Err` path.

Laws and specs, proved in `formal/proofs/Proofs/External/Task.lean` (no `sorry`; imported by
`formal/proofs/Proofs.lean`): `ok_or_else_some`, `ok_or_else_none`, `ok_or_else_spec`;
`eq_borrowed`, `eq_owned`, `eq_spec` of the `Cow` equality; `missing_*_eq` and `missing_*_spec`
(the exact messages) and `length_utf8_missing_*` (their byte lengths). None is about an opaque
constant; the abstract type `InputRequest` has no operation and no law.

Translation runs (2026-11-29, Aeneas `nightly-2026.11.24-fb44cb4`, Charon `0.1.324`, Rust
`nightly-2026-09-17`, scratch clone of the repository with this change and the lead-owned changes
committed, after the clippy allow of hunk T1 and fix round 1): `scripts/aeneas-translate.sh` exit
0 twice (Charon settings applied: 812 translated items, none excluded, opaque items bodiless, 180
`start_from` patterns matched, 113 of 113 `Type::method` patterns naming their expected methods,
47 `_` globs matching their expected items; "all 222 targets defined in Funs.lean; no sorry";
`Funs.lean` sha256 `e81011cf7ef29dd84fa32fec3bafcadea5df4093bf8c36e09d0c1c6f13f5fbfd` matching
its new pin; the second run, and the run after fix round 1, byte-identical (`Funs.lean`,
`Types.lean`, the two `External` templates, `translation.json`), the generated files unchanged by
the QD tests of patch 02); every target Q01–Q16 has a `def` with a body in `Funs.lean`.

Blob ids of `crates/rmcp/src/model/task.rs` (`git hash-object`, abbreviated): upstream `bbdd1c9`;
after patches 01–09 `f62d169` (patch 02 appends the M08 test and the seven QD tests; no other
patch touches the file); after patches 01–10 `e9b2d8a` (the `index` line of patch 10 records these
two).

Tests. The six upstream tests of `task.rs` (`create_task_result_wire_shape`,
`ttl_ms_null_means_unlimited`, `detailed_task_completed_roundtrip`,
`detailed_task_input_required_requires_input_requests`, `detailed_task_failed_roundtrip`,
`get_task_result_flattens_detailed_task`), the S34 test `s34_m08_is_terminal_each_status`, and
seven QD tests `q10_*` that patch 02 appends at the end of `mod tests` (decision QD2; expected
values computed from the upstream source, not from the Lean models). Recorded run (2026-11-29,
toolchain `nightly-2026-09-17` as in `patched-tests.yml`, overflow checks and debug assertions
on, the resolution checked by `scripts/aeneas-translate.sh --check-deps`): `cargo test --locked
--no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros --lib`:
889 passed, 0 failed with patches 01–09 and 889 passed, 0 failed with patches 01–10 (882 before
plus the seven QD tests), plus the 20 tests of `rmcp-macros`.

| Models (and target paths) | Exercised by |
|---|---|
| `prim::missing_*`, `Option::ok_or_else`, `?` (Q09) | `detailed_task_input_required_requires_input_requests`; `q10_try_from_missing_payload_messages` (the three exact messages, with and without the other two fields, and as the `serde_json` error text; their byte lengths); `q10_wire_round_trip` (a status set to failed after `new` gives the failed message) |
| `Option::ok_or_else` on `Some` (Q09) | `detailed_task_*_roundtrip`; `q10_try_from_reads_only_the_status_field` (only the field of the status read, the others dropped); `q10_wire_round_trip` |
| `InputRequests` maps moved (Q06, Q08, Q09, Q12; Q05, Q07 read the variant or status) | `q10_payload_status_and_new`, `q10_from_puts_the_payload_in_its_field`, `q10_try_from_reads_only_the_status_field`, `q10_wire_round_trip` (an `InputRequests` map with a `roots/list` request; equality is the wire equality of `InputRequest`) |
| `<Cow<str> as PartialEq<&str>>::eq` (Q15, Q16) | `create_task_result_wire_shape` (deserialization requires `is_task`); `q10_result_type_checks` (borrowed constants and owned values; other case, leading or trailing space, longer words, the other constants and the empty string give `false`) |

Mutation check (2026-11-29, scratch copy with patches 01–10, the same `cargo test` filtered to
`model::task`, 14 tests; each mutant alone): all 15 mutants killed (list in the header of
`02-phase2-tests.patch`), among them the three `prim` messages changed (backticks dropped, the
failed text for the completed one, quotes dropped) and T1's completed closure calling
`prim::missing_error`, each killed by `q10_try_from_missing_payload_messages`; `is_task` ignoring
ASCII case and `is_complete` as a prefix test, each killed by `q10_result_type_checks` alone;
since review round 3 a builder that also changes another field (`with_status_message` clearing
`created_at`, which the earlier test missed, `with_ttl_ms` clearing the poll interval,
`with_poll_interval_ms` clearing the status message), each killed by `q10_task_builders` alone:
the test now compares the whole `Task` after each builder. Re-run with the new test
(2026-11-29): 889 passed, 0 failed on the patch-01..09 and patch-01..10 copies.

**Clippy.** `cargo clippy --locked --no-default-features --features <translated>,macros --lib`,
with the `dev` and the `test` profile, on the patch-01..09 and patch-01..10 copies (2026-11-29,
`nightly-2026-09-17`): exit 0 on all four, the same warning locations on both copies (30 lines
starting with `warning` with `dev`, 22 with `test`), none in `task.rs`. Without the allow, the
closures of hunk T1 (`|| prim::missing_input_requests()` and the two others) add three
`clippy::redundant_closure` warnings (default lint; 33 and 25); passing the function items instead
makes Aeneas fail with a name clash (`formal/trusted/issues/aeneas-task.md`). So T1 puts
`#[allow(clippy::redundant_closure)]` on `try_from` (decision QD2: the lead's decision on the
clippy allow, 2026-11-29, recorded under QD2; precedent AD3/AD6: clippy allows inside translation
patches).

**Linkage of the task targets** (plan Section 19; human decisions QD1, QD2). The patch-10 start
point of Q09 and the opaque entry `rmcp::model::task::prim` are dropped from the copy's Charon
settings; the other 15 stay start points and are translated from the unmodified source. Q08, Q09
and Q13 are trait-impl methods, which Charon resolves only from an impl pattern as the first path
element without the trait's generic arguments (`{impl core::convert::From for
rmcp::model::task::DetailedTaskWire}::from`); the settings check of
`scripts/aeneas-translate.sh` compares such a pattern with the elements of a translated name from
its `{impl ..}` element on, trait arguments dropped (`implpath`), and requires exactly one local
function per pattern (QD2). `rmcp::model::mrtr::InputRequest` joins `SDK_OPAQUE` (a type with no
body), and its one abstract-type block, `axiom model.mrtr.InputRequest : Type` with its docstring
and source lines, is the only SDK block an unmodified-source template may hold (`SDK_EXTERNAL`,
QD1); any other block citing `crates/rmcp/src/` in a template still fails. Run (2026-11-29,
scratch clone with these changes and the lead-owned changes committed):
`scripts/check-original-linkage.sh` exit 0 (Funs.lean 162 blocks: 159 identical, 3 std trait
instances equal up to committed-only fields, as at patch 09; Types.lean 81, the templates 47 and
12, identical; 1049 constants and 53 externals elaborated). Controls (`python3 -I
scripts/linkage/controls.py <run> <controls-dir>`, 2026-11-29): 59 of 59 cases have their expected
outcome, the 43 earlier ones and 16 new: group D (the template allowance: the InputRequest block
accepted; another SDK type, a second SDK block, the block with another type, with other source
lines, and in the functions template each refused) and group E (the impl start points on
synthetic translations: one impl, nested trait arguments and a closure below the method pass; two
impls of the trait for the type, a non-local function only, another type, a type with arguments
and another method fail; since review QR1 also a fn-type trait argument with `->`, alone (passes)
and beside another impl (fails)). With the allowance disabled the D positive case and seven A cases
fail, and with `implpath` the identity the E positive cases and the two-impl case fail (45 of 57,
before QR1; with the pre-QR1 script the two `->` cases fail, 57 of 59), so the cases depend on the
new rules.

## Tool builder externals (translation patch 11, targets L01–L18)

Adopted by human decision LD1, 2026-11-30, after two reviews at the translation stage. Translation
patch 11 (`formal/trusted/patches/11-tool.patch`) lets the Tool builders of
`crates/rmcp/src/model/tool.rs` translate. Seventeen of the 18 targets translate from the unmodified
source (linkage `ORIGINAL`, certified by `scripts/check-original-linkage.sh`): L01–L09
`ToolAnnotations::{new, from_raw, with_title, read_only, destructive, idempotent, open_world,
is_destructive, is_idempotent}` (L01 calls the derived `Default for ToolAnnotations`, translated)
and L10–L17 `Tool::{new, new_with_raw, with_title, with_raw_output_schema, with_annotations,
with_icons, with_meta, annotate}`; the generic `Into` parameters (`impl Into<String>`, `N:
Into<Cow<'static, str>>`, `S: Into<Arc<JsonObject>>`) stay generic over the caller's instance. L18
`Tool::schema_as_json_value` needs the patch (linkage `patch-11`, hunk L1): it builds
`Value::Object`, a variant of the enum of the opaque crate `serde_json`, which makes Aeneas abort
(`formal/trusted/issues/aeneas-tool.md`, the same failure as `meta-4`); the patch moves the
constructor into the function `object_value` of the private module `tool::prim` (opaque in the
translation). Not covered: `Tool::{with_output_schema, with_input_schema}` (feature `server`,
schemars) and the derived serde impls.

Every function model is a definition in `formal/trusted/Rmcp/FunsExternal.lean` (section
"`tool.rs` Tool builders"), with its source cited in its docstring; all are exact. No new type
model, no `opaque` constant, no axiom; `axioms.lock` stays empty. L01–L17 reach no new external
(`Option::unwrap_or` and `Default for Option` are in the Aeneas library, the `Into` instances are
the caller's).

Models, with their Rust source (`rust-src` of `nightly-2026-11-25`; `rmcp` lines refer to
`7caec76`):

| Model | Source |
|---|---|
| `<Arc<T> as AsRef<T>>::as_ref`: the shared value (`ok self.data`), as `Deref` | `alloc/src/rcs/arc.rs` lines 4380–4385 (`as_ref` is `self` coerced through `Deref`), 2563–2565 (`deref`) |
| `<Map<String, Value> as Clone>::clone`: the same entries (`ok self`) | `serde_json-1.0.158` `src/map.rs` lines 403–409; `alloc/src/collections/btree/map.rs` lines 233–316 (`BTreeMap::clone`); `src/value/mod.rs` line 115 (derived `Clone` of `Value`) |
| `prim::object_value`: the constructor `.Object map` | patch 11 (the expression of `tool.rs` line 257 upstream) |

Stated exceptions (to be listed in `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external
models"): a stack overflow on a deeply nested value is not modelled. (1) `Map::clone` clones every
value with the derived, recursive `Clone` of `Value` (L18, on a deeply nested input schema; as for
the `_meta` helpers). (2) Rust drop glue is not modelled: dropping a deeply nested
`serde_json::Value` recurses (`serde_json` 1.0.158 has no iterative `Drop` for `Value` or `Map`), in
L13 `with_raw_output_schema` when the previous `output_schema` is replaced and its `Arc` was the
last one to the map (`tool.rs` line 211), and in L16 `with_meta` when the previous `_meta` (a
`MetaObject` map) is replaced (line 229), as for Q11 (the patch-10 section). No other target drops a `Value`: L12
drops only the previous title (`String`), L14 and L17 the previous `ToolAnnotations` (strings and
booleans), L15 the previous `Vec<Icon>` (strings and `IconTheme`), L03 the default's `None` title,
L04–L07 an `Option<bool>`; L01, L02, L10 and L11 build new values, and L08, L09 and L18 only
borrow `self` (L18 moves the clone into its result). What the caller's `Into` instances (L03,
L10–L12) do is the caller's code.

Translation runs (2026-11-30, Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust
`nightly-2026-11-25`, scratch clone of the repository with this change and the lead-owned
changes): `scripts/aeneas-translate.sh` exit 0 twice (Charon settings applied: 838 translated
items, none excluded, opaque items bodiless, 198 `start_from` patterns matched, 131 of 131
`Type::method` patterns naming their expected methods; "all 240 targets defined in Funs.lean; no
sorry"; `Funs.lean` sha256 `89be7271e18f675db410477fe129b6388047921683d37268d81786329aae5ca9`
matching its new pin; the two runs byte-identical (`Funs.lean`, `Types.lean`, the two `External`
templates, `translation.json`), and byte-identical to the run without the LD tests of patch 02);
every target L01–L18 has a `def` with a body in `Funs.lean`. Measured first without the patch:
with the unmodified `tool.rs`, Aeneas exits 2 on L18 ("Can't get the list of fields of this adt:
.. serde_json::value::Value"); with L18 removed from `start_from`, L01–L17 translate.

Blob ids of `crates/rmcp/src/model/tool.rs` (`git hash-object`, abbreviated): upstream `be7cbbd`;
after patches 01–10 `01bba9d` (patch 02 appends the new test module `tool_boundary_tests`; no
other patch touches the file); after patches 01–11 `689e72b` (the `index` line of patch 11
records these two).

Tests. `tool.rs` has no upstream test module; patch 02 appends `tool_boundary_tests` with three LD
tests `l11_*` (expected values computed from the upstream source, not from the Lean models).
Recorded run (2026-11-30, toolchain `nightly-2026-11-25` as in `patched-tests.yml`, overflow checks
and debug assertions on, the resolution checked by `scripts/aeneas-translate.sh --check-deps`):
`cargo test --locked --no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros --lib`:
892 passed, 0 failed with patches 01–11 (889 before plus the three LD tests); the three LD tests
also pass with patches 01–10 (upstream `tool.rs`). The tests run with
`serde_json/arbitrary_precision` on (rmcp's dev-dependency, `crates/rmcp/Cargo.toml`, line 243 at
upstream `7caec76`; Cargo unifies the feature into the test build), while the models are of the
translated configuration without it (decision YD6). For these three models it does not matter:
`Map::clone`, `Arc::as_ref` and the `Object` constructor never inspect a `Number` (the clone copies
it whatever its representation), and `preserve_order` is off in both configurations (the test build
enables only the `serde_json` features `std`, `alloc`, `default` and `arbitrary_precision`,
`cargo tree -e features`, 2026-11-30), so the map is a `BTreeMap` in both and the key-order
assertion of `l11_schema_as_json_value` holds for both. No probe is needed.

| Models (and target paths) | Exercised by |
|---|---|
| `prim::object_value`, `Arc::as_ref`, `Map::clone` (L18) | `l11_schema_as_json_value` (the value is `Value::Object` of the schema with nested objects and a mixed array, keys in ascending order; the schema unchanged and the `Arc` still shared; repeated calls equal; the empty schema gives `{}`) |
| L01–L09 (no external but `Option::unwrap_or`, `Default for Option`) | `l11_annotations_builders` |
| L10–L17 (the caller's `Into` instances) | `l11_tool_builders` (`&str`, `String`, `JsonObject` and `Arc<JsonObject>` arguments) |

Mutation check (2026-11-30, scratch copy with patches 01–11, the same `cargo test` filtered to
`model::tool`, 3 tests; each mutant alone): all 16 mutants killed (list in the header of
`02-phase2-tests.patch`), among them `prim::object_value` returning an empty map or dropping a
key (killed by `l11_schema_as_json_value`) and a builder that also sets or clears another field
(killed by the builder test of its type: each builder is compared with the whole value, applied
both to the all-`None` value and to a value with every field set).

**Clippy.** `cargo clippy --locked --no-default-features --features <translated>,macros --lib`,
with the `dev` and the `test` profile (`--profile test`), on the patch-01..10 and patch-01..11
copies (2026-11-30, `nightly-2026-11-25`): exit 0 on all four, the same warning locations on both
copies (30 lines starting with `warning` with `dev`, 52 with `test`), none in `tool.rs`.

**Linkage of the tool targets** (plan Section 19). The patch-11 start point of L18 and the opaque
entry `rmcp::model::tool::prim` are dropped from the copy's Charon settings; the other 17 stay
start points (all in the `Type::method` form) and are translated from the unmodified source. No
new linkage rule: no opaque SDK type, no impl pattern, no new template allowance. Run
(2026-11-30, scratch clone with these changes and the lead-owned changes committed):
`scripts/check-original-linkage.sh` exit 0 (the unmodified-source run: 98 of 98 `Type::method`
patterns, "all 140 targets defined"; Funs.lean 180 blocks: 177 identical, 3 std trait instances
equal up to committed-only fields, as at patch 10; Types.lean 83, the templates 47 and 12,
identical; 1098 constants and 53 externals elaborated). Controls (`python3 -I
scripts/linkage/controls.py <run> <controls-dir>`, 2026-11-30): 59 of 59 cases have their expected
outcome; no new case (patch 11 adds no rule the existing groups do not cover).

## Resource builder externals (no translation patch, targets U01–U19)

Adopted by human decision UD1, 2026-11-30 (the model, its stated exception and no translation
patch), after two reviews at the translation stage. Every target of
`crates/rmcp/src/model/resource.rs` translates from the unmodified source (linkage `ORIGINAL`,
certified by `scripts/check-original-linkage.sh`); no translation patch is needed. U01–U08
`Resource::{new, with_title, with_description, with_mime_type, with_size, with_icons, with_meta,
with_annotations}`, U09–U15 `ResourceTemplate::{new, with_title, with_description,
with_mime_type, with_icons, with_meta, with_annotations}` and U16–U19 `ResourceContents::{text,
blob, with_mime_type, with_meta}`; the generic `impl Into<String>` parameters stay generic over
the caller's instance. The two enum builders U18 and U19 (`match &mut self { … => *mt =
Some(..) }`) translate to a `match` on the value that rebuilds the same variant. The types
`ResourceTemplate` (a structure) and `ResourceContents` (an inductive with the variants
`TextResourceContents` and `BlobResourceContents`) are new in `Types.lean`; `Resource` and
`Annotations` were already translated (reached from `skill.rs`). Not covered: the derived impls
(serde, `Clone`, `PartialEq`, `Debug`) and upstream's `mod tests`.

The one model is a definition in `formal/trusted/Rmcp/FunsExternal.lean` (section "`resource.rs`
builders"), with its source cited in its docstring; it is exact. No new type model, no `opaque`
constant, no axiom; `axioms.lock` stays empty. Only U16 reaches it, through the literal
`"text/plain".into()`, which Aeneas translates as the library's blanket `Into` instance
`core.convert.IntoFrom` over `From<&str> for String` (a new template entry and a new generated
std trait instance `alloc.string.String.Insts.CoreConvertFromShared0Str`); the string literal is
an Aeneas `toStr`, whose length side condition the kernel checks (no native-code axiom). The
other targets reach only the caller's `Into<String>` instances. Spec theorems
(`from_spec`, `from_toStr`, `into_toStr`, and `from_eq_to_owned`, the same function as the
`str::to_owned` model) are in `formal/proofs/Proofs/External/Resource.lean`.

Model, with its Rust source (`rust-src` of `nightly-2026-11-25`; `rmcp` lines refer to `7caec76`):

| Model | Source |
|---|---|
| `<String as From<&str>>::from`: the `String` with the same UTF-8 bytes (`strOfBytes?`; `fail undef` on bytes that are not UTF-8, which no Rust `&str` is), as the `str::to_owned` model | `alloc/src/string.rs` lines 3350–3358 (`fn from(s: &str) -> String { s.to_owned() }`); `alloc/src/str.rs` lines 260–263 (`to_owned`) |

Stated exceptions (to be listed in `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external
models"): a stack overflow on a deeply nested value is not modelled. Rust drop glue is not
modelled: dropping a deeply nested `serde_json::Value` recurses (`serde_json` 1.0.158 has no
iterative `Drop` for `Value` or `Map`), in U07 `Resource::with_meta` (`resource.rs` line 81), U14
`ResourceTemplate::with_meta` (line 156) and U19 `ResourceContents::with_meta` (lines 221–222)
when the previous `_meta` (a `MetaObject` map) is replaced, as for L16 (the patch-11 section). No
other target drops a `Value` on its success path: the other setters drop only a previous
`Option<String>`, `Option<u64>`, `Option<Vec<Icon>>` (strings and `IconTheme`) or
`Option<Annotations>` (roles, an `f32` and a string); U01, U09, U16 and U17 build new values. A
panic in the caller's `into` unwinds and drops `self` (in the setters with an `Into` argument,
possibly with its `_meta`), where the Lean result is already `fail` (review finding RT3). What the
caller's `Into` instances do is the caller's code.

Translation runs (2026-11-30, Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust
`nightly-2026-11-25`, scratch clone of the repository with this change and the lead-owned
changes): `scripts/aeneas-translate.sh` exit 0 three times (Charon settings applied: 861
translated items, none excluded, opaque items bodiless, 217 `start_from` patterns matched, 150 of
150 `Type::method` patterns naming their expected methods; "all 259 targets defined in Funs.lean;
no sorry"; `Funs.lean` sha256 `4cf1e88113a6a862611210ea16ded76e1c610b61982d3217f295e1631c124b54`
matching its new pin; the runs byte-identical (`Funs.lean`, `Types.lean`, the two `External`
templates, `translation.json`), and byte-identical to the run without the UD tests of patch 02);
every target U01–U19 has a `def` with a body in `Funs.lean`. Measured first on the unmodified
source with only the new `start_from` entries and targets: every target translated, and the only
new external was `From<&str> for String`, so no patch was drafted.

Blob ids of `crates/rmcp/src/model/resource.rs` (`git hash-object`, abbreviated): upstream
`9c27dce`; after patches 01–11 `c7db625` (patch 02 appends the new test module
`resource_boundary_tests` after the upstream `mod tests`; no other patch touches the file).

Tests. `resource.rs` has an upstream `mod tests` (7 tests, serialization only); patch 02 appends
`resource_boundary_tests` with four UD tests `u_*` (expected values computed from the upstream
source, not from the Lean models). Recorded run (2026-11-30, toolchain `nightly-2026-11-25` as in
`patched-tests.yml`, overflow checks and debug assertions on, the resolution checked by
`scripts/aeneas-translate.sh --check-deps`): `cargo test --locked --no-default-features
--features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros --lib`:
896 passed, 0 failed with patches 01–11 (892 before plus the four UD tests).

| Models (and target paths) | Exercised by |
|---|---|
| `From<&str> for String` (U16) | `u_string_from_str_model` (the empty string, ASCII and 2-, 3- and 4-byte UTF-8 sequences: same bytes and length, equal to `to_owned`; `"text/plain".into()` is the 10-byte literal) and `u_resource_contents_builders` (the MIME type of `text` is `"text/plain"`) |
| U01–U08 (the caller's `Into` instances) | `u_resource_builders` (`&str` and `String` arguments) |
| U09–U15 (the caller's `Into` instances) | `u_resource_template_builders` |
| U16–U19 (the caller's `Into` instances) | `u_resource_contents_builders` (both variants) |

Mutation check (2026-11-30, scratch copy with patches 01–11, the same `cargo test` filtered to
`model::resource`, 11 tests; each mutant alone): all 12 mutants killed by a UD test alone (list in
the header of `02-phase2-tests.patch`), among them the literal `"text/plai"`, `text` with its
arguments swapped, `with_mime_type` or `with_meta` ignoring one variant, `with_meta` on the blob
variant also clearing the MIME type, `Resource::with_icons` reversing the vector, and a builder
that also sets or clears another field (each builder is compared with the whole value, applied both to the
all-`None` value and to a value with every field set). The two named before the builder case
survived the first version of the tests (review finding RT1); `u_icons` now has two distinct icons
and `u_resource_contents_builders` checks `with_mime_type` followed by `with_meta` on both
variants. `u_resource_template_builders` also calls `ResourceTemplate::with_title` with a
`String`.

**Clippy.** `cargo clippy --locked --no-default-features --features <translated>,macros --lib`,
with the `dev` and the `test` profile (`--profile test`), on the patch-01..11 copy with the UD
tests (2026-11-30, `nightly-2026-11-25`): exit 0 on both, 30 lines starting with `warning` with
`dev` and 52 with `test`, the counts of the tool cycle, none in `resource.rs`.

**Linkage of the resource targets** (plan Section 19). All 19 are start points in the
`Type::method` form, translated from the unmodified source. No new linkage rule: no patch, no
opaque SDK type, no impl pattern, no new template allowance. Run (2026-11-30, scratch clone with
these changes and the lead-owned changes committed): `scripts/check-original-linkage.sh` exit 0
(the unmodified-source run: 117 of 117 `Type::method` patterns, "all 159 targets defined";
Funs.lean 200 blocks: 197 identical, 3 std trait instances equal up to committed-only fields, as
at patch 11; Types.lean 85, the templates 48 and 12, identical; 1152 constants and 54 externals
elaborated). Controls (`python3 -I scripts/linkage/controls.py <run> <controls-dir>`,
2026-11-30): 59 of 59 cases have their expected outcome; no new case (no new rule).

## Content block externals (translation patch 12, targets B01–B30)

Adopted by human decisions BD1 (hunk C1 of `12-content.patch`) and BD2 (the `IMPL_MULTI` start
point of B30 and its controls, the `String::new` model, its stated exception and the BD tests),
2026-11-30, after two reviews at the translation stage; measured 2026-11-30. Targets of
`crates/rmcp/src/model/content.rs`: B01–B09 `{TextContent, ImageContent,
AudioContent}::{new, with_meta, with_annotations}`, B10–B13 `EmbeddedResource::{new, get_text,
with_meta, with_annotations}`, B14 `ToolUseContent::new`, B15–B16 `ToolResultContent::{new,
error}` (deprecated by SEP-2577; the file's `#![expect(deprecated)]` covers them), B17–B27
`ContentBlock::{text, image, audio, resource, embedded_text, resource_link, as_text, as_image,
as_resource, as_resource_link, as_audio}` and B28–B30 `IntoContents::into_contents` for
`ContentBlock`, `String` and `()`. B21 translates through hunk C1 of patch 12 (linkage
`patch-12`); the other 29 translate from the unmodified source (linkage `ORIGINAL`, certified by
`scripts/check-original-linkage.sh`). The generic `impl Into<String>` parameters stay generic over
the caller's instance. The `Option<&T>` accessors B23–B27 translate to `Option T`; `vec![x]` (B28,
B29) to `alloc.slice.Slice.into_vec` of a one-element `Array.make`, and `vec![]` (B30) to
`alloc.vec.Vec.new`, all of the Aeneas library. The types `TextContent`, `ImageContent`,
`AudioContent`, `EmbeddedResource`, `ToolUseContent`, `ToolResultContent` and the inductive
`ContentBlock` (five variants) are new in `Types.lean`; `ResourceContents`, `Resource`,
`MetaObject` and `Annotations` were already translated (Aeneas moves their blocks earlier in
`Types.lean`; the blocks are unchanged). Not covered: `ContentBlock::json` (generic serde and
`ErrorData`), `JsonContent`, the derived impls and upstream's `mod tests`.

The one new model is a definition in `formal/trusted/Rmcp/FunsExternal.lean` (section
"`content.rs` content blocks"), with its source cited in its docstring; it is exact. No new type
model, no `opaque` constant, no axiom; `axioms.lock` stays empty. Only B11 reaches it (the blob
branch of `get_text`). B11's text branch reaches `Clone` of `String` and B21 (after hunk C1)
`ToOwned` of `str`, both reviewed models of earlier cycles. Without hunk C1, B21 reaches the
blanket `ToString` over `Display` of `str`, which has no exact model (`core::fmt::Formatter` is
opaque in the Aeneas library; `formal/trusted/issues/aeneas-content.md`, Issue 1). The string
literal `"text/plain"` is an Aeneas `toStr`, whose length side condition the kernel checks (no
native-code axiom). No model law is needed (`String::new` is `ok ""` by definition).

Model, with its Rust source (`rust-src` of `nightly-2026-11-25`; `rmcp` lines refer to `7caec76`):

| Model | Source |
|---|---|
| `String::new`: the empty string; never fails (no allocation) | `alloc/src/string.rs` lines 450–452 (`String { vec: Vec::new() }`); `alloc/src/vec/mod.rs` lines 473–475; `alloc/src/raw_vec/mod.rs` lines 113–115 |

Hunk C1 (`"text/plain".to_string()` becomes `.to_owned()` in B21) relies on: `ToString` for `str`
is specialised to `String::from(s)` (`alloc/src/string.rs` lines 3013–3018 and 3160–3194),
`String::from(&str)` is `s.to_owned()` (lines 3350–3358), and `to_owned` copies the bytes
(`alloc/src/str.rs` lines 260–263).

Stated exception (for `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external models", at
cycle close; human decision BD2, 2026-11-30): a stack overflow on a deeply nested value is not
modelled (it aborts the process). Rust drop glue is not modelled (the translation treats a drop as a
no-op), and `serde_json 1.0.158` has no iterative `Drop` for `Value` or `Map`, so dropping a deeply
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

Translation runs (2026-11-30, Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust
`nightly-2026-11-25`, scratch clone of the repository with this change and the lead-owned
changes): `scripts/aeneas-translate.sh` exit 0 (Charon settings applied: 899 translated items,
none excluded, opaque items bodiless, 247 `start_from` patterns matched, 177 of 177
`Type::method` patterns naming their expected methods; "all 289 targets defined in Funs.lean; no
sorry"; `Funs.lean` sha256 `32b8f23054ec01c4639bb86f8ff5f3ea9cf9e897de1234a7bc3ff5c5127f411b`
matching its new pin; the runs byte-identical (`Funs.lean`, `Types.lean`, the two `External`
templates, `translation.json`), and byte-identical to the run without the BD tests of patch 02);
every target B01–B30 has exactly one `def` with a body in `Funs.lean`. Measured first on the
unmodified source with only the new `start_from` entries and targets: every target translated
(B30 through the `{impl … for _}` pattern; its exact pattern with `()` does not parse,
`aeneas-content.md` Issue 2), and `lake build Rmcp` failed on three externals:
`alloc.string.String.new` (B11), `alloc.string.ToString.Blanket.to_string` and the `Display`
instance of `str` (B21). With hunk C1 only `String::new` is new in the template.

Blob ids of `crates/rmcp/src/model/content.rs` (`git hash-object`, abbreviated): upstream
`11b2f0e`; after patches 01–11 `42ec586` (patch 02 appends the new test module
`content_boundary_tests` after the upstream `mod tests`; no other patch touches the file); after
patch 12 `0c920ba`.

Tests. `content.rs` has an upstream `mod tests` (6 tests, serialization only); patch 02 appends
`content_boundary_tests` with seven BD tests `b12_*` (expected values computed from the upstream
source, not from the Lean models). Recorded run (2026-11-30, toolchain `nightly-2026-11-25` as in
`patched-tests.yml`, overflow checks and debug assertions on, the resolution checked by
`scripts/aeneas-translate.sh --check-deps`): `cargo test --locked --no-default-features
--features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros --lib`:
903 passed, 0 failed with patches 01–12 (896 before plus the seven BD tests); the BD tests also
pass on the copy with patches 01–11 (upstream `content.rs`).

| Models (and target paths) | Exercised by |
|---|---|
| `String::new` (B11, blob branch) | `b12_string_models` (equal to `""` and `String::default()`, no bytes) and `b12_embedded_resource` (`get_text` of a blob is the empty string) |
| hunk C1, `ToOwned` of `str` (B21) | `b12_string_models` (`to_owned` equals `to_string` in bytes for `""`, `"text/plain"` and 2-, 3- and 4-byte UTF-8 text) and `b12_content_block_builders` (the MIME type of `embedded_text` is `"text/plain"`) |
| `Clone` of `String` (B11, text branch) | `b12_embedded_resource` (multi-byte text, the block unchanged) |
| B01, B04, B07, B14–B16 (the caller's `Into` instances) | `b12_flat_builders`, `b12_tool_use_and_result` (`&str` and `String` arguments; `TextContent::new` stores `" a "` untrimmed) |
| B02–B03, B05–B06, B08–B13 (field selection) | `b12_flat_builders`, `b12_embedded_resource` (applied to the all-`None` value and to a value with every field set, the old annotations with every field set) |
| B17–B19, B21 (the caller's `Into` instances), B20, B22–B27 | `b12_content_block_builders` (`&str` arguments; `String` for B17, B19, B21), `b12_content_block_accessors` (each variant) |
| B28–B30 (`into_vec`, `Vec::new` of the library) | `b12_into_contents` |

Mutation check (2026-11-30, scratch copy with patches 01–12, the same `cargo test` filtered to
`model::content`, 13 tests; each mutant alone): all 28 mutants killed by a BD test (list in the
header of `02-phase2-tests.patch`); no upstream test kills any of them. Three survived the first
version of the tests (review finding CT2) and are killed since the "full" fixtures carry
annotations with `last_modified` set, the blob fixture a MIME type, and `TextContent::new(" a ")`
is checked: `TextContent::with_annotations` keeping the old `last_modified` when the new one is
`None`, `TextContent::new` trimming the text, and the blob branch of `get_text` returning the
blob's MIME type. Among the others: the literal
`"text/plai"`, `embedded_text` with MIME type `None`, with URI and content swapped or with a
`_meta`; `get_text` returning a non-empty string for a blob or the URI for a text resource;
`ToolResultContent::new`/`error` with the other `is_error` or reversed blocks; each accessor
returning `None` for its own variant; `into_contents` duplicating, dropping or adding a block; and
a builder that also sets or clears another field (each builder is compared with the whole value,
applied both to the all-`None` value and to a value with every field set).

**Clippy.** `cargo clippy --locked --no-default-features --features <translated>,macros --lib`,
with the `dev` and the `test` profile (`--profile test`), on the patch-01..12 copy with the BD
tests and on the patch-01..11 copy without them (2026-11-30, `nightly-2026-11-25`): exit 0 on
all four, 30 lines starting with `warning` with `dev` and 52 with `test` on both copies, none in
`content.rs`; `cargo clippy -p rmcp --no-default-features --features request-state --lib -- -D
warnings` on the patched copy: exit 0. (A first version of `b12_string_models` tripped
`clippy::needless_as_bytes`; fixed before the recorded runs.)

**Linkage of the content targets** (plan Section 19). B01–B27 are start points in the
`Type::method` form, B28 and B29 impl patterns (QD2), and B30 the impl glob
`{impl rmcp::model::content::IntoContents for _}::into_contents`, which
`scripts/aeneas-translate.sh` accepts only through `IMPL_MULTI` (exactly the methods of B28–B30;
new rule, human decision BD2, 2026-11-30). B21 is dropped from the unmodified-source run (`patch12`
set of `scripts/check-original-linkage.sh`, `PATCH12_TARGETS`); no opaque entry, no opaque SDK
type, no new template allowance. Run (2026-11-30, scratch clone with these changes and the
lead-owned changes committed): `scripts/check-original-linkage.sh` exit 0 (the unmodified-source
run: 143 of 143 `Type::method` patterns, "all 188 targets defined"; Funs.lean 229 blocks: 226
identical, 3 std trait instances equal up to committed-only fields, as at patch 11; Types.lean
92, the templates 49 and 12, identical; 1284 constants and 55 externals elaborated). Controls
(`python3 -I scripts/linkage/controls.py <run> <controls-dir>`, 2026-11-30): 65 of 65 cases have
their expected outcome (59 before, plus six new section-E cases for `IMPL_MULTI`).

## Prompt builder externals (translation patch 13, targets P01–P14)

Adopted by human decision PD1, 2026-11-30 (hunk P1 of `13-prompt.patch` and the PD tests of
`02-phase2-tests.patch`); measured 2026-11-30. Targets of `crates/rmcp/src/model/prompt.rs`:
P01–P05 `Prompt::{new, from_raw, with_title, with_icons, with_meta}`, P06–P09
`PromptArgument::{new, with_title, with_description, with_required}` and P10–P14
`PromptMessage::{new, new_text, new_resource, new_text_with_meta, new_resource_link}`. P01 and
P02 translate through hunk P1 of patch 13 (linkage `patch-13`); the other 12 translate from the
unmodified source (linkage `ORIGINAL`, certified by `scripts/check-original-linkage.sh`). The
generic `Into<String>` parameters stay generic over the caller's instance (P01, P02, P03, P06–P08,
P11, P13 take the instance as an argument). The types `Prompt`, `PromptArgument` and
`PromptMessage` are new in `Types.lean`, with the two closure types of hunk P1
(`model.prompt.Prompt.new.closure`, `model.prompt.Prompt.from_raw.closure`, both `Unit`: the
closures capture nothing); `ContentBlock`, `TextContent`, `EmbeddedResource`, `ResourceContents`,
`Resource`, `Icon`, `MetaObject`, `Annotations` and `Role` were already translated (unchanged).
Not covered (decision PD2): `PromptMessage::{new_image, new_audio}` (feature `base64`, enabled
in the translated configuration through `request-state`; `BASE64_STANDARD.encode`), the derived impls and
upstream's `mod tests`.

No new model: no definition in `formal/trusted/Rmcp/FunsExternal.lean` or `TypesExternal.lean`,
no `opaque` constant, no axiom; `axioms.lock` stays empty, and the two `External` templates are
byte-identical to those of the translation before this change. The closures of hunk P1 become the
generated instances `model.prompt.Prompt.new.closure.Insts.CoreOpsFunctionFnOnceTupleDString`
and `model.prompt.Prompt.from_raw.closure.Insts.CoreOpsFunctionFnOnceTupleT1String`, whose
`call_once` is the caller's `Into` instance applied to the argument, passed to
`core.option.Option.map` of the Aeneas library. P12 reaches `String::new` (the blob branch), the
model of the `content.rs` section (human decision BD2), and P11 calls the translated B17
`ContentBlock::text` (which calls B01 `TextContent::new`). P13 builds its `TextContent` and P14
its `ResourceLink` block with literals (they call neither B01 nor B22). No P target calls another
P target. No model law is needed.

Hunk P1 (`description.map(Into::into)` becomes `description.map(|d| d.into())` in P01 and P02)
relies on: `Option::map` is `match self { Some(x) => Some(f(x)), None => None }` (`rust-src`
`core/src/option.rs` lines 1160–1168 of `nightly-2026-11-25`), so with either `f` the call on
`Some(x)` is `<D as Into<String>>::into(x)`, once, and none on `None`; the closure captures
nothing.

Stated exception (for `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external models", at
cycle close; decision PD1): a stack overflow on a deeply nested value is not modelled (it aborts the
process). Rust drop glue is not modelled, and `serde_json 1.0.158` has no iterative `Drop` for
`Value` or `Map`, so dropping a deeply nested value recurses. On the success path this happens in
P05 `Prompt::with_meta` (`prompt.rs` lines 73–76) when the previous `_meta` (an `Option<MetaObject>`
map) is replaced, as in U07, U14, U19 and B02, B05, B08, B12. No other P target drops a `Value` on
its success path: P04 `with_icons` drops only a previous `Option<Vec<Icon>>` (strings), P03, P07 and
P08 a previous `Option<String>`, P09 an `Option<bool>`; P01, P02, P06 and P10–P14 build new values
from moved arguments. Off the success path, a panic in the caller's `into` unwinds and drops the
values already converted and the arguments not yet converted: in P01 and P02 the converted name, the
description and the `arguments` vector; in P03 `Prompt::with_title` (lines 63–66) `self`, with its
`_meta`; in P07 and P08 the argument (no `Value`); in P11 the role; in P13 `new_text_with_meta`
(lines 223–236) the role and the `meta` argument. The drops of a `_meta` in P03 and P13 may recurse
in the same way, but there the Lean result is already `fail`. What the caller's `Into` instances do
is the caller's code, not modelled here.

Translation runs (2026-11-30, Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust
`nightly-2026-11-25`, scratch clone of the repository with this change and the lead-owned
changes): `scripts/aeneas-translate.sh` exit 0 (Charon settings applied: 922 translated items,
none excluded, opaque items bodiless, 261 `start_from` patterns matched, 191 of 191
`Type::method` patterns naming their expected methods; "all 303 targets defined in Funs.lean; no
sorry"; `Funs.lean` sha256 `f0d29ee6c9f9f450057ab6900e296fd74810aea44b70d5dedb67607e5bff709d`
matching its new pin; the two runs byte-identical (`Funs.lean`, `Types.lean`, the two `External`
templates, `translation.json`), and byte-identical to the run without the PD tests of patch 02);
every target P01–P14 has exactly one `def` with a body in `Funs.lean`. Measured first on the
unmodified source with only the new `start_from` entries and targets: Charon exit 0, Aeneas exit
1 ("Unimplemented" and "Internal error" on the `FnOnce` impl of the item `Into::into`, at
`prompt.rs` lines 41 and 56; P01 and P02 not generated; `formal/trusted/issues/aeneas-prompt.md`,
Issue 1); the other twelve targets translated.

Blob ids of `crates/rmcp/src/model/prompt.rs` (`git hash-object`, abbreviated): upstream
`062655a`; after patches 01–12 `c831496` (patch 02 appends the new test module
`prompt_boundary_tests` after the upstream `mod tests`; no other patch touches the file); after
patch 13 `0eb672f`.

Tests. `prompt.rs` has an upstream `mod tests` (6 tests: serialization, `new_audio` and
`new_resource_link`/`new_resource` through JSON); patch 02 appends `prompt_boundary_tests` with
three PD tests `p13_*` (expected values computed from the upstream source, not from the Lean
models). Recorded run (2026-11-30, toolchain `nightly-2026-11-25` as in `patched-tests.yml`,
overflow checks and debug assertions on, the resolution checked by `scripts/aeneas-translate.sh
--check-deps`): `cargo test --locked --no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros --lib`:
906 passed, 0 failed with patches 01–13 (903 before plus the three PD tests); the PD tests also
pass on the copy with patches 01–12 (upstream `prompt.rs`).

| Models (and target paths) | Exercised by |
|---|---|
| hunk P1, the closures and `Option::map` (P01, P02) | `p13_prompt_builders` (`Some` multi-byte and `""` descriptions, `None`; the caller's instance `P13Shout` for the name and the description, also mixed with `&str`) |
| `String::new` (P12, blob branch) | `p13_prompt_message_builders` (the blob is empty, length 0) and `b12_string_models` |
| P03–P09 (field selection; the caller's `Into` instances) | `p13_prompt_builders`, `p13_prompt_argument_builders` (applied to the bare value and to a value with every field set; `&str`, `String` and `P13Shout`) |
| P10–P14 (B17 for P11) | `p13_prompt_message_builders` (each of P10–P14 called with `Role::User` and with `Role::Assistant` and compared with the whole expected message; each `_meta` argument in its place; `Some("")` is a text resource; the link resource unchanged) |

Mutation check (2026-11-30, scratch copy with patches 01–13, the same `cargo test` filtered to
`model::prompt`, 9 tests; each mutant alone): all 25 mutants killed, each by exactly one PD test
(list in the header of `02-phase2-tests.patch`); no upstream test kills any of them. Among them,
three of hunk P1: the description closure of `new` mapping to the empty string, `from_raw`
dropping the description, and `from_raw`'s closure returning a fixed string instead of the
caller's conversion. Two survived the first version of the tests (review finding PT2), which
called `new_text_with_meta` only with `User` and `new_resource_link` only with `Assistant`:
`new_text_with_meta` always setting `User` and `new_resource_link` always setting `Assistant`;
a third of the same kind (`new_text` always setting `Assistant`) was added with them. All three
now fail `p13_prompt_message_builders`, which calls each of P10–P14 with both roles.

**Clippy.** `cargo clippy --locked --no-default-features --features <translated>,macros --lib`,
with the `dev` and the `test` profile (`--profile test`), on the patch-01..13 copy with the PD
tests and on the same copy with `prompt.rs` reverted to `map(Into::into)` (2026-11-30,
`nightly-2026-11-25`): exit 0 on all four, 30 lines starting with `warning` with `dev` and 52 with
`test` on both copies, none in `prompt.rs`; `cargo clippy --no-default-features --features
request-state --lib -- -D warnings` on the patched copy: exit 0.

**Linkage of the prompt targets** (plan Section 19). P01–P14 are start points in the
`Type::method` form. P01 and P02 are dropped from the unmodified-source run (`patch13` set of
`scripts/check-original-linkage.sh`, `PATCH13_TARGETS`); no opaque entry, no opaque SDK type, no
new template allowance. Run (2026-11-30, scratch clone with these changes and the lead-owned
changes committed): `scripts/check-original-linkage.sh` exit 0 (the unmodified-source run: 155 of
155 `Type::method` patterns, "all 200 targets defined", P01 and P02 not translated; Funs.lean 241
blocks: 238 identical, 3 std trait instances equal up to committed-only fields, as at patch 12;
Types.lean 95, the templates 49 and 12, identical; 1335 constants and 55 externals elaborated).
Controls (`python3 -I scripts/linkage/controls.py <run> <controls-dir>`, 2026-11-30): 65 of 65
cases have their expected outcome (no new case: patch 13 adds no script rule).

## Capability builder externals (translation patch 14, targets J01–J47)

Adopted by human decisions JD1 (hunks C1 and C2 of `14-capabilities.patch` and the JD tests of
`02-phase2-tests.patch`), JD2 (the six models below and their stated exceptions), JD3 (the skills
functions are not targets), JD4 (the linkage of J07 and J08 through the widened `str`
instances) and JD5 (the shape-preserving write-back of `Option::as_mut`, review findings JT1a-1,
JT1b-2), 2026-12-01; measured 2026-12-01. Targets of `crates/rmcp/src/model/capabilities.rs`:
J01–J06 `FormElicitationCapability::{new, with_schema_validation}`,
`UrlElicitationCapability::new`, `ElicitationCapability::{new, with_form, with_url}`; J07, J08
`{ClientCapabilities, ServerCapabilities}::supports_tasks`; J09–J29 the `ServerCapabilities`
builder (`builder`, `build`, the `From` impl, the fourteen `enable_<field>`/`enable_<field>_with`
generated by the `builder!` macro, each in its own const-generic impl, and the hand-written
`enable_tool_list_changed`, `enable_prompts_list_changed`, `enable_resources_list_changed`,
`enable_resources_subscribe`, `enable_tasks`); J31–J47 the `ClientCapabilities` builder
(`builder`, `build`, the `From` impl, the ten `enable_<field>`/`enable_<field>_with`,
`enable_tasks`, `enable_roots_list_changed`, `enable_sampling_tools`, `enable_sampling_context`).
J30 and J44 (`enable_tasks`) translate through hunks C1 and C2 of patch 14 (linkage `patch-14`);
the other 45 translate from the unmodified source (linkage `ORIGINAL`, certified by
`scripts/check-original-linkage.sh`). The const parameters of the typestate (`const E: bool`, …)
become `Bool` arguments; the builder state types are `Unit`, `PhantomData` is `Unit`. The builder
types, their state types and the closure types of J07, J08 and hunk C1 are new in `Types.lean`;
the capability structures were already translated (unchanged). Not covered (decision JD3):
`ServerCapabilities::{skills, supports_skills, supports_directory_read}` and
`ServerCapabilitiesBuilder::{enable_skills, enable_skills_with_directory_read}` (serde of
`SkillsCapability` and the opaque enum `serde_json::Value`;
`formal/trusted/issues/aeneas-capabilities.md`); `enable_elicitation_schema_validation` (feature
`elicitation`, not in the translated configuration); the derived impls and upstream's `mod test`.

The six new models are definitions in `formal/trusted/Rmcp/FunsExternal.lean` (section
"`capabilities.rs` capability builders", with the helper `ExtModel.btreeContains`), each with its
source cited in its docstring; all are exact. No new type model, no `opaque` constant, no axiom;
`axioms.lock` stays empty. The other functions the targets reach have reviewed models or come
from the Aeneas library: `Default` of `BTreeMap` and of `serde_json::Map` (the `enable_<field>`
methods and J46, J47), `BTreeMap::insert`, `serde_json::Map::new` and `str::to_owned` (J30, J44),
the derived `Default` of the capability structures (translated), and `Option::is_some_and` (Aeneas
library). Without hunk C2, J30 and J44 reach the blanket `ToString` over `Display` of `str`, which
has no exact model (as B21 without hunk C1 of patch 12). No model law is needed.

Models, with their Rust source (`rust-src` of `nightly-2026-11-25`; `rmcp` lines refer to
`7caec76`), and why the Lean definition computes the Rust value:

| Model | Source and argument |
|---|---|
| `Default` of `PhantomData`: `ok ()` | `core/src/marker.rs` lines 860–864 (`fn default() -> Self { Self }`); `PhantomData<T>` is `Unit` in the translation, so its one value is the result |
| `Option::as_ref`: the same option | `core/src/option.rs` lines 743–748 (`Some(ref x) => Some(x)`, `None => None`); a shared borrow is its value in the translation. The Lean type merges `Option<&T>` and `Option<T>`; the value does not depend on which is meant (the exception of the `Option::copied` model, lead decision of patch 07) |
| `Option::as_mut`: the option, and a write-back that keeps its shape: `some x` when the original was `some` and the final value is `some x`, otherwise the original option (human decision JD5) | `core/src/option.rs` lines 766–771 (`Some(ref mut x) => Some(x)`, `None => None`): on `Some` the result borrows the payload mutably, whose final value is the new payload; on `None` it borrows nothing. Through the returned `Option<&mut T>` a caller can change only the payload, never `Some` into `None` or back, so no premise on the caller is needed (J26–J29, J45–J47) |
| `Option::get_or_insert_with`: on `some x` the payload `x` and `f` not called; on `none` the value of `call_once f ()` (failures propagate); the write-back stores the final value as `some` | `core/src/option.rs` lines 1807–1834 (`if let None = self { mem::forget(self.replace(f())) }`, then `self.as_mut().unwrap_unchecked()`) |
| `BTreeMap::new`: the empty entry list | `alloc/src/collections/btree/map.rs` lines 659–661 (no root, length 0, no allocation), as the reviewed `Default` model of patch 08 |
| `BTreeMap::contains_key`: `ExtModel.btreeContains`, a walk over the entries in order comparing `q.cmp(k.borrow())`: `Greater` continues, `Equal` is found, `Less` stops, the end is not found (failures propagate) | `alloc/src/collections/btree/map.rs` lines 993–999 (`self.get(key).is_some()`) and 731–741 (`get` through `search_tree`); `alloc/src/collections/btree/search.rs` lines 49–66 (`search_tree`) and 225–242 (`find_key_index`, the same comparison orientation). On entries sorted by key with distinct keys, a total, non-failing `Ord` of `Q` that agrees with the order of `K` through `borrow`, and a non-failing `borrow`, the linear walk finds the same answer as the descent through the nodes |

Hunk C1 (`get_or_insert_with(ExtensionCapabilities::new)` becomes `get_or_insert_with(||
ExtensionCapabilities::new())`) relies on: the function item and the closure, which captures
nothing, both call `BTreeMap::<String, JsonObject>::new()` once when called, and
`get_or_insert_with` calls `f` once, only on `None`. Hunk C2 (`to_string` becomes `to_owned` on
`TASKS_EXTENSION_ID`) relies on: `ToString` for `str` is specialised to `String::from(s)`
(`alloc/src/string.rs` lines 3160–3194), and `String::from(&str)` is `s.to_owned()` (lines
3350–3358).

Stated exceptions (in `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external models";
decision JD2): `BTreeMap::contains_key` assumes sorted entries with distinct keys and a lawful,
non-failing `Ord` (true of `Ord for str`, the only instance used, with `K = String`; every map built
by the reviewed models from `default`/`new` with `insert` keeps the order) and a non-failing
`Borrow::borrow` of `K` (the model of `Borrow<str>` for `String` fails only for a string longer than
`Usize.max` bytes, outside the size convention of `FunsExternal.lean`; review finding JT1a-3); the
`Option::as_ref` merge above; and a stack overflow on a deeply nested value is not modelled (Rust
drop glue is not modelled, and `serde_json 1.0.158` has no iterative `Drop` for `Value` or `Map`).
On the success path a deeply nested value is dropped where a target replaces a JSON object already
there: J12–J19 and J34–J37 (the previous value of the `JsonObject`-valued fields `experimental`,
`extensions`, `logging`, `completions`; the typestate does not exclude a present value, since the
builder fields are public), J40 and J41 (`sampling`), J30 and J44 (the previous settings of the
tasks key, returned by `BTreeMap::insert` and dropped) and J46, J47 (the previous `tools` or
`context` object). No other capabilities target drops a `Value` on its success path.

Translation runs (2026-12-01, Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust
`nightly-2026-11-25`, scratch clone of the repository with this change and the lead-owned
changes): `scripts/aeneas-translate.sh` exit 0 (Charon settings applied: 1068 translated items,
none excluded, opaque items bodiless, 316 `start_from` patterns matched, 240 of 240
`Type::method` patterns naming their expected methods; "all 364 targets defined in Funs.lean; no
sorry"; `Funs.lean` sha256 `427938b9baaf3d93aef8bff1c976f94904556da1e26f818f0f84d8a0ecd7984c`
matching its new pin; the two runs byte-identical (`Funs.lean`, `Types.lean`, the two `External`
templates, `translation.json`), and byte-identical to the run without the JD tests of patch 02);
every target J01–J47 has exactly one `def` with a body in `Funs.lean`. Measured first on the
unmodified source with only the new `start_from` entries and targets: Charon exit 0, Aeneas exit
1 ("Arrow types are not supported yet" for the two `enable_tasks`, `aeneas-capabilities.md` Issue
1), the other 45 translated; with hunk C1 alone the template declared the blanket `ToString` and
`Display` of `str` (Issue 2); with C1 and C2 the template declares exactly the six externals
above as new. `lake build --wfail Defs Proofs Specs Rmcp RmcpExternal` exit 0 with the models
(without them `Rmcp.Funs` fails on the unknown identifiers `core.option.Option.as_mut`,
`alloc.collections.btree.map.BTreeMapKVGlobal.new`, …); `scripts/lean-guard.sh` `sources`,
`build-log` and `axioms` exit 0 (0 trusted and 0 native-code axioms, kernel replay accepted).

Blob ids of `crates/rmcp/src/model/capabilities.rs` (`git hash-object`, abbreviated): upstream
`4efb7a5`; after patches 01–13 `f512f15` (patch 02 appends the new test module
`capabilities_boundary_tests` after the upstream `mod test`; no other patch touches the file);
after patch 14 `26fd7bc`.

Tests. `capabilities.rs` has an upstream `mod test` (12 tests: the builders on fresh values,
`enable_tasks`/`supports_tasks` through serialization, the skills functions, extensions
round trips); patch 02 appends `capabilities_boundary_tests` with six JD tests `j14_*`
(expected values computed from the upstream source, not from the Lean models). Recorded run
(2026-12-01, toolchain `nightly-2026-11-25` as in `patched-tests.yml`, overflow checks and debug
assertions on, the resolution checked by `scripts/aeneas-translate.sh --check-deps`): `cargo test
--locked --no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros --lib`:
912 passed, 0 failed with patches 01–14 (906 before plus the six JD tests); the JD tests also
pass on the copy with patches 01–13 (upstream `capabilities.rs`). The sixth,
`j14_enable_tasks_then_enable_extensions_drops_tasks`, pins bug H45 (human decision JS2):
`enable_tasks` does not set the `EXTENSIONS` flag of the typestate, so a later
`enable_extensions()` or `enable_extensions_with(m)` replaces the map and the tasks declaration
is lost (for both builders; in the other order it is kept).

| Models (and target paths) | Exercised by |
|---|---|
| hunks C1, C2, `Option::get_or_insert_with`, `BTreeMap::new`, `str::to_owned` (J30, J44) | `j14_enable_tasks` (a missing map created with the one entry `"io.modelcontextprotocol/tasks"` → `{}`; an existing map keeps its entries on both sides of the key in byte order; an empty map; existing tasks settings replaced; twice equals once; no other field changes; both builders) |
| `Option::as_ref`, `BTreeMap::contains_key` (J07, J08) | `j14_supports_tasks` (no map, the empty map, other keys only, six near keys (prefix, trailing `/`, suffix, case, leading space, the skills id), the key with any settings among other keys; the key in `experimental` does not count; server and client agree) |
| `Default` of `PhantomData` and of `BTreeMap`/`Map` (J09–J25, J31–J43) | `j14_builder_fields` (`builder().build()` is the default; each `enable_<field>` and `enable_<field>_with` sets only its field; all fields in reverse order through `From` and through `build`) |
| `Option::as_mut` (J26–J29, J45–J47) | `j14_sub_capability_setters` (each flag set on a present sub-capability, the others kept; `tools`/`context` replaced by the empty object; on a builder whose field is `None` under an enabled state, nothing changes) |
| J01–J06 (derived `Default`, field selection) | `j14_elicitation_capabilities` |
| J30, J44 with J14, J15, J36, J37 (order dependence, bug H45, JS2) | `j14_enable_tasks_then_enable_extensions_drops_tasks` (`enable_tasks` then `enable_extensions()` or `enable_extensions_with(m)`, `m` without the key: `supports_tasks` false, and on the server builder the map exactly `m`; the other order: true; both builders) |

Mutation check (2026-12-01, scratch copy with patches 01–14 and the first five JD tests, the same
`cargo test` filtered to `model::capabilities`, 17 tests; each mutant alone, non-test code only):
all 32 mutants killed by a JD test, 25 of them by JD tests only (list in the header of
`02-phase2-tests.patch`). One survived the first version of the tests: `with_url` also clearing the
form (the test set the URL before the form only); `j14_elicitation_capabilities` now sets them in
both orders.

**Clippy.** `cargo clippy --locked --no-default-features --features <translated>,macros --lib`,
with the `dev` and the `test` profile, on the patch-01..14 copy and on the same copy with patch 14
reversed (2026-12-01, `nightly-2026-11-25`, aarch64-apple-darwin host): exit 0 on all four, 29
warnings with `dev` and 51 with `test` on both copies, none in `capabilities.rs`; without the
`#[allow(clippy::redundant_closure)]` of hunk C1, 31 with `dev` (the two closures); `cargo clippy
--no-default-features --features request-state --lib -- -D warnings` on the patched copy: exit 0.

**Linkage of the capability targets** (plan Section 19). J01–J10, J12–J32 and J34–J47 are start
points in the `Type::method` form, J11 and J33 impl patterns
`{impl core::convert::From for …Capabilities}::from`, each naming exactly one local function
(QD2). J30 and J44 are dropped from the unmodified-source run (`patch14` set of
`scripts/check-original-linkage.sh`, `PATCH14_TARGETS`); no opaque entry, no opaque SDK type, no
new template allowance. J07 and J08 reach `contains_key` with `Q = str`, so the `str` instances of
`Ord`, `PartialOrd` and `Eq` now occur in the unmodified-source translation; the committed blocks
set the fields `min`, `lt` and `assert_fields_are_eq` that only patched code uses, accepted by the
widened-instance rules (`lt` and `assert_fields_are_eq` definitionally equal to the defaults;
`Ord::min` projected by no definition of env0 or of the models; human decision JD4, as YD5 for
`String`). Run (2026-12-01, scratch clone with these changes and the lead-owned changes
committed): `scripts/check-original-linkage.sh` exit 0 (the unmodified-source run: 202 of 202
`Type::method` patterns, "all 259 targets defined", J30 and J44 not translated; Funs.lean 343
blocks: 337 identical, 6 std trait instances equal up to committed-only fields; Types.lean 136,
the templates 55 and 12 identical (plus the one allowed SDK block); 1944 constants and 61
externals elaborated, 5 std trait instances). Controls (`python3 -I scripts/linkage/controls.py
<run> <controls-dir>`, 2026-12-01): 70 of 70 cases have their expected outcome, after the expected
count of the positive run changed from 3 to 5 std trait instances (no new case: patch 14 adds no
script rule).

## Completion API externals (translation patch 15, targets F01–F21)

Human decisions FD1 (hunk F1 and the module `prim` of `15-completion.patch`, the model below and the
FD tests of `02-phase2-tests.patch`), FD2 (`CompletionContext::argument_names` is not a target) and
FD3 (the `RequestParamsMeta` impl of `CompleteRequestParams` is not a target) were taken on
2026-12-01; measured 2026-12-01. Targets of `crates/rmcp/src/model.rs`, section "COMPLETION AND
AUTOCOMPLETE" (Rust source order): F01–F04 `CompletionContext::{new, with_arguments, get_argument,
has_arguments}`; F05, F06 `CompleteRequestParams::{new, with_context}`; F07–F12
`CompletionInfo::{new, with_all_values, with_pagination, has_more_results, total_available,
validate}`; F13 `Default for CompleteResult`, F14 `CompleteResult::new`; F15–F17
`Reference::{for_prompt, for_resource, reference_type}`; F18 `ResourceTemplateReference::new`; F19,
F20 `PromptReference::{new, with_title}`; F21 `ArgumentInfo::new`. F07 and F12 translate through
hunk F1 of patch 15, and F08 and F09, which call F07, with it (linkage `patch-15`); the other 17
translate from the unmodified source (linkage `ORIGINAL`, certified by
`scripts/check-original-linkage.sh`). `Reference::{as_prompt_name, as_resource_uri}` were already
M13/M14. New in `Types.lean` are `CompletionContext`, `CompleteRequestParams`, `ArgumentInfo` and
the closure type of F04 (`has_arguments`); `CompletionInfo`, `CompleteResult`, `Reference`,
`PromptReference` and `ResourceTemplateReference` were already translated (unchanged but for the
`Source` line numbers in their docstrings, which patch 15 shifts). `CompletionContext.arguments` is
`Option (HashMap String String RandomState Global)`, whose model is the entry list of
`TypesExternal.lean`. Not covered: `CompletionContext::argument_names` (decision FD2: it returns an
iterator over the keys of a `HashMap` with `RandomState`, in an order that depends on the random
hash keys and that no model computes; Aeneas stops on its closures,
`formal/trusted/issues/aeneas-completion.md` Issue 2), the `RequestParamsMeta` impl of
`CompleteRequestParams` (`meta`, `meta_mut`; decision FD3), the derived impls and upstream's `mod
tests`.

The one new model is a definition in `formal/trusted/Rmcp/FunsExternal.lean` (section "`model.rs`
completion API"), with its source cited in its docstring; it is exact. No new type model, no
`opaque` constant, no axiom; `axioms.lock` stays empty. The other functions the targets reach have
reviewed models or come from the Aeneas library: `HashMap::get` with the `Borrow<str>` of `String`
(F03; a new instance `Q = str` of the reviewed model, see below), `HashMap::is_empty` and
`Option::as_ref` (F03, F04), `Option`'s `Try::branch` and `FromResidual::from_residual` (the `?` of
F03; existing models), `Option::is_some_and`, `Option::unwrap_or`, the `Default` of `Option` and
`Vec`, `Vec::len` and the `as u32` cast (`UScalar.cast`, F08; the length is at most 100 there),
`Result`'s `Try::branch` and `FromResidual::from_residual` with `core.convert.FromSame` (the `?` of
F08 and F09) from the Aeneas library, and the caller's `Into<String>` instances (F15, F16, F18–F21;
e.g. `From<&str>` of `String`, decision UD1). Without hunk F1 the template declares
`alloc::fmt::format` and `core::hint::must_use`, and the first has no exact model (Issue 1). No
model law is needed.

| Model | Source and argument |
|---|---|
| `model.prim.too_many_values_message len max`: `ok ("Too many completion values: " ++ toString len.val ++ " (max: " ++ toString max.val ++ ")")` | `crates/rmcp/src/model.rs` (patched copy) lines 3668–3670, the original `format!("Too many completion values: {} (max: {})", len, max)` of `model.rs` lines 3605–3609 and 3655–3659 at `7caec76`; `Display for usize`, `core/src/fmt/num.rs` lines 121–151 (`impl_Display!`, instantiated for `usize` at line 622, `rust-src` of `nightly-2026-11-25`): `f.pad_integral(true, "", digits)`, the decimal digits without sign; the `{}` placeholders set no width, fill or precision, so `pad_integral` writes the digits unchanged. Lean's `toString` of a `Nat` is its decimal digits. At most 76 bytes, so no capacity panic |

Hunk F1 relies on: the call `prim::too_many_values_message(values.len(), Self::MAX_VALUES)`
evaluates the two arguments in the order the `format!` did, and the function formats them with the
same template; the result is returned in `Err` at the same point, only when the length exceeds
`MAX_VALUES` (100).

Stated exceptions: no new exception kind, but one new instance of a reviewed model. F03 calls
`HashMap::get` with `Q = str` (`alloc.string.String.Insts.CoreBorrowBorrowStr`,
`Str.Insts.CoreHashHash`, `Str.Insts.CoreCmpEq`), where the six earlier call sites use `Q = String`
(blanket `Borrow`); the docstring of `std.collections.hash.map.HashMap.get` and the paragraph
"`HashMap::get` without hashing" above now cover it (`Hash for String` is `Hash for str`, byte
equality, `Borrow<str>` the same bytes). Its one Lean-only failure: the borrow of each compared key
is `String.as_bytes`, which fails for a Lean `String` of more than `Usize.max` bytes (size
convention, as M13/M14). F03 and F04 otherwise reach the reviewed `HashMap::get`/`is_empty` models
(the entries are assumed to hold distinct keys; hashing is not modelled, so the lookup is a walk
with `Eq` of `str` through `Borrow<str>` of `String`) and the `Option::as_ref` merge (decision JD2).
No completion target drops a `serde_json::Value` on its success path (F06 and F20 replace a
`CompletionContext` or a `String`; the `_meta` of F05, F06 and F13, F14 is moved or `None`).

Translation runs (2026-12-01, Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust
`nightly-2026-11-25`, scratch clone of the repository with this change and the lead-owned
changes): `scripts/aeneas-translate.sh` exit 0 (Charon settings applied: 1099 translated items,
none excluded, opaque items bodiless, 337 `start_from` patterns matched, 260 of 260
`Type::method` patterns naming their expected methods; "all 385 targets defined in Funs.lean; no
sorry"; `Funs.lean` sha256 `dc8be31aa47f0e964b86aa1eb6c6b8f1fba21f6b002aa74cd0f85469d837d897`
matching its new pin; the run with and the run without the FD tests of patch 02 byte-identical
(`Funs.lean`, `Types.lean`, the two `External` templates, `translation.json`)); every target
F01–F21 has exactly one `def` with a body in `Funs.lean`. Measured first on the copy with patches
01–14 with the 22 candidate start points: Charon exit 0, Aeneas exit 1 (only
`argument_names`, Issue 2), the 21 targets translated with real bodies, F07 and F12 through
`alloc.fmt.format` (Issue 1). With patch 15 and without `argument_names` the template declares
exactly one new external, `rmcp::model::prim::too_many_values_message`. `lake build --wfail Defs
Proofs Specs Rmcp RmcpExternal` exit 0 with the model; `scripts/lean-guard.sh` `sources`,
`build-log`, `axioms` and `aeneas-archive` exit 0 (0 trusted and 0 native-code axioms, kernel
replay of 13906 constants accepted).

Blob ids of `crates/rmcp/src/model.rs` (`git hash-object`, abbreviated): upstream `5a493d4`;
after patch 01 `315f83c`; after patches 01–14 `7b6483a` (patch 02 appends the S34 tests to `mod
tests` and the new module `completion_boundary_tests` after it; no other patch touches the file);
after patch 15 `1b6a8ce`.

Tests. No upstream library test (`mod tests` of `model.rs`) calls a completion target. The upstream
integration test `crates/rmcp/tests/test_completion.rs` (12 tests: serde round trips, the builders,
`new` with 100 and 101 values checked only by `is_ok`/`is_err`, `reference_type`) and
`tests/test_result_type_wire.rs` (`CompleteResult::default().result_type`) are not run by the
`--lib` command of `patched-tests.yml`; on the patch-01..15 copy, `cargo test --locked
--no-default-features --features <translated>,macros --test test_completion --test
test_result_type_wire`: 12 and 12 passed, 0 failed (2026-12-01). None checks the error message.
Patch 02 appends `completion_boundary_tests` with nine FD tests `f15_*` (expected values computed
from the upstream source, not from the Lean model). Recorded run (2026-12-01, toolchain
`nightly-2026-11-25` as in `patched-tests.yml`, overflow checks and debug assertions on, the
resolution checked by `scripts/aeneas-translate.sh --check-deps`): `cargo test --locked
--no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros
--lib`: 921 passed, 0 failed with patches 01–15 (912 before plus the nine FD tests); the FD tests
also pass on the copy with patches 01–14 (upstream completion code), 921 passed.

| Models (and target paths) | Exercised by |
|---|---|
| hunk F1, `prim::too_many_values_message` (F07, F12) | `f15_completion_info_new` (0 and 100 values accepted; 101, 1000 and 12345 give the exact message), `f15_completion_info_validate` (100 values `Ok(())` whatever `total`/`has_more`; 101 and 12345 the exact message). The tests reach `len` 101, 1000, 12345 with `max` 100 only: they must apply without patch 15, so they cannot call `prim` directly; other values (more digits, other `max`) rest on the cited `Display for usize` argument |
| F08, F09 (through F07; the `as u32` cast) | `f15_completion_info_with_all_values` (`total` 0, 3, 100; `has_more` `Some(false)`; 101 values the message), `f15_completion_info_with_pagination` (`total` as given, `None`, `u32::MAX`; `has_more` `Some(flag)`; 101 values the message) |
| F10, F11 (`Option::unwrap_or`) | `f15_completion_info_getters` |
| `HashMap::get`, `HashMap::is_empty`, `Option::as_ref` (F01–F04) | `f15_completion_context` (exact lookup: `"a"`, the empty value of `"b"`; not `"A"`, `"a "`, `""`, a missing name; no map; `has_arguments` false without a map and for the empty map) |
| F05, F06, F13, F14 (field selection, `ResultType::COMPLETE`) | `f15_complete_request_params`, `f15_complete_result` |
| F15–F21 (the caller's `Into<String>`, `From<&str>` and `String` identity) | `f15_references_and_argument_info` |

Mutation check (2026-12-01, scratch copy with patches 01–15, the same `cargo test` filtered to
`model::completion_boundary_tests`, 9 tests; each mutant alone, non-test code only): all 10
mutants killed (list in the header of `02-phase2-tests.patch`).

**Clippy.** `cargo clippy --locked --no-default-features --features <translated>,macros --lib`,
with the `dev` and the `test` profile, on the patch-01..14 copy and on the patch-01..15 copy
(2026-12-01, `nightly-2026-11-25`, aarch64-apple-darwin host): exit 0 on all four, 29 warnings
with `dev` and 51 with `test` on both copies, none in `model.rs`; `cargo clippy
--no-default-features --features request-state --lib -- -D warnings`: exit 0 on both copies.

**Linkage of the completion targets** (plan Section 19). F01–F12 and F14–F21 are start points in
the `Type::method` form, F13 the impl pattern `{impl core::default::Default for
rmcp::model::CompleteResult}::default`, each naming exactly one local function (QD2). F07–F09 and
F12 are dropped from the unmodified-source run (`patch15` set of
`scripts/check-original-linkage.sh`, `PATCH15_TARGETS`), with the opaque entry
`rmcp::model::prim`; no opaque SDK type, no new template allowance, no new std instance. Run
(2026-12-01, scratch clone with these changes and the lead-owned changes committed):
`scripts/check-original-linkage.sh` exit 0 (the unmodified-source run: 218 of 218
`Type::method` patterns, "all 276 targets defined", F07–F09 and F12 not translated; Funs.lean 368
blocks: 362 identical, 6 std trait instances equal up to committed-only fields; Types.lean 141,
the templates 64 and 15 identical (plus the one allowed SDK block); 2015 constants and 73
externals elaborated, 48 generated instances of committed-only types, 5 std trait instances).
Controls (`python3 -I scripts/linkage/controls.py <run> <controls-dir>`, 2026-12-01): 70 of 70
cases have their expected outcome (no new case: patch 15 adds no script rule).

## Subscription filter externals (translation patch 16, targets Z01–Z13)

Human decision ZD1, 2026-12-02 (hunks S1–S3 of `16-subscriptions.patch`, the models below and the ZD
tests of `02-phase2-tests.patch`); Z09 is a target under caller-code premises (ZD2, with the
`size_hint` condition of ZD5 and ZD5a and the iterator-specialisation-trait condition of ZD5b as
amended by ZD5c, below); the scope is Z01–Z13 (ZD3); measured 2026-12-02.
Targets of `crates/rmcp/src/model.rs`, section "SUBSCRIPTIONS" (Rust source order): Z01–Z05
`SubscriptionFilter::{new, builder, intersection, is_subset_of, supported_by}`; Z06–Z11
`SubscriptionFilterBuilder::{tools_list_changed, prompts_list_changed, resources_list_changed,
resource_subscriptions, resource_subscription, build}`; Z12, Z13
`SubscriptionsListenRequestParams::{new, with_meta}`. Z03, Z04 and Z09 translate through patch 16
(linkage `patch-16`; Z03 calls the new private helper `accepted_uris`, which is translated); the
other ten translate from the unmodified source (linkage `ORIGINAL`, certified by
`scripts/check-original-linkage.sh`). New in `Types.lean` are `SubscriptionFilter`,
`SubscriptionFilterBuilder`, `SubscriptionsListenRequestParams` and the closure types of Z03–Z05.
Not covered: the `RequestParamsMeta` impl of `SubscriptionsListenRequestParams` (`meta`, `meta_mut`;
decision ZD3), the `schemars` meta-schema function (feature not translated), the derived impls
(`Default` of `SubscriptionFilter` and `SubscriptionFilterBuilder` is reached by Z01, Z02 and
translated), and the rest of the section (`SubscriptionsListenResultMeta`,
`SubscriptionsListenResult`, `SubscriptionsAcknowledgedNotificationParams`; not in this cycle's
scope, decision ZD3).

The five new models are definitions in `formal/trusted/Rmcp/FunsExternal.lean` (section "`model.rs`
subscription filter API"), each with its source cited in its docstring; all exact. No new type
model, no `opaque` constant, no axiom; `axioms.lock` stays empty. The other functions the targets
reach have reviewed models or come from the Aeneas library: `bool::then_some`, `Option::as_ref`,
`Option::and_then`, `Option` equality, `Iterator::all` of `slice::Iter` (section "Elicitation schema
builders"), `IntoIterator` of `&[T]`, `slice::Iter::next`, `<[T]>::contains`, `Vec::is_empty`,
`Vec::new`, `Vec::push`, `Clone` of `Vec` and `String`, `bool::then`, `Option::is_some_and`,
`Option::map`, the `Default` of `Option` and `Vec`, and the caller's `Into<String>` and
`IntoIterator` instances (Z09, Z10). No model law is needed.

| Model | Source and argument |
|---|---|
| `core.option.Option.filter`: `none ↦ none`; `some x ↦` `some x` if the predicate (`call_once`) returns `true`, else `none` | `core/src/option.rs` lines 1576–1587 (`if let Some(x) = self { if predicate(&x) { return Some(x); } } None`) |
| `core.option.Option.is_none_or`: `none ↦ true`; `some x ↦ f x` | `option.rs` lines 708–713 |
| `core.option.OptionOption.flatten`: `some inner ↦ inner`, `none ↦ none` | `option.rs` lines 2941–2947 |
| `core.option.Option.Insts.CoreCloneClone.clone`: `some x ↦ some (clone x)` through the instance of `T`, `none ↦ none` | `option.rs` lines 2278–2283 |
| `core.option.Option.get_or_insert_default`: the payload or `T::default()`, with the backward function storing `some` of the final value | `option.rs` lines 1780–1785 (`self.get_or_insert_with(T::default)`) and 1807–1834; as the reviewed `get_or_insert_with` model (decision JD2) |

Hunks S1–S3 rely on: the loop of S1 visits the items of `requested` in order, tests the same
`contains` and pushes the same clones as `filter(..).cloned().collect()`; S2's `iter()` with `|&(a,
r)|` copies the same `Copy` pairs that `into_iter()` moved, `slice::Iter::all` stops at the same
first `false` as the default `all`, and `Option` does not override `PartialEq::ne`, so `a != b` is
`!(a == b)`; the loop of S3 calls `into_iter`, `next` and `into` of the caller's instances in the
order `map(..).collect()` did, but not all its calls: the original also calls `size_hint` of the
caller's iterator (through `Map::size_hint`, `core/src/iter/adapters/map.rs` lines 111–113) once
after the first item and whenever the vector is full, and reserves its lower bound plus one
(`alloc/src/vec/spec_from_iter_nested.rs` lines 24–31, `alloc/src/vec/mod.rs` lines 4341–4345,
rust-src of `nightly-2026-11-25`); the loop does not. Std `TrustedLen` iterators take
`spec_from_iter_nested.rs` lines 46–63 instead (`size_hint().1` before any `next`, then
`extend_trusted`, `mod.rs` lines 4361–4391, whose `for_each` is a `fold`); their `size_hint` is
exact. Std iterators (e.g. `vec::IntoIter<T0>`, `binary_heap::IntoIter<T0>` and std adapters over
them such as `Filter`, `Take`, `Skip`, `Enumerate`, `Zip`) reach `from_iter_in_place`
(`alloc/src/vec/in_place_collect.rs` lines 249–337, selected at lines 227–247) when the source item
type `T0` and `String` meet the layout condition of `in_place_collectible` (lines 168–190: the same
alignment and, for a one-to-one chain, `T0` at least as large as `String`). This path writes into
the source buffer and does not allocate from `size_hint` (which is not exact for `Filter`,
`core/src/iter/adapters/filter.rs` lines 118–121); it calls `try_fold` (`collect_in_place`, lines
375–386) or, for a std `TrustedRandomAccessNoCoerce` chain such as `vec::IntoIter<T0>` with `T0:
Copy` (`NonDrop`, `alloc/src/vec/into_iter.rs` lines 579–593), `__iterator_get_unchecked` for the
indices `0..len` (lines 389–413; `Map` applies the caller's `into` to each, `map.rs` lines 134–141).
On each of these paths the caller's `into` is called once per item, in order, so they agree with the
loop. An impl, written outside the standard library (possible on nightly, with `unsafe impl`), of an
unstable std iterator-specialisation trait (`TrustedLen`, `InPlaceIterable`, `TrustedRandomAccess`,
`TrustedRandomAccessNoCoerce`, `TrustedStep`) could pair an honest `size_hint` with a `fold`
yielding other items than `next`, which `extend_trusted` (through `for_each`, i.e. `fold`) would
collect, or a `size` and `__iterator_get_unchecked` disagreeing with `next`, which the in-place path
uses (`in_place_collect.rs` lines 389–413); it matters even when it is not on the caller's outer
type, since std adapters inherit these impls from the iterators they wrap: `Map` and `Take` inherit
`TrustedLen` (`map.rs` lines 194–199, `core/src/iter/adapters/take.rs` line 263), `Zip` inherits
`TrustedRandomAccessNoCoerce` and `InPlaceIterable` (`core/src/iter/adapters/zip.rs` lines 421–424
and 471), and `Range<A>` is `TrustedLen` for every `A: TrustedStep` (`core/src/iter/range.rs` line
1350; `TrustedStep` at `core/src/iter/traits/marker.rs` lines 116–118). A `TrustedLen` std iterator
with upper bound `None` (such as `repeat`) makes the original panic with "capacity overflow" before
any item (`spec_from_iter_nested.rs` lines 50–57) while the loop converts until memory runs out, and
a lower bound above the remaining items can make the original panic with "capacity overflow" where
the loop succeeds. A `size_hint` that never returns makes the original hang while the loop returns.
The results are equal when the caller's iterator is finite, no impl, written outside the standard
library, of an unstable std iterator-specialisation trait (`TrustedLen`, `InPlaceIterable`,
`TrustedRandomAccess`, `TrustedRandomAccessNoCoerce`, `TrustedStep`) applies to the caller's
iterator or anything it is built from (the std impls, e.g. of `vec::IntoIter`, `array::IntoIter`,
`Map`, `Take`, are allowed; ZD5c, amending ZD5b), and its `size_hint` returns, without side effect
or panic, a lower bound not exceeding the remaining items: this is part of Z09's caller-code premise
(decisions ZD2, ZD5, ZD5a, ZD5b, ZD5c, 2026-12-02); a finite length whose vector would exceed
`isize::MAX` bytes (e.g. `repeat_n("a", usize::MAX)`) makes both fail, at different points (the
original with "capacity overflow" before any item on the `TrustedLen` path, or after the first item
on the general path, `spec_from_iter_nested.rs` lines 24–30). S1 is not affected: the size hint it
reads is that of the std `Cloned<Filter<slice::Iter>>` (lower bound 0, no side effect). Under these
premises only the capacity of the built vectors may differ (not exposed by any target result).
Stated exceptions: the Z09 caller-code premise above (ZD2, ZD5, ZD5a, ZD5b, ZD5c).

Translation runs (2026-12-02, Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust
`nightly-2026-11-25`, scratch clone with this change and the lead-owned changes):
`scripts/aeneas-translate.sh` exit 0, twice, byte-identical (Charon settings applied: 1168
translated items, none excluded, opaque items bodiless, 350 `start_from` patterns matched, 273 of
273 `Type::method` patterns naming their expected methods; "all 398 targets defined in Funs.lean;
no sorry"; `Funs.lean` sha256 `e9b3d2c5d5e1e47d38e729bb00dd08b0295b23dfd93b8295007740ecad7b4220`
matching its new pin; the run without the ZD tests of patch 02 byte-identical); every target Z01–Z13
has exactly one `def` with a body in `Funs.lean`. Measured first on the copy with patches 01–15
with the 13 start points (no patch 16): Aeneas exit 2 (`aeneas-subscriptions.md`). With patch 16
the template declares exactly five new externals, the five `Option` functions above. `lake build
--wfail Defs Proofs Specs Rmcp RmcpExternal` exit 0 with the models; `scripts/lean-guard.sh`
`sources`, `build-log`, `axioms` and `aeneas-archive` exit 0 (0 trusted and 0 native-code axioms,
kernel replay of 14282 constants accepted).

Blob ids of `crates/rmcp/src/model.rs` (`git hash-object`, abbreviated): upstream `5a493d4`; after
patch 01 `315f83c`; after patches 01–14 `6802ec7` (patch 02 appends the S34 tests to `mod tests`
and the new modules `completion_boundary_tests` and `subscriptions_boundary_tests` after it); after
patch 15 `e597c1a`; after patch 16 `a1dba43`.

Tests. No upstream library test (`mod tests` of `model.rs`) calls a subscription target. Patch 02
appends `subscriptions_boundary_tests` with nine ZD tests `z16_*` (expected values computed from the
upstream source, not from the Lean models). Recorded run (2026-12-02, toolchain
`nightly-2026-11-25`, overflow checks and debug assertions on, the resolution checked by
`scripts/aeneas-translate.sh --check-deps`): `cargo test --locked --no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros
--lib`: 930 passed, 0 failed with patches 01–16 (921 before plus the nine ZD tests); the ZD tests
also pass on the copy with patches 01–15 (upstream subscription code), 930 passed.

| Models (and target paths) | Exercised by |
|---|---|
| hunk S1, `Option::filter` (Z03) | `z16_intersection` (kept URIs in self's order with duplicates; empty result and empty lists `None`; either side `None`) |
| hunk S2, `Option::is_none_or`, `slice::Iter::all` (Z04) | `z16_is_subset_of` (all nine flag pairs per flag; `None` and `Some(vec![])` self; `None` other) |
| `Option::flatten`, `Option` `Clone` (Z05) | `z16_supported_by` (`subscribe` `Some(true)` keeps self's list, `Some(vec![])` too; otherwise `None`) |
| hunk S3 (Z09; the caller's `IntoIterator`/`Into`) | `z16_resource_subscriptions` (order, duplicates, empty iterator `Some(vec![])`, replacement, a counting caller `From`) |
| `Option::get_or_insert_default`, `Vec::push` (Z10) | `z16_resource_subscription`, `z16_external_models` |
| Z01, Z02, Z06–Z08, Z11–Z13 (field selection) | `z16_new_builder_build`, `z16_builder_flags`, `z16_listen_params` |
| the five `Option` models directly | `z16_external_models` (including no closure call on `None`) |

Mutation check (2026-12-02, scratch copy with patches 01–16, the same `cargo test` filtered to
`model::subscriptions_boundary_tests`, 9 tests; each mutant alone, non-test code only): all 8
mutants killed (list in the header of `02-phase2-tests.patch`).

**Clippy.** `cargo clippy --locked --no-default-features --features <translated>,macros --lib`,
with the `dev` and the `test` profile, on the patch-01..15 copy and on the patch-01..16 copy
(2026-12-02, `nightly-2026-11-25`, aarch64-apple-darwin host): exit 0 on all four, 28 warnings with
`dev` and 50 with `test` on both copies, none in `model.rs`; `cargo clippy --no-default-features
--features request-state --lib -- -D warnings`: exit 0 on both copies (without the
`#[allow(clippy::nonminimal_bool)]` of S2 it would report `!(a == b)`; a `.map(|uri| uri.clone())`
form of S1, not adopted, fails it with `clippy::map_clone`).

**Linkage of the subscription targets** (plan Section 19). Z01–Z13 are start points in the
`Type::method` form, each naming exactly one local function. Z03, Z04 and Z09 are dropped from the
unmodified-source run (`patch16` set of `scripts/check-original-linkage.sh`, `PATCH16_TARGETS`); no
opaque entry, no opaque SDK type, no new template allowance, no new committed-only std instance
(`Funs.lean` gains `alloc.vec.Vec.Insts.CoreDefaultDefault`, reached by the ORIGINAL Z10 and
identical on both sides; the `Clone` instance block of `String` is now on the unmodified side too).
Run (2026-12-02, scratch clone with these changes and the lead-owned changes committed):
`scripts/check-original-linkage.sh` exit 0 (the unmodified-source run: 228 of 228 `Type::method`
patterns, "all 286 targets defined", Z03, Z04 and Z09 not translated; Funs.lean 392 blocks: 386
identical, 6 std trait instances equal up to committed-only fields; Types.lean 149, the templates 68
and 15 identical (plus the one allowed SDK block); 2078 constants and 77 externals elaborated, 48
generated instances of committed-only types, 5 std trait instances). Controls (`python3 -I
scripts/linkage/controls.py <run> <controls-dir>`, 2026-12-02): with the unchanged script 69 of 70
cases, the failing one "b committed-only instance field naming another function" (the `Clone`
instance of `String` is no longer committed-only: the ORIGINAL Z05 passes it to the `Clone` of
`Vec`); with the case rebuilt (lead decision ZD4, 2026-12-02: both sides drop the instance from the
Z05 block, the unmodified side drops the instance block, and a positive twin case) 71 of 71.

## Initialization and discovery externals (translation patch 17, targets I01–I35)

Adopted by human decision ID1, 2026-12-02 (hunks K1, D1 and D2 of `17-initialization.patch`, the
models below and the ID tests of `02-phase2-tests.patch`, scope I01–I35), with the linkage rule of
human decision ID2 (below) and the separate opaque decoder of human decision ID3 (both 2026-12-02);
measured 2026-12-02. Targets of `crates/rmcp/src/model.rs` (Rust source order): I01
`Default for ProtocolVersion`, I02–I04 `ProtocolVersion::{as_str, has_initialize, known_up_to}`;
I05, I06 `InitializeRequestParams::{new, with_protocol_version}`; I07–I10 `InitializeResult::{new,
with_instructions, with_server_info, with_protocol_version}`; I11–I13 `ServerPeerInfo::{new,
with_server_info, with_instructions}`, I14 `From<InitializeResult> for ServerPeerInfo`; I15–I21
`DiscoverResult::{new, server_info, set_server_info, with_server_info, from_server_info,
with_ttl_ms, with_cache_scope}`; I22 `ServerPeerInfo::from_discover_result`; I23, I24 `Default for
InitializeResult` and `for InitializeRequestParams`; I25–I28 `Icon::{new, with_mime_type,
with_sizes, with_theme}`; I29 `Default for Implementation`, I30–I35 `Implementation::{new,
from_build_env, with_title, with_description, with_icons, with_website_url}`. I04, I16–I19 and I22
translate through patch 17 (linkage `patch-17`; I04 calls the new private helpers
`count_known_up_to` and `known_at_most`, I16 and I22 the private `server_info_from_meta`, I17–I19
the private `set_server_info_on_meta`, all translated); the other 29 translate from the unmodified
source (linkage `ORIGINAL`, certified by `scripts/check-original-linkage.sh`). I02 `as_str` and the
`ProtocolVersion` constants were already translated (reached by the `meta.rs` targets). I31
`from_build_env` translates with the `env!` values of the translated build as literals,
`"rmcp"` (`CARGO_CRATE_NAME`) and `"3.10.0"` (`CARGO_PKG_VERSION`, the workspace version at
`7caec76`); no opaque constant is needed, and a version bump changes the translation. Not covered
(not targets, human decision ID4, 2026-12-02): the `RequestParamsMeta` impl of
`InitializeRequestParams` (`meta`, `meta_mut`; as FD3), the `Display`, serde and `schemars` impls
of these types, the derived impls, and the then non-targets that share the patched helpers
(`SubscriptionsListenResultMeta::{server_info, set_server_info}`; targets RP26, RP27 since the
request/notification parameter cycle, linkage `patch-17`, lead decision RPD4, 2026-12-04).

The two new models are definitions in `formal/trusted/Rmcp/FunsExternal.lean` (section "`model.rs`
initialization and discovery API"), each with its source cited in its docstring; one new `opaque`
constant (`ExtModel.decodeImplementationOwned`), no new type model, no axiom; `axioms.lock` stays
empty. The other functions the targets reach have reviewed models or come from the Aeneas library
(listed in the section docstring). No model law is needed.

| Model | Source and argument |
|---|---|
| `model.prim.implementation_from_value`: `ok (ExtModel.decodeImplementationOwned value)` | the original `serde_json::from_value(value.clone()).ok()` (hunk D1); `serde_json 1.0.158` `value/mod.rs` lines 1064–1069 (`T::deserialize(value)` on the owned `Value`), `value/de.rs` line 282 onward (`impl Deserializer for Value`); the derived `Deserialize` of `Implementation`, `Icon`, `IconTheme` at `7caec76`. A new opaque outcome, not `decodeImplementation` of patch 09 (the `&Value` deserializer, `value/de.rs` line 817 onward: different code, e.g. `deserialize_ignored_any` drops the owned value, lines 505–511, and only visits the borrowed one, lines 1032–1037); their agreement is tested, not assumed (decision ID3) |
| `model.prim.implementation_to_value`: `ok (ExtModel.encodeImplementation server_info)` | the original `serde_json::to_value(server_info).expect(..)` (hunk D2), the same expression on the same type as `meta::prim::encode_implementation` of patch 09 (reviewed, decision YD1); `to_value` (`value/mod.rs` lines 1022–1027) is `Ok` for `Implementation` (string keys only), so the `expect` never panics |

Stated exception (to be added to `formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external
models"): a stack overflow on a deeply nested value under the server-information key, in the clone
that `implementation_from_value` makes, in decoding that clone, or when it or a value replaced by
`Map::insert` is dropped (`serde_json::Value` has a derived recursive `Clone`, `value/mod.rs` line
115, and no iterative `Drop`), is not modelled (it aborts the process). What the opaque outcomes
satisfy (e.g. `decodeImplementationOwned (encodeImplementation x) = some x`) enters a statement
only as an explicit premise (review rule "serde outcomes").

Hunks K1, D1 and D2 rely on: K1's `known_at_most(i, max)` is `false` past the end of
`KNOWN_VERSIONS` and otherwise the predicate of the `take_while` closure on the i-th version (the
`PartialOrd::le` of `&str`), so the loop of `count_known_up_to` counts the prefix `take_while(..)
.count()` counted, evaluating the predicate on the same versions in the same order and stopping at
the same first `false`; `max.as_str()` (`Cow`'s `Deref`, no side effect) is evaluated once instead
of once per item; the slice expression is unchanged. D1 and D2 evaluate the original expressions
with the same arguments at the same points (D1 only when the key is present, inside `and_then`; D2
before `Map::insert`, with the same `expect` message).

Translation runs (2026-12-02, Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust
`nightly-2026-11-25`, scratch clone with this change and the lead-owned changes):
`scripts/aeneas-translate.sh` exit 0, twice, byte-identical (Charon settings applied: 1228
translated items, none excluded, opaque items bodiless, 385 `start_from` patterns matched, 303 of
303 `Type::method` patterns naming their expected methods; "all 433 targets defined in Funs.lean;
no sorry"; `Funs.lean` sha256 `55012ab0006069c6c8acc2ce348ecbeb36a1e7f58a2f8b17b929f4bc83a44cf2`, the
new pin, whose `initialize` line moves to 10603; the run without the ID tests of patch 02
byte-identical); every target I01–I35 has exactly one `def` with a body in `Funs.lean`. Measured
first on the copy with patches 01–16 with the 35 start points (no patch 17): Aeneas exit 2
(`aeneas-initialization.md`). With patch 17 the template declares exactly two new externals, the
two `prim` functions above. `lake build --wfail Defs Proofs Specs Rmcp RmcpExternal` exit 0 with
the models; `scripts/lean-guard.sh` `sources`, `build-log`, `axioms` and `aeneas-archive` exit 0 (0
trusted and 0 native-code axioms, kernel replay of 14612 constants accepted).

Blob ids of `crates/rmcp/src/model.rs` (`git hash-object`, abbreviated): upstream `5a493d4`; after
patch 01 `315f83c`; after patches 01–14 `b15e6e0` (patch 02 appends the S34 tests to `mod tests`
and the new modules `completion_boundary_tests`, `subscriptions_boundary_tests` and
`initialization_boundary_tests` after it); after patch 15 `56a381a`; after patch 16 `10646a4`;
after patch 17 `dca556f`; the header and `index` line of patch 17 name `10646a4` and `dca556f`.

Tests. The upstream library tests of `model.rs` (`mod tests`) cover `has_initialize` and
`known_up_to` (`latest_with_initialize_is_the_newest_known_version_that_has_one`,
`has_initialize_splits_known_versions_at_no_initialize` and four `known_up_to_*` tests), and the
client tests of `service/client.rs` build `DiscoverResult::new` values. Patch 02 appends
`initialization_boundary_tests` with ten ID tests `i17_*` (expected values computed from the
upstream source, not from the Lean models; they use only the upstream API). Recorded run
(2026-12-02, toolchain `nightly-2026-11-25`, overflow checks and debug assertions on, the resolution
checked by `scripts/aeneas-translate.sh --check-deps`): `cargo test --locked --no-default-features
--features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros
--lib`: 940 passed, 0 failed with patches 01–17 (930 before plus the ten ID tests); the ID tests
also pass on the copy with patches 01–16 (upstream initialization code), 940 passed.

| Models (and target paths) | Exercised by |
|---|---|
| hunk K1 (I04) | `i17_known_up_to` (every known ceiling, empty, below, between, above, `"9"`, `"10000-01-01"`, the non-ASCII `"2025-06-18é"`, an owned `Cow`), the upstream `known_up_to_*` tests |
| `has_initialize`, `as_str`, `Default` (I01–I03) | `i17_protocol_version` (also the non-ASCII `"é"` and `"２０２５"`), the two upstream `has_initialize` tests |
| hunks D1, D2, `implementation_from_value`, `implementation_to_value` (I16–I19, I22) | `i17_discover_result_server_info` (absent meta, absent key, invalid encodings, unknown fields; the exact JSON written; other keys kept; replacement; `from_server_info`, `from_discover_result`) |
| the two `prim` expressions directly, and the agreement of the owned and the borrowed decoder (ID3) | `i17_external_models` (eleven values) |
| I05–I15, I20, I21, I23–I35 (field selection) | `i17_initialize_request_params`, `i17_initialize_result`, `i17_server_peer_info`, `i17_discover_result_builders`, `i17_icon_builders`, `i17_implementation_builders` |

Mutation check (2026-12-02, scratch copy with patches 01–17, the same `cargo test` filtered to
`model::initialization_boundary_tests`, 10 tests; each mutant alone, non-test code only): all 10
mutants killed (list in the header of `02-phase2-tests.patch`).

**Clippy.** `cargo clippy --locked --no-default-features --features <translated>,macros --lib`,
with the `dev` and the `test` profile (`--profile test`), on the patch-01..16 and the patch-01..17
copy (2026-12-02, `nightly-2026-11-25`, aarch64-apple-darwin host): exit 0 on all four, 28
warnings with `dev` and 50 with `test` on both copies, none in `model.rs`; `cargo clippy
--no-default-features --features request-state --lib -- -D warnings`: exit 0 on both copies
(without the `#[allow(clippy::redundant_closure)]` of D1 it reports the closure; the function-item
form fails in Aeneas, reproducer `initialization-5`).

**Linkage of the initialization targets** (plan Section 19). I01–I35 are start points, 30 in the
`Type::method` form and five impl patterns (I01, I14, I23, I24, I29), each naming exactly one local
function. I04, I16–I19 and I22 are dropped from the unmodified-source run (`patch17` set of
`scripts/check-original-linkage.sh`, `PATCH17_TARGETS`); no new opaque entry (patch 17 extends the
module `prim` of patch 15, whose opaque entry `rmcp::model::prim` the check already drops), no
opaque SDK type, no new template allowance. One new committed-only block that an ORIGINAL block
names: the derived `Default` instance of `MetaObject`
(`model.meta.MetaObject.Insts.CoreDefaultDefault`, reached by I17 through
`Option::get_or_insert_default`), whose one field is
`default := model.meta.MetaObject.Insts.CoreDefaultDefault.default`, the function the ORIGINAL
`Default` of `RequestMetaObject` and `NotificationMetaObject` (Y targets) call; the step-4 text
pre-check refused it as a possible name shadow ("may resolve to the committed-only declaration"), as
it accepted the same form only for standard-library instances. With the rule of human decision ID2,
2026-12-02 (a committed-only SDK trait instance in the exact Aeneas layout, docstring then
`@[reducible]` as the only line before `def` (review finding IT1), the docstring closed only at the
end of its last line and opening no nested `/-` (review finding K10), source in `crates/rmcp/src/`,
every field `f := P.f`, is accepted for the identifier `P.f`; step 5 still compares the elaborated
environments): `scripts/check-original-linkage.sh` exit 0 (2026-12-02, rerun after the K10 fix,
scratch clone with these changes and the lead-owned changes committed; the unmodified-source run:
252 of 252 `Type::method` patterns, "all 315 targets defined", I04, I16–I19 and I22 not translated;
Funs.lean 426 blocks: 420 identical, 6 std trait instances equal up to committed-only fields;
Types.lean 151, the templates 69 and 15 identical (plus the one allowed SDK block); 2139 constants
and 78 externals elaborated, 48 generated instances of committed-only types, 5 std trait instances).
Controls (`python3 -I scripts/linkage/controls.py <run> <controls-dir>`, 2026-12-02): 79 of 79 cases
(71 before; with the unchanged script the two MR1 cases "b comment moved across a token boundary"
and "b comment kept at its token boundary" lose their anchor, because the ORIGINAL I03
`has_initialize` adds `lt` to the `PartialOrd` instances and makes that of `String` `impl_def` on
both sides; they are rebuilt on the `Ord` instance of `String`, and five negative cases of the ID2
rule are added, human decision ID2, 2026-12-02; the fifth, "b SDK instance with a stacked attribute
line", `@[instance]` above `@[reducible]`, passed the step-4 pre-check before the IT1 fix; three
more after review K10, an attribute line ending in `-/` after the docstring, a `-/` inside the last
docstring line and a nested `/-` in the docstring, each refused by exactly one clause of the rule
and accepted with that clause removed, checked by rerunning the controls on the edited script).

## Sampling API externals (translation patch 18, targets O01–O45)

Adopted by human decision OD1, 2026-12-03 (hunks E1, V1, V2, R1, R2, R3 of `18-sampling.patch`,
R1's nightly-only patched copy accepted, the OD tests of `02-phase2-tests.patch`, scope O01–O45),
with the models of human decision OD2, the linkage environment of OD3, the non-targets of OD4, the
f32 setters of OD5, the impl patterns of OD6 and the `index` lines of OD7 (all 2026-12-03);
measured 2026-12-03. Targets of `crates/rmcp/src/model.rs` (Rust source order,
upstream lines 2894–3490 and 4499–4532): O01–O03 `ToolChoice::{auto, required, none}`; O04
`Default for SamplingContent<T>`; O05 `SamplingContent::iter`; O06–O08
`SamplingMessageContentBlock::{as_text, as_tool_use, as_tool_result}`; O09, O10 `From<T>`,
`From<Vec<T>>` for `SamplingContent<T>`; O11–O13 `SamplingMessageContentBlock::{text, tool_use,
tool_result}`; O14–O19 `SamplingMessage::{new, new_multiple, user_text, assistant_text,
user_tool_result, assistant_tool_use}`; O20–O22 `From<TextContent>`, `From<String>`, `From<&str>`
for `SamplingMessageContentBlock`; O23, O24 `TryFrom<ContentBlock>` for
`SamplingMessageContentBlock` and for `SamplingContent<SamplingMessageContentBlock>`; O25–O34
`CreateMessageRequestParams::{new, with_model_preferences, with_system_prompt,
with_include_context, with_temperature, with_stop_sequences, with_metadata, with_tools,
with_tool_choice, validate}` (O34 with the private `validate_tool_use_result_balance`); O35–O39
`ModelPreferences::{new, with_hints, with_cost_priority, with_speed_priority,
with_intelligence_priority}`, O40 `Default for ModelPreferences`, O41 `ModelHint::new`; O42–O45
`CreateMessageResult::{new, with_stop_reason, with_model, validate}`. O05, O34 and O42–O45
translate through patch 18 (linkage `patch-18`); the other 39 from the unmodified source (linkage
`ORIGINAL`, checked by `scripts/check-original-linkage.sh` with the harness change below). The f32
setters O29, O37–O39 only store their argument in an `Option` field: `F32` stays the abstract type
of decision XD3 (no float operation is translated or modelled). Not covered:
`SamplingContent::{into_vec, is_empty, len, first}` (M09–M12, verified earlier), the
`RequestParamsMeta` impl of `CreateMessageRequestParams` (as FD3), the serde and schemars impls and
the derived impls.

The three new models are in `formal/trusted/Rmcp/FunsExternal.lean` (section "`model.rs` sampling
API"), each with its `rust-src` citation; one new `opaque` constant
(`ExtModel.nonAsciiDebugEscaped`, the Unicode classes of `char::escape_debug_ext` for every
non-ASCII code point, `U+FF9E` and `U+FF9F` included, human decision OD2a, 2026-12-03: the pinned
nightly writes these two verbatim, Rust 1.96, which upstream `7caec76` pins, escapes them), no new
type model, no axiom.

| Model | Source and argument |
|---|---|
| `alloc.vec.Vec.retain`: the closure on each element in order (`ExtModel.retainDecisions`), the kept elements in order (`ExtModel.keptElements`) | `alloc/src/vec/mod.rs` lines 2411–2416 (`retain` is `retain_mut`), 2437 ff. (`retain_mut`: each element once, in order, in its two loops, lines 2500–2512 and 2520–2538, `set_len` at line 2543 and the guard forgotten at line 2544; the SVE path needs `aarch64`+`sve` and 1/2/4/8-byte elements) |
| `model.prim.unmatched_tool_result_message`: the literal with the id inserted verbatim | hunk V2, the original `format!` with `Display` of `str` (`f.pad(self)`, `core/src/fmt/mod.rs` 2965–2969; `Formatter::pad` fast path without width or precision, 1977–1981; `Display for String` is the `str` one, `alloc/src/string.rs` 2833–2838) |
| `model.prim.unbalanced_tool_use_message`: the literal with `ExtModel.stringsDebug` of the ids | hunk V2, the original `format!` with `{:?}` of `Vec<String>`: `alloc/src/vec/mod.rs` 4622–4626, `core/src/fmt/mod.rs` 3127–3131 and 2917–2962, `core/src/fmt/builders.rs` 530–550, 808–811, 985, `core/src/char/methods.rs` 479–509, `EscapeDebug::unicode` `core/src/char/mod.rs` 324 → `EscapeIterInner::unicode` `core/src/escape.rs` 224 → `escape_unicode` `escape.rs` 137–159, `HEX_DIGITS` 9; exact for ASCII (the same on Rust 1.96 and the pinned nightly), over `ExtModel.nonAsciiDebugEscaped` for every other code point, U+FF9E and U+FF9F included (OD2a) |

Stated exceptions: the drop of an element `retain` removes is not modelled (as every drop); the
Unicode classes of `char::escape_debug_ext` above U+007F, U+FF9E and U+FF9F included, are the
opaque `ExtModel.nonAsciiDebugEscaped` (OD2a; the ASCII cases are exact and the same on Rust 1.96
and the pinned nightly); both messages use `ExtModel.growString` (size convention).

Translation runs (2026-12-03, Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust
`nightly-2026-11-25`, scratch clone with this change and the lead-owned changes):
`scripts/aeneas-translate.sh` exit 0, twice, byte-identical (1318 translated items, 427
`start_from` patterns matched, 339 of 339 `Type::method` patterns, 47 `_` globs; every target with
a `def` and a body, no `sorry`; `Funs.lean` sha256
`d11cf672a3865e4e0624e6da7b59ae485161acc5612749e7e6b35269c6933874`, its `initialize` line now
11660; the run without the OD tests of patch 02 byte-identical). The template declares exactly
three new externals, the three models above. `lake build --wfail Defs Proofs Specs Rmcp
RmcpExternal` exit 0; `scripts/lean-guard.sh` `sources`, `build-log`, `axioms` (0 trusted, 0
native-code axioms, kernel replay accepted) and `aeneas-archive` exit 0.

Blob ids of `crates/rmcp/src/model.rs` with the OD tests in patch 02: after patch 01 `315f83c`;
after patches 01–14 `2d973b9`; after patch 15 `9e9fe9d`; after patch 16 `e35833e`; after patch 17
`726c8d2`; after patch 18 `d40c1ed` (named by the `index` line of patch 18). `lib.rs`: `3be6616`
upstream, `633969c` after patch 18.

Tests. Upstream covers `validate` only in the integration tests `tests/test_sampling.rs` (not run
by `--lib`; 36 passed with and without patch 18, `cargo test --test test_sampling`). Patch 02 adds
`sampling_boundary_tests` with twelve OD tests `o18_*` (expected values from the upstream source and
`rust-src`, not from the Lean models; upstream API only). Recorded run (2026-12-03,
`RUSTUP_TOOLCHAIN=nightly-2026-11-25`, the resolution of `--check-deps`): `cargo test --locked
--no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros
--lib`: 952 passed, 0 failed with patches 01–18 and with patches 01–17 (940 before plus the twelve
OD tests). Patch 18 needs a nightly toolchain (hunk R1, `#![feature(register_tool)]`): on the
work copy's `rust-toolchain.toml` channel 1.96 the patched copy fails with E0554.

| Models (and target paths) | Exercised by |
|---|---|
| hunk E1 (O05), O04, O09, O10 | `o18_sampling_content` (pointer equality with the stored items) |
| hunks V1, V2 (O34), `Vec::retain`, both `prim` messages | `o18_validate_roles_and_mixing`, `o18_validate_balance`, `o18_external_models_debug` (no character whose escaping differs between Rust 1.96 and the pinned nightly, OD2a; also passes with `cargo +1.96`), `o18_external_models_retain`, `o18_review_unpinned` (repeated ids pending once per use; a tool result after or around other content; kills mutants M1, M2, M7 of review round 1) |
| hunks R1–R3 (O42–O45) | `o18_create_message_result` |
| field selection and literals of O01–O03, O06–O33, O35–O41 | `o18_tool_choice`, `o18_content_block_builders`, `o18_sampling_message_builders`, `o18_try_from_content_block`, `o18_request_params_builders` |

**Clippy.** `--lib` with the `dev` and `test` profiles: the same warnings on the patch-01..17 and
patch-01..18 copies (none new; `vec_init_then_push` on E1 and `nonminimal_bool` on V1, V2, R3 are
allowed narrowly); `--features request-state --lib -- -D warnings` exit 0 on both.

**Linkage.** O01–O45 are reached by 42 start points (36 `Type::method` patterns, six impl
patterns: O04, O09/O10, O20–O22, O23, O24, O40; three of them spell the type arguments of the
generic `SamplingContent`, O04 and O09/O10 `SamplingContent<T>` and O24
`SamplingContent<rmcp::model::SamplingMessageContentBlock>`, as Charon accepts and the settings
check compares, human decision OD6; two in IMPL_MULTI). O05, O34, O42–O45 are dropped from the unmodified-source run
(`patch18`, `PATCH18_TARGETS`). `scripts/check-original-linkage.sh` exit 0 (2026-12-03, a
throwaway committed copy; unmodified-source run 282 of 282 `Type::method` patterns, "all 354
targets defined", Funs.lean 466 blocks: 460 identical and 6 std trait instances equal up to
committed-only fields; Types.lean 159, templates 69 and 15 identical; 2304 constants and 80
externals elaborated) only with the change of `scripts/linkage/make_env.py` of human decision OD3 (2026-12-03: the
environment lakefile sets `autoImplicit = false` and the environments declare `opaque F32 : Type`
and `opaque F64 : Type`):
without it both environments of step 5 fail to build, because the template externals declare no
`F32` and the environment lakefile does not set `autoImplicit = false`, so `F32` is bound as an
implicit variable per declaration (the f32 setters then mismatch, and `TextContent` and
`SamplingMessageContentBlock` land in `Type 1`). Controls (`scripts/linkage/controls.py`): 81 of 81
(79 before, plus the two group-F cases of decision OD3: F32 swapped for F64 in
`ModelPreferences.cost_priority` and its setter fails step 5; an undeclared type name in that field
fails to build).

## Tool-call API externals (translation patch 19, targets D01–D11)

Adopted by human decision DD1, 2026-12-04 (hunks H1 and T1 of `19-toolcall.patch`, the DD tests of
`02-phase2-tests.patch`, scope D01–D11), with the models of human decision DD2, the non-targets of
DD3 and DD4 and the `index` lines of lead decision DD5 (all 2026-12-04); measured 2026-12-04.
Targets of `crates/rmcp/src/model.rs` (Rust source order, upstream lines 4227–4460): D01 `Default
for CallToolResult` (line 4227); D02–D07 `CallToolResult::{success, error, structured,
structured_error, with_meta, into_typed}` (lines 4241, 4299, 4322, 4349, 4360, 4371); D08–D11
`CallToolRequestParams::{new, with_arguments, with_input_responses, with_request_state}` (lines
4434, 4445, 4451, 4457). D04, D05 and D07 translate through patch 19 (linkage `patch-19`); the other
eight from the unmodified source (linkage `ORIGINAL`, checked by
`scripts/check-original-linkage.sh`). Not covered (human decisions DD3, DD4): the custom
`Deserialize` of `CallToolResult` and `deserialize_present_value` (lines 4124–4129, 4177–4225;
Charon stops on the derived `Deserialize` of `ContentBlock` reached through its `Helper`), the
`RequestParamsMeta` impl of `CallToolRequestParams` (lines 4463–4470, as FD3), the derived `Default`
of `CallToolRequestParams` and the serde, schemars and derived impls.

The four new models are in `formal/trusted/Rmcp/FunsExternal.lean` (section "`model.rs` tool-call
API"), each with its source citation; three new `opaque` constants (`ExtModel.f64JsonText`, the text
of a float, as `F64` is abstract, decision XD3, whose type carries the bound
`ExtModel.f64JsonTextMaxBytes = 24` on its UTF-8 length, human decision DD2a, so that the size
premise of `structured` can be discharged for values holding floats; `ExtModel.serdeJsonFromValue`
and `ExtModel.serdeJsonFromStr`, the outcomes of the two generic decoders, as
`ExtModel.serdeJsonFromSlice`), no new type model, no axiom.

| Model | Source and argument |
|---|---|
| `model.prim.value_to_string`: `ExtModel.growString (ExtModel.jsonText value)`, the compact JSON text (`null`, `true`/`false`, integers in decimal, strings escaped by `ExtModel.jsonEscapeChar`, `[a,b]`, `{"k":v}` in the map's key order, no whitespace; a float by the opaque `ExtModel.f64JsonText`, at most 24 bytes (DD2a: `zmij 1.0.23` `src/lib.rs` lines 125, 320, 1509–1702, 1764–1771, the version the translated configuration resolves)) | hunk H1, the original `value.to_string()`: `alloc/src/string.rs` 3013–3018, 3026–3039 (`ToString` via `Display` with a default `Formatter`); `serde_json 1.0.158` `value/mod.rs` 222–283 (`Display`: `to_writer` unless `{:#}`), `value/ser.rs` 11–35 (`Serialize for Value`), `number.rs` 378–389, `ser.rs` 169–180, 284–370, 482–680, 1544–1561, 1600–1608, 1655–1663, 1716–1723, 1735–1801, 1822–1918, 2069–2166 (compact formatter, `format_escaped_str`, `ESCAPE`, `write_char_escape` with `HEX_DIGITS` lower case), `map.rs` 1055–1063 (iteration of the `BTreeMap`; no `preserve_order` in the translated or the test configuration, `cargo tree -e features -i serde_json`: `alloc`, `arbitrary_precision` (dev only), `default`, `std`) |
| `model.prim.null_value`: `ok Value.Null` | hunk T1, the original `serde_json::Value::Null` |
| `serde_json.value.from_value`: `ok (ExtModel.serdeJsonFromValue inst value)` | `value/mod.rs` 1064–1069 (`T::deserialize(value)`) |
| `serde_json.de.from_str`: `ok (ExtModel.serdeJsonFromStr inst s.val)` | `de.rs` 2830–2835 (`from_trait(StrRead::new(s))`), 2628–2639 |

Stated exceptions: the stack overflow on a deeply nested value in the serializer, the
deserializers, a clone or a drop is not modelled; a panicking, non-terminating, non-deterministic or
side-effecting `Deserialize` impl of the caller's type is not modelled; a float's text is opaque;
`value_to_string` uses `ExtModel.growString` (size convention). Review rule (as
`serdeJsonFromSlice`): no statement relates two decoder outcomes.

Translation runs (2026-12-04, Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust
`nightly-2026-11-25`, scratch clone with this change and the lead-owned changes):
`scripts/aeneas-translate.sh` exit 0 (1334 translated items, 438 `start_from` patterns matched,
349 of 349 `Type::method` patterns, 47 `_` globs; "all 490 targets defined in Funs.lean; no sorry";
`Funs.lean` sha256 `31568758a945e5beb6359d243b52145deb2c3f8187e461d392fb0650ef55fc11`, its
`initialize` line now 11839; the run without the DD tests of patch 02 byte-identical). The template
declares exactly four new externals, the four models above. `lake build --wfail Defs Proofs Specs
Rmcp RmcpExternal` exit 0; `scripts/lean-guard.sh` `sources`, `build-log`, `axioms` (0 trusted, 0
native-code axioms, kernel replay of 16036 constants accepted) and `aeneas-archive` exit 0.
Concrete values of the exact model reduce in the kernel (`decide +kernel`), e.g. `jsonText` of
`{"a":1,"b":"x\"\n\u0001"}` and of `[null,true]` (scratch check, not committed).

Blob ids of `crates/rmcp/src/model.rs` with the DD tests in patch 02: after patch 01 `315f83c`;
after patches 01–02 `344b68d`; after patches 01–18 `6f52322`; after patch 19 `d197aa7` (the
`index` line of patch 19). The `index` lines of patches 15–18 name the blobs before the DD tests
(lead decision DD5, as OD7).

Tests. Upstream covers `structured` and `into_typed` only in the integration tests
`tests/test_structured_output.rs` (12) and `tests/test_result_type_wire.rs` (21), not run by
`--lib`; both pass with and without patch 19. Patch 02 adds `toolcall_boundary_tests` with six DD
tests `d19_*` (expected values from the upstream source and `serde_json 1.0.154`, not from the
Lean models; upstream API only). Recorded run (2026-12-04, `RUSTUP_TOOLCHAIN=nightly-2026-11-25`,
the resolution of `--check-deps`): `cargo test --locked --no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros
--lib`: 958 passed, 0 failed with patches 01–19 and with patches 01–18 (952 before plus the six
DD tests). Mutation check: 9 mutants of the non-test code, all killed (listed in the patch 02
header).

| Models (and target paths) | Exercised by |
|---|---|
| hunk H1 (D04, D05), `model.prim.value_to_string` | `d19_structured`, `d19_external_models_json_text` (fifteen values: integers at the `u64`/`i64` bounds, every escape class, every ASCII character, non-ASCII verbatim, keys out of byte order; no float, its text is opaque; the integer texts are the same with `arbitrary_precision`, which the dev-dependencies enable) |
| hunk T1 (D07), `model.prim.null_value`, `from_value`, `from_str` | `d19_into_typed` (the three cases and their order; the first block's text reaches `from_str` untrimmed, `"  x"` and `"\u{a0}5"` errors as upstream, tool-call translation review R1a-1; a non-JSON first text never followed by a later block, tool-call spec review R1a-7; errors compared with the direct `serde_json` calls) |
| field selection of D01–D03, D06, D08–D11 | `d19_call_tool_result_constructors`, `d19_call_tool_request_params` |
| the bound `ExtModel.f64JsonTextMaxBytes` of `ExtModel.f64JsonText` (DD2a) | `d19_float_text_bound` (eight extreme floats with their exact texts, three of them 24 bytes; NaN and the infinities `null`; 1023500 values, every exponent with 250 xorshift mantissas and both signs, each at most 24 bytes, the longest exactly 24) |

**Also run without `arbitrary_precision`** (tool-call translation review R1b-1, 2026-12-04). The
rmcp dev-dependencies enable `serde_json/arbitrary_precision`, under which a `Number` is a decimal
string, so the DD tests never run the integer path of the translated configuration (`N::PosInt` and
`N::NegInt` through `serialize_u64` and `serialize_i64`, `number.rs` lines 378–389). The fifteen
`d19_json_vectors`, every ASCII character in a string (the escape rule of
`d19_external_models_json_text`) and the integers `u64::MAX`, `i64::MIN`, `i64::MAX`, `-1`, `0`
(each checked `is_u64` or `is_i64`) were run in a separate binary crate with `serde_json =
"=1.0.154"` and default features only (`cargo tree -e features -i serde_json`: `default`, `std`; no
`arbitrary_precision`, no `preserve_order`), `RUSTUP_TOOLCHAIN=nightly-2026-11-25 cargo run`: 148
checks passed, exit 0 (scratch crate, not committed; its `main.rs` copies the vectors of the DD
tests verbatim). Likewise `d19_float_text_bound` (human decision DD2a), copied verbatim into a
second scratch crate with the same dependency (`zmij 1.0.23` resolved, as in the translated
configuration): `RUSTUP_TOOLCHAIN=nightly-2026-11-25 cargo run` exit 0, the test passed.

**Clippy.** `--lib --tests` with the pinned nightly: the same 79 warning and error lines on the
patch-01..18 and patch-01..19 copies, none in `model.rs` (the nested `if let` form of T1 warned
`collapsible_if`; the let chain does not); `--features request-state --lib -- -D warnings` exit 0
on both.

**Linkage.** D01–D11 are reached by 11 start points (ten `Type::method` patterns and one impl
pattern, D01). D04, D05 and D07 are dropped from the unmodified-source run (`patch19`,
`PATCH19_TARGETS`). `scripts/check-original-linkage.sh` exit 0 (2026-12-04, a throwaway committed
copy; unmodified-source run 289 of 289 `Type::method` patterns, "all 362 targets defined",
Funs.lean 474 blocks: 468 identical and 6 std trait instances equal up to committed-only fields;
Types.lean 160, templates 69 and 15 identical; 2326 constants and 80 externals elaborated).
Negative check: with D04 removed from `patch19` and `PATCH19_TARGETS` the script exits 1 ("DIFFERS
in committed Funs.lean: model.CallToolResult.structured"). Controls
(`scripts/linkage/controls.py`): 81 of 81.

## Request/notification parameter builders (translation patch 20, targets RP01–RP43)

Adopted by human decision RPD1, 2026-12-04 (hunks S1 and S2 of `20-reqparams.patch` as drafted,
the two models, the RP tests of `02-phase2-tests.patch`), with the scope of RPD2 (the three
`Default` impls generated by `paginated_result!` are targets; the `Deref` and `DerefMut` impls of
`SubscriptionsListenResultMeta` are not), the non-targets of RPD3 and the linkage of lead decision
RPD4 (all 2026-12-04); measured 2026-12-04. Targets of `crates/rmcp/src/model.rs` (Rust source
order, upstream lines 1769–2830 at `7caec76`): RP01 `PaginatedRequestParams::with_cursor` (line
1770); RP02–RP04 `ProgressNotificationParam::{new, with_total, with_message}` (1818, 1829, 1835);
the `paginated_result!` macro (lines 1940–1970: `impl Default` at 1940, `with_all_items` 1947,
`with_ttl_ms` 1959, `with_cache_scope` 1965) expanded for RP05–RP08 `ListResourcesResult` (line
1982), RP09–RP12 `ListResourceTemplatesResult` (1991) and RP32–RP35 `ListPromptsResult` (2643), each
`{Default::default, with_all_items, with_ttl_ms, with_cache_scope}`; RP13–RP16
`ReadResourceRequestParams::{new, with_meta, with_input_responses, with_request_state}` (2018, 2028,
2034, 2040); RP17–RP19 `ReadResourceResult::{new, with_ttl_ms, with_cache_scope}` (2099, 2110,
2116); RP20 `SubscribeRequestParams::new` (2146); RP21 `UnsubscribeRequestParams::new` (2185); RP22
`ResourceUpdatedNotificationParam::new` (2223); RP23–RP27 `SubscriptionsListenResultMeta::{new,
subscription_id, set_subscription_id, server_info, set_server_info}` (2483, 2493, 2500, 2508, 2513);
RP28, RP29 `SubscriptionsListenResult::{new, complete}` (2583, 2591); RP30, RP31
`SubscriptionsAcknowledgedNotificationParams::{new, with_meta}` (2614, 2622); RP36–RP40
`GetPromptRequestParams::{new, with_arguments, with_meta, with_input_responses,
with_request_state}` (2671, 2682, 2688, 2694, 2700); RP41 `SetLevelRequestParams::new` (2770); RP42,
RP43 `LoggingMessageNotificationParam::{new, with_logger}` (2815, 2825). RP23–RP25 and RP29 (which
calls RP23) translate through patch 20 (linkage `patch-20`); RP26, RP27 call the patch-17 helpers
`server_info_from_meta` and `set_server_info_on_meta` and have no hunk of their own (linkage
`patch-17`, RPD4); the other 37 translate from the unmodified source (linkage `ORIGINAL`, checked by
`scripts/check-original-linkage.sh`). The two other expansions of the macro, `ListToolsResult`
(line ~4398) and `ListSkillsResult` (~4753), lie in the second half of `model.rs` and are deferred
(RPD3). Not covered (RPD3): the `RequestParamsMeta` impls of `PaginatedRequestParams`,
`ReadResourceRequestParams`, `SubscribeRequestParams`, `UnsubscribeRequestParams`,
`GetPromptRequestParams` and `SetLevelRequestParams` (as FD3); the custom `Deserialize` (lines
2518–2530), the `Deref` and `DerefMut` (2532–2544; they translate unmodified, measured, but were
left out, RPD2) and the `JsonSchema` impl of `SubscriptionsListenResultMeta`; the serde helpers
`deserialize_ttl_ms` and `deserialize_cache_scope`; the derived `Default` of
`PaginatedRequestParams` and `GetPromptRequestParams`; the serde, schemars and derived impls. The
`f64` fields of `ProgressNotificationParam` are only moved (`F64` abstract, decision XD3; as OD5).

The two new models are in `formal/trusted/Rmcp/FunsExternal.lean` (section "`model.rs`
request/notification parameter builders"), each with its source citation. Both reuse the reviewed
`NumberOrString` codecs of patch 09 (decision YD1): no new `opaque` constant, no type model, no
axiom.

| Model | Source and argument |
|---|---|
| `model.prim.request_id_to_value`: `ExtModel.encodeNumberOrString subscription_id` | hunk S1, the original `subscription_id.into_json_value()`: `model.rs` lines 314–319 (`Value::Number(Number::from(n))`, `ExtModel.numberOfI64`, `serde_json 1.0.158` `number.rs` 768–797; `Value::String(s.to_string())`); rust-src of `nightly-2026-11-25` `alloc/src/string.rs` 3026–3041 (the generic `spec_to_string`; the `str` specialisations, 3160–3194, do not cover `Arc<str>`), `alloc/src/rcs/arc.rs` 3882–3886 (`Display for Arc<T>` delegates), `core/src/fmt/mod.rs` 2965–2969 and 1977–1981 (`Display for str` is `pad`, whose fast path writes the text unchanged): the same text as the `str::to_owned` of the model |
| `model.prim.request_id_from_value`: `ExtModel.decodeNumberOrString value` | hunk S2, the original `RequestId::deserialize(value).ok()` on a `&Value`: the same expression on the same deserializer as `model.meta.prim.decode_request_id` (patch 09); `model.rs` lines 361–390 (`NumberOrString::deserialize`), 394–397 (`integral_f64_to_i64`, the opaque `ExtModel.f64IntegralToI64`) |

Stated exceptions (as for the `RequestId` codecs of patch 09): a stack overflow on a deeply nested
value under the subscription-id key, in the copy that `NumberOrString::deserialize` makes or when it
or a value replaced by `Map::insert` (RP25, RP27) is dropped, is not modelled. RP26 and RP27 reach
the patch-17 models `implementation_from_value` and `implementation_to_value` (opaque outcomes;
round trips only as explicit premises, YD1).

Translation runs (2026-12-04, Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust
`nightly-2026-11-25`, scratch clone with this change and the lead-owned changes):
`scripts/aeneas-translate.sh` exit 0, twice, byte-identical (1393 translated items, 481
`start_from` patterns matched, 389 of 389 `Type::method` patterns, 47 `_` globs; "all 533 targets
defined in Funs.lean; no sorry"; `Funs.lean` sha256
`ccd1ca6ef509e7a25ae0d57131dfa0cbcc43813545708d9c880f9609f1d987cc`, its `initialize` line now
12359; the run without the RP tests of patch 02 byte-identical in `Funs.lean`, `Types.lean`, both
templates and `translation.json`). The template declares exactly two new externals, the two models
above. Without patch 20, Charon flags the LLBC with errors on RP24 (`reqparams-1`) and, without
RP24, Aeneas aborts on RP23/RP25 (`reqparams-2`); with the function item instead of the closure of
S2, Aeneas exits 1 ("Unimplemented", "Internal error"). `lake build --wfail Defs Proofs Specs Rmcp
RmcpExternal` exit 0 (3935 jobs); `scripts/lean-guard.sh` `sources` (159 files), `build-log`,
`axioms` (0 trusted, 0 native-code axioms, kernel replay of 16421 constants accepted) and
`aeneas-archive` exit 0. `scripts/aeneas-issues.sh reqparams-1 reqparams-2`: both STILL PRESENT.
`scripts/aeneas-translate.sh --check-deps` exit 0.

Blob ids of `crates/rmcp/src/model.rs` with the RP tests in patch 02: after patch 01 `315f83c`;
after patches 01–02 `21c70f2`; after patches 01–19 `2c654b3`; after patch 20 `19d0ef1` (the `index`
line of patch 20). The `index` lines of patches 15–19 name the blobs before the RP tests (as DD5,
OD7).

Tests. No upstream library test covers these builders beyond serialization. Patch 02 adds
`reqparams_boundary_tests` with thirteen RP tests `rp20_*` (expected values from the upstream
source and `serde_json 1.0.154`, not from the Lean models; upstream API only). Recorded run
(2026-12-04, `RUSTUP_TOOLCHAIN=nightly-2026-11-25`, the resolution of `--check-deps`): `cargo test
--locked --no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros
--lib`: 971 passed, 0 failed with patches 01–20 and with patches 01–19 (958 before plus the
thirteen RP tests). Mutation check: 20 mutants of the non-test code, all killed (listed in the
patch 02 header): 8 of the scout (the first draft let one survive, `rp20_setters_on_full_values`
kills it) and 12 of review round 1 on the two prim functions (R1a-1; four survived the first
vectors, the float bound on negative floats, `-0.0`, and a trim in the decoder or the encoder, and
the vectors ±(2^53−1), −2^53, −1e300, −0.0 and `" a\t"` were added). The meta probe
(`formal/trusted/evidence/meta-probe`, without `arbitrary_precision`, patches 01–20) gains
`subscriptions_listen_result_meta_patch20`: `cargo test` as in its README, 7 passed, exit 0.

| Models (and target paths) | Exercised by |
|---|---|
| hunk S1 (RP23, RP25), `model.prim.request_id_to_value` | `rp20_subscriptions_listen_result_meta` (ten ids: 0, 1, −1, `i64::MAX`, `i64::MIN`, "", "abc", "42", " a\t" (untrimmed), a string with é, 日, U+10FFFF, `"`, `\`, a newline and NUL; exactly one entry; overwrite keeps other keys), `rp20_external_models_request_id` (`into_json_value` equals `serde_json::to_value`; `as_i64`/`as_u64` of −5 and 5: under the dev-dependency `arbitrary_precision` the test cannot see `PosInt`/`NegInt`), and in the translated configuration the meta probe (`formal/trusted/evidence/meta-probe`, test `subscriptions_listen_result_meta_patch20`: `is_u64` exactly for a non-negative number, `is_i64`, not `is_f64`, i.e. `numberOfI64`; the stored value and its decoding for eight ids) |
| hunk S2 (RP24), `model.prim.request_id_from_value` | `rp20_subscriptions_listen_result_meta` (absent key, PosInt above `i64::MAX`, `u64::MAX`, 1.5, ±2^53 and −1e300 as floats, bool, null, array, object give `None`; 1.0, −2e2, ±(2^53−1) as floats, −0.0 (as 0), "7" and " a\t" decode; review R1a-1), `rp20_external_models_request_id` (round trip of the ten ids), the meta probe (the same float and string cases without `arbitrary_precision`) |
| RP26, RP27 through the patch-17 models | `rp20_server_info` |
| RP29 through RP23 | `rp20_subscriptions_listen_result` |
| field selection of the `ORIGINAL` targets | `rp20_paginated_request_params`, `rp20_progress_notification_param` (f64 bit patterns kept), `rp20_paginated_results`, `rp20_read_resource`, `rp20_subscribe_unsubscribe_updated`, `rp20_acknowledged`, `rp20_get_prompt`, `rp20_logging`, `rp20_setters_on_full_values` |

**Clippy.** `--keep-going --lib --tests` with the pinned nightly and the translated features: the
same 79 warning and error lines on the patch-01..19 and patch-01..20 copies, none in `model.rs`;
`--features request-state --lib -- -D warnings` exit 0 on both; without the allow attribute of S2,
`redundant_closure` (measured).

**Linkage.** RP01–RP43 are reached by 43 start points (40 `Type::method` patterns and the three
impl patterns `{impl core::default::Default for rmcp::model::<T>}::default`). RP23–RP25 and RP29
are dropped from the unmodified-source run (`patch20`, `PATCH20_TARGETS`), RP26 and RP27 likewise
(`patch17`, `PATCH17_TARGETS`, RPD4). `scripts/check-original-linkage.sh` exit 0 (2026-12-04, a committed
scratch copy; unmodified-source run 323 of 323 `Type::method` patterns, "all 399 targets defined",
Funs.lean 511 blocks: 505 identical and 6 std trait instances equal up to committed-only fields;
Types.lean 172, templates 69 and 15 identical; 2511 constants and 80 externals elaborated).
Negative check (2026-12-04, before RPD2): with RP26, RP27 removed from `patch17` and
`PATCH17_TARGETS` the script exits 1 (Aeneas internal errors on the derived `Deserialize` visitors of
`Icon` and `Implementation` that the unmodified `server_info_from_meta` reaches, `initialization-4`).
Controls (`scripts/linkage/controls.py`): 81 of 81.

## Second half of `model.rs` (translation patch 21, targets MH01–MH39)

Adopted by human decision MHD1, 2026-12-05 (hunk T1 of `21-modelrest.patch` as drafted, scope
MH01–MH39, the MH tests of `02-phase2-tests.patch`), with MHD2 (the type `Extensions` opaque),
MHD3 (the `get_or_insert` model; the `Deref`/`DerefMut` of `TaskStatusNotificationParams` not
targets), MHD4 (the non-targets) and the lead decisions MHD5 (MH33 linkage `patch-18`) and MHD6
(the `const_string!` marker types and their impls not covered); measured 2026-12-05. Targets of
`crates/rmcp/src/model.rs` (Rust source order, upstream lines 3833–5164 at `7caec76`): MH01–MH03
`Root::{new, with_name, with_meta}` (3835, 3844, 3850); MH04, MH05 `ListRootsResult::{new,
with_meta}` (3879, 3884); MH06 `TryFrom<ElicitRequestParamsWire> for ElicitRequestParams`
(3951–3983); MH07–MH09 `ElicitResult::{new, with_content, with_meta}` (4094, 4103, 4109); MH10–MH13
`ListToolsResult` (the `paginated_result!` expansion at 4398: `Default`, `with_all_items`,
`with_ttl_ms`, `with_cache_scope`); MH14–MH16 `Default for GetPromptResult` and
`GetPromptResult::{new, with_description}` (4559–4581); MH17–MH19 `GetTaskParams::new`,
`UpdateTaskParams::new`, `CancelTaskParams::new` (4602, 4640, 4673); MH20–MH22
`TaskStatusNotificationParams::{new, with_meta}` and its `From<DetailedTask>` (4711–4726);
MH23–MH26 `ListSkillsResult` (the expansion at 4753); MH27, MH28 `GetSkillRequestParams::{new,
with_meta}` (4771, 4778); MH29–MH31 `ReadResourceDirectoryRequestParams::{new, with_cursor,
with_meta}` (4812, 4820, 4825); MH32 `ClientRequest::method` (4931–4956); MH33 `ClientResult::empty`
(4978); MH34–MH37 `ServerResult::{empty, task_ack, strip_result_type_for_legacy_peer,
fill_missing_cache_hints}` (5037–5141); MH38, MH39 `TryInto<CancelledNotification>` for
`ServerNotification` and `ClientNotification` (5145–5164). MH36 translates through hunk T1 of
patch 21 (linkage `patch-21`); MH33 reaches the type `CreateMessageResult`, whose field `model`
hunk R1 of patch 18 renames (linkage `patch-18`, no hunk of its own, lead decision MHD5, as RPD4); the other 37
translate from the unmodified source (linkage `ORIGINAL`, checked by `scripts/check-original-linkage.sh`). Not covered: the `Deref` and
`DerefMut` impls of `TaskStatusNotificationParams` (translate unmodified, measured; MHD3, as RPD2),
the `RequestParamsMeta` impls (MHD4, as FD3), the `ts_union!` `From` impls (MHD4), the
`const_string!` marker types and their `ConstString`, `Default`, serde and schemars impls (MHD6;
their `VALUE` literals are translated and reached by MH32), the serde, schemars and derived impls.

| Model | Source |
|---|---|
| `core.option.Option.get_or_insert`: exact (`some x ↦ x`, `none ↦ value`, write-back `some`) | `rust-src` `nightly-2026-11-25` `core/src/option.rs` lines 1753–1758 (`get_or_insert_with(const \|\| value)`), 1807–1834 |
| type `model.extension.Extensions`: abstract (`NonemptyType` carrier `ExtModel.ExtensionsCarrier`) | `rmcp` `model/extension.rs` lines 14 and 43–47 |

One new `opaque` constant (`ExtModel.ExtensionsCarrier`, the carrier of the abstract type; no
value is computed from it; 37 `opaque` constants in all), no axiom. `Extensions` is opaque in the Charon settings for the same
reason as `InputRequest` (decision QD1): its map holds `Box<dyn AnyClone + Send + Sync>` trait
objects ("Dynamic trait types are not supported yet", `formal/trusted/issues/aeneas-modelrest.md`
Issue 2). MH32 borrows the envelope and reads only its field `method`; MH38 and MH39 move the
envelope unchanged into `Ok` or back into `Err`; none reads, compares, clones or builds an
`Extensions`. Stated exception (as for `InputRequest`): drop glue is not modelled; dropping an
envelope runs the destructors of the `Box<dyn AnyClone + Send + Sync>` values of its `Extensions`
(arbitrary user types inserted with `Extensions::insert`), and no target drops one (MH32 only
borrows, MH38 and MH39 return the envelope in both arms).

Tests (patch 02, mod `modelrest_boundary_tests`, 14 `mh21_*` tests): `mh21_external_models_option`
checks std's `get_or_insert` on `Some` (the payload kept and the argument dropped: values with
ids record their drops, and the call drops only the argument, id 2, while the payload, id 1,
stays in the option; the write-back `Some` through the returned borrow, `Some(4)` to `Some(5)`)
and `None` (argument stored, write-back through the returned borrow), the behaviour the model
encodes, and that `take_if` equals the form of hunk T1 on ten discriminators;
`mh21_fill_missing_cache_hints` exercises std's `get_or_insert` through MH37 on the seven
cacheable variants (the Rust behaviour the model encodes, not the Lean model); `mh21_try_into_cancelled` checks that a value inserted into the
`Extensions` of a cancelled notification survives the `Ok` arm of MH38 and MH39, and that of a
custom notification the `Err` arm. 985 library tests pass on the patch-01..20 and the
patch-01..21 copy, and the 12 tests of `crates/rmcp/tests/test_result_type_wire.rs` on both.

Linkage: MH36 is dropped from the unmodified-source run (`patch21`, `PATCH21_TARGETS`), MH33 likewise
(`patch18`, `PATCH18_TARGETS`, MHD5). `scripts/check-original-linkage.sh` exit 0 (2026-12-05, a
committed scratch copy; unmodified-source run 353 of 353 `Type::method` patterns, "all 436 targets
defined"; the two SDK blocks of `SDK_EXTERNAL`, `Extensions` and `InputRequest`, accepted). Negative
check (2026-12-05): with MH33 left in the ORIGINAL set the script exits 1, the unmodified-source
`Types.lean` block of `CreateMessageResult` (field `model`) differing from the committed one
(`model_id`, hunk R1). Controls (`scripts/linkage/controls.py`): 87 of 87 (six new cases of the
`Extensions` block, including the block order and the block in the functions template).

## `annotated.rs` builder externals (no translation patch, targets AN01–AN05)

Adopted at the translation stage (2026-12-06) under human decisions AND1 (`extension.rs` not
covered, `Extensions` stays opaque), AND2 (`Annotations::for_resource` not a target: its assert
compares an `f32`, float rule), AND3 (`DateTime<Utc>::to_rfc3339` an opaque formatter,
`ExtModel.rfc3339`), AND4 (`Utc::now` the reading `nowMs` plus the opaque
`ExtModel.nowSubmilliNanos`), AND5 (the chrono types as plain structures, opaque constants 37 → 39,
no axiom), AND6 (AN05 a target) and AND7, refined by AND7a (restricts `with_timestamp_now`), AND7b
(allows the step lemma and the `Defs` value; AN04's conclusion form) and AND7c (bounds that
definition; allows AN03's exact result) (the clock rule extended to `with_timestamp_now`; governing
text in `formal/docs/TRUSTED_BASE.md`, "Review rules": in addition to the earlier exceptions, only
AN04's spec theorem and its restatement and the unrestated step lemma
`chrono.offset.utc.Utc.now_spec` mention `with_timestamp_now`, `Utc::now`, `nowMs`,
`nowSubmilliNanos` or the `Defs` definition of the `Utc::now` model value, each only with the
conclusions stated there; that definition names only `nowMs` and `nowSubmilliNanos` of these; no
statement relates two calls; no law of `ExtModel.rfc3339`, and AN03 concludes only that the result
is `self` with `last_modified := some (rfc3339 …)`). Every target of
`crates/rmcp/src/model/annotated.rs` translates from the unmodified source (linkage `ORIGINAL`,
certified by `scripts/check-original-linkage.sh`); no translation patch. Targets (upstream lines at
`7caec76`): AN01 `Annotations::with_audience` (48–51), AN02 `with_priority` (53–56; the `f32` is
only moved, float rule), AN03 `with_timestamp` (59–62), AN04 `with_timestamp_now` (65–67), AN05 the
derived `Default for Annotations` (line 13, the `#[derive]` above the struct; AND6: the first
derived `Default` made a target, the earlier `Default` targets being hand-written or macro-generated
impls). The type `Annotations` was already translated (reached from `resource.rs` and `content.rs`).
Not covered: `for_resource` (AND2), the derived `Debug`, `Clone`, `PartialEq`, the serde and
schemars impls, and upstream's `mod tests`.

Models, in `formal/trusted/Rmcp/TypesExternal.lean` and `FunsExternal.lean` (sections "Types of
the `annotated.rs` builders" and "`annotated.rs` builders"), with their sources (`chrono 0.4.46`,
pinned in `PINNED_DEPS`; paths relative to the crate root):

| Model | Source |
|---|---|
| type `chrono.offset.utc.Utc`: the unit structure (exact) | `src/offset/utc.rs` line 52 |
| type `chrono.offset.fixed.FixedOffset`: the field `local_minus_utc : i32` (invariant `\|x\| < 86_400` not carried) | `src/offset/fixed.rs` lines 30–32, 62–68 |
| type `chrono.offset.LocalResult T`: the enum `Single`, `Ambiguous`, `None` (exact) | `src/offset/mod.rs` lines 81–95 |
| type `chrono.naive.date.NaiveDate`: the day number `num_days_from_ce` (`Int`; a change of representation from the private `yof`) | `src/naive/date/mod.rs` lines 102–104; `src/traits.rs` lines 252–267 |
| type `chrono.naive.datetime.NaiveDateTime`: `and_utc().timestamp()` (`Int`) and `timestamp_subsec_nanos()` (`Nat`; a change of representation from the private `date`, `time`) | `src/naive/datetime/mod.rs` lines 76–79; `src/naive/time/mod.rs` lines 220–223 |
| type `chrono.datetime.DateTime Tz Off`: the fields `datetime` (UTC) and `offset` | `src/datetime/mod.rs` lines 56–59 |
| `Utc` `Clone`: the value (exact) | `src/offset/utc.rs` line 43 (derived) |
| `Utc` `Debug::fmt`: total, `Ok(())`, the text `Z` not modelled (as `ParseIntError`'s `Debug`) | `src/offset/utc.rs` lines 142–146 |
| `Offset::fix` for `Utc`: `FixedOffset` 0 (exact; `east_opt(0)` is `Some`) | `src/offset/utc.rs` lines 136–140; `src/offset/fixed.rs` lines 62–68 |
| `TimeZone` for `Utc`: `from_offset`, `offset_from_utc_date`, `offset_from_utc_datetime` give `Utc`; `offset_from_local_date`, `offset_from_local_datetime` give `Single(Utc)` (exact) | `src/offset/utc.rs` lines 114–134 |
| `Utc::now`: `ok` of the timestamp `nowMs / 1000` and sub-second nanoseconds `(nowMs % 1000) * 1_000_000 + nowSubmilliNanos`, offset `Utc` (one clock reading with `now_ms`; AND4) | `src/offset/utc.rs` lines 95–99; `src/datetime/mod.rs` lines 231–234 (`timestamp_millis`) |
| `DateTime::to_rfc3339`: `fix` of the stored offset through the instance (lines 590, 638), then `ok (rfc3339 datetime off)` (AND3); the `expect` never panics (`write_hundreds`, the only `Err`, needs `n ≥ 100`, unreachable for chrono values; `String` writes return `Ok` and the integer `Display` impls cannot fail) | `src/datetime/mod.rs` lines 589–591, 634–642; `src/format/formatting.rs` lines 395–471, 506–566, 519, 549–553, 616–625; `alloc/src/string.rs` lines 3588–3600 (`rust-src`) |

Two new `opaque` constants (39 in all), no axiom: `ExtModel.nowSubmilliNanos : {n : Nat // n <
1000000}` (the nanoseconds within the millisecond of the one clock reading whose milliseconds are
`nowMs`; I/O, AND4, under the clock rule as extended by AND7, AND7a, AND7b and AND7c) and
`ExtModel.rfc3339 : NaiveDateTime → FixedOffset → String` (the RFC 3339 text; opaque by AND3). No
new type carrier: each chrono type is a structure or an inductive (AND5). Stated exceptions:
`Utc::now` panics before 1970 or outside chrono's range (as at `now_ms`); the model types are wider
than chrono's (values outside its range and leap-second counts at a second other than 59 have no
Rust counterpart; only `Utc::now` builds one, below `1_000_000_000` nanoseconds); `to_rfc3339`'s two
`fix` calls are one in the model (the `Utc` instance's `fix` is pure); the `String` allocation is
not modelled.

Translation runs (2026-12-06, Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust
`nightly-2026-11-25`, scratch clone of the stage after the `model.rs` second-half proofs (MH01–MH39)
with these and the lead-owned changes): `scripts/aeneas-translate.sh` exit 0 twice (1608 translated
items, 525 `start_from` patterns matched, 425 of 425 `Type::method` patterns; "all 577 targets
defined in Funs.lean; no sorry"; `Funs.lean` sha256
`8e767eac04324057a7fcecae63e367aab9e13c0b8e0d777b3050ddf2e949bf64`; the second run, with the AN
tests of patch 02, byte-identical to the first, without them). Every target has a `def` with a body
in `Funs.lean`: `model.annotated.Annotations.with_audience`, `.with_priority`, `.with_timestamp`,
`.with_timestamp_now`, `model.annotated.Annotations.Insts.CoreDefaultDefault.default`. New in the
translation: the trait declarations `chrono.offset.Offset`, `chrono.offset.TimeZone` (`Types.lean`),
the instances `Clone`, `Debug`, `Offset`, `TimeZone` of `Utc` (`Funs.lean`), and in the templates
the six chrono types and ten chrono functions modelled above.

Blob ids of `crates/rmcp/src/model/annotated.rs` (`git hash-object`, abbreviated): upstream
`65b31a1`; after patch 02 `85af88c` (the new test module `annotated_boundary_tests` after the
upstream `mod tests`; no other patch touches the file).

Tests. `annotated.rs` has an upstream `mod tests` (6 tests, serde and one `with_timestamp` round
trip); patch 02 appends `annotated_boundary_tests` with six AN tests `an_*`. Recorded run
(2026-12-06, `nightly-2026-11-25`, the resolution checked by `scripts/aeneas-translate.sh
--check-deps`): `cargo test --locked --no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros --lib`:
991 passed, 0 failed with patches 01–21 (985 before plus the six AN tests).

| Models (and target paths) | Exercised by |
|---|---|
| AN01, AN02, AN05 | `an_with_audience`, `an_with_priority` (any `f32`, NaN and the infinities included, bits kept, no range check), `an_default` |
| `to_rfc3339`, `rfc3339` (AN03) | `an_with_timestamp` (nine exact texts: `+00:00`, 0/3/6/9 fraction digits, a leap second as `:60`, years 0, -1, 10000) and `an_external_models_chrono` (the text of a `DateTime<Utc>` equals that of the same instant at `FixedOffset` 0) |
| `Utc::now`, `nowMs`, `nowSubmilliNanos` (AN04) | `an_with_timestamp_now` (a parseable text between two readings, assuming the wall clock does not step backwards between them: `SystemTime` is not monotonic) and `an_external_models_chrono` (timestamp and nanoseconds recovered from `timestamp_millis` and the nanoseconds within the millisecond, for `Utc::now()` and four fixed instants, negative ones included) |
| `Utc` `Clone`, `Debug`, `fix`, `TimeZone` methods; the `NaiveDate`, `NaiveDateTime` representations | `an_external_models_chrono` |

**Clippy.** `cargo clippy --locked --no-default-features --features <translated>,macros --lib`
with the `dev` and the `test` profile (2026-12-06, `nightly-2026-11-25`): exit 0 on both, 29
and 62 lines starting with `warning`, none in `annotated.rs`.

**Linkage of the `annotated.rs` targets** (plan Section 19). All five are start points (four in
the `Type::method` form, AN05 as `{impl core::default::Default for
rmcp::model::annotated::Annotations}::default`), translated from the unmodified source. No new
linkage rule: no patch, no opaque SDK type, no Charon `opaque` entry (`chrono` is opaque
already), no new template allowance. Run (2026-12-06, scratch clone with these and the lead-owned
changes committed): `scripts/check-original-linkage.sh` exit 0 (the unmodified-source run: 357 of
357 `Type::method` patterns, "all 441 targets defined"; Funs.lean 644 blocks: 638 identical, 6
std trait instances equal up to committed-only fields; Types.lean 230, the templates 81 and 23
(the six chrono types included), identical; 3084 constants and 100 externals elaborated).
Controls (`python3 -I scripts/linkage/controls.py <run> <controls-dir>`, 2026-12-06): 87 of 87
cases have their expected outcome; no new case (no new rule).

## `handler/server` externals (translation patch 22, targets HS01–HS15)

Measured and drafted at the translation stage (2026-12-07) under the human decisions HSD1–HSD8
(2026-12-07; scope B, HSD1): the targets HS01 `validate_and_warn_tool_name`, HS02
`validate_tool_name`, HS03 `ToolNameValidationResult::new`
(`crates/rmcp/src/handler/server/tool_name_validation.rs`, upstream lines 20–133 at `7caec76`); HS04
`negotiate_protocol_version` (`crates/rmcp/src/service/server.rs` lines 478–509, bug H50) with the
helpers HS04a `fallback_version`, HS04b `newest_version_with_initialize` (upstream lines 511–518,
rewritten), HS04c `newest_index_with_initialize` and HS04d `is_newer_with_initialize` (new functions
of patch 22); HS05 `ErrorData::unsupported_protocol_version` (`model.rs` lines 692–704); HS06–HS10
the five synchronous `IntoCallToolResult` impls (for `CallToolResult`, `InputRequiredResult`,
`CallToolResponse`, `ErrorData` and `Result<T, E>`, `handler/server/tool.rs`); HS11–HS14 the four
`IntoGetPromptResult` impls (for `GetPromptResult`, `InputRequiredResult`, `Vec<PromptMessage>` and
`Result<T, ErrorData>`, `handler/server/prompt.rs`); HS15 the private `into_tool_argument_error`
(`handler/server/router/tool.rs` lines 146–156). HS01, HS02, HS04, HS04a–HS04d, HS05 and HS15
translate through `22-handler.patch` (hunks V1, S1–S3, J1, R1; linkage `patch-22`, HSD2); HS03 and
HS06–HS14 from the unmodified source (linkage `ORIGINAL`). Not covered (HSD1): `Router`,
`ToolRouter`, `PromptRouter`, the request contexts, the schema caches, the generic
`IntoCallToolResult` for `T: IntoContents`.

Models, in `formal/trusted/Rmcp/FunsExternal.lean` (section "`handler/server` tool names,
version negotiation and result conversions"), with their sources (`rust-src` of
`nightly-2026-11-25`; the `prim` functions are the original expressions, moved by patch 22):

| Model | Source |
|---|---|
| `core.result.Result.and_then`: exact (`Ok t ↦ op(t)`, `Err e ↦ Err e`) | `core/src/result.rs` lines 1481–1489 |
| `Clone` of `Cow`: exact (`Borrowed b ↦ Borrowed b`, `Owned o ↦ Owned(o.borrow().to_owned())`) | `alloc/src/borrow.rs` lines 197–205 |
| `PartialEq` of `Cow`: exact (the two `Deref` models, then the `PartialEq` instance) | `alloc/src/borrow.rs` lines 386–395 |
| `From<Cow<str>> for String`: exact (`into_owned` with the `str::to_owned` model) | `alloc/src/string.rs` lines 3442–3444 |
| `From<&str> for Cow<str>`: exact (`Borrowed`) | `alloc/src/string.rs` lines 3463–3465 |
| `router::tool::prim::starts_with`: exact (byte prefix) | `core/src/str/mod.rs` lines 1440–1442; `core/src/str/pattern.rs` lines 1030–1032 |
| `tool_name_validation::prim::{contains, starts_with, ends_with}` with a `char`: exact (byte infix, prefix, suffix of its UTF-8 encoding) | `core/src/str/mod.rs` lines 1402–1404, 1440–1442, 1465–1470; `core/src/str/pattern.rs` lines 609, 632–644, 652–657, 1030–1062, 1077–1082 |
| `tool_name_validation::prim::too_long_message`: exact (the literal with `len` in decimal) | `core/src/fmt/num.rs` lines 121–151, 622 (as patch 15) |
| `tool_name_validation::prim::invalid_chars_message`: `none` iff every byte is allowed (exact on UTF-8), else `some` of the opaque `ExtModel.toolNameInvalidCharsMessage`; never fails (stated exception: the panics of `RandomState::new`) | patched `tool_name_validation.rs` lines 125–147 (the upstream code, lines 70–97); `std/src/collections/hash/set.rs` lines 149–151, 1182–1193; `std/src/hash/random.rs` lines 55–76, 146–152; `std/src/sys/random/linux.rs` lines 166–172 (`getrandom` with `insecure = true`: the panics at lines 127 and 159) |
| `tool_name_validation::prim::issue_tool_name_warning`, `server::prim::{warn_no_initialize_version, debug_fallback}`: `ok ()` (the `tracing` events not modelled) | patched `tool_name_validation.rs` lines 150–168, `server.rs` lines 508–523 |
| `model::prim::unsupported_protocol_version_data`: `ok` of the opaque `ExtModel.unsupportedProtocolVersionData` | patched `model.rs` lines 3802–3810 (the upstream `json!`, lines 699–702) |

Two new `opaque` constants (41 in all), no axiom, under the no-content rule (HSD3; no statement
states or depends on their values; a statement only names them as the value returned):
`ExtModel.toolNameInvalidCharsMessage : List U8 → String` (the warning text; Rust lists the invalid
characters in the iteration order of a `HashSet` with a fresh `RandomState`, so its text can vary
between calls; the model makes it one text per name, as `ExtModel.randomState`, HSD8) and
`ExtModel.unsupportedProtocolVersionData : ProtocolVersion → List ProtocolVersion → Value` (the
`json!` object; an exact model is possible, `Value` being a mirror inductive, but the decision keeps
it opaque). Stated exceptions: the side effects of the three event functions (their level, target,
message and fields are pinned by the Rust tests, not by the model; the callsite module path, line,
name and identity differ from upstream, HSD6); the panics of `RandomState::new` reached by the two
`HashSet`s of `invalid_chars_message` (HS01, HS02): a failing operating-system random source on a
thread's first `RandomState`, as for `HashMap::new` (exception (N), accepted for HS01 and HS02 on
2026-12-08; TRUSTED_BASE, "Random source of `RandomState::new`"); the drops that patch 22 moves
earlier (J1, S2, V1; patch header); allocation (memory convention); and the stack depth (HSD5a,
2026-12-08, replacing the length premise of HSD5; no patch-induced premise): the recursion of hunk
S3 takes a stack frame per element in a debug build (measured on aarch64-apple-darwin, debug
profile, 2 MiB and 8 MiB threads: overflow between 21,210 and 21,987 and between 87,284 and 88,062
entries, about 96 bytes per frame; 80 bytes on x86_64-unknown-linux-gnu in a reviewer's replica;
callers' frames reduce the depth), so a very long supported-version list overflows the Rust stack,
where upstream uses constant stack; the model has no stack, the abort is not modelled, and the HS04
statements (and those of HS04a–HS04c) take no length premise (patch header, "Limits"). The
`ExtModel.toolNameAllowedByte` predicate is a definition (the 65 allowed bytes).

Translation runs (2026-12-07, Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust
`nightly-2026-11-25`, scratch clone of the `serde_json` pin stage with these and the lead-owned
changes): `scripts/aeneas-translate.sh` exit 0 twice (1664 translated items, 540 `start_from`
patterns matched, 427 of 427 `Type::method` patterns; "all 596 targets defined in Funs.lean; no
sorry"; `Funs.lean` sha256 `422c7fcb6462650fee34cf1a22031aa660f07e7c8c3fe59b179d4f5083b4d34b`; the
two runs byte-identical, and a run without the HS tests of patch 02 byte-identical too). Every
target has a `def` with a body in `Funs.lean`:
`handler.server.tool_name_validation.validate_and_warn_tool_name`, `.validate_tool_name`,
`.ToolNameValidationResult.new`, `service.server.negotiate_protocol_version`, `.fallback_version`,
`.newest_version_with_initialize`, `.newest_index_with_initialize` (with `partial_fixpoint`, the
first in the translation), `.is_newer_with_initialize`,
`model.ErrorData.unsupported_protocol_version`, the five
`….Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result`, the four
`….Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result` and
`handler.server.router.tool.into_tool_argument_error`. New in the templates: the 15 externals
modelled above. `scripts/aeneas-translate.sh` pinned `tracing 0.1.44` for these runs (`PINNED_DEPS`,
HSD7), whose `src/macros.rs` the patch header cites; the pin is `tracing 0.1.45` since 2026-12-15
(TP1; section "`tracing 0.1.45`").

Blob ids (`git hash-object`, abbreviated; upstream; after patches 01–21; after patch 22):
`handler/server/router/tool.rs` `f8fab02`, `b2f6350`, `e17279f` (before the TRR tests of patch
02; `cbd3c1b`, `72632c8` since translation review round 3 of patch 25);
`handler/server/tool_name_validation.rs` `8ae04b6`, `84011c8`, `c3deb83`; `model.rs` `5a493d4`,
`e5a4d79`, `9aca9be` (`2fa4ca0` and `4108d71` before the patch-02 regeneration of AU9);
`service/server.rs` `4e62de6`, `4e62de6`, `c44c255`.

Tests (patch 02, 15 `hs_*` tests in the new modules `tool_name_boundary_tests`,
`tool_argument_error_boundary_tests` and `handler_boundary_tests`). Recorded run (2026-12-07,
`nightly-2026-11-25`): `cargo test --locked --no-default-features --features
request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,macros --lib`:
1006 passed, 0 failed with patches 01–21 and with patches 01–22 (991 before plus the fifteen HS
tests). Mutation check: 28 mutants of the lines of patch 22, each killed (patch 02 header).

| Models (and target paths) | Exercised by |
|---|---|
| `router::tool::prim::starts_with`, `From<Cow<str>> for String` (HS15) | `hs_into_tool_argument_error` |
| `char` `contains`/`starts_with`/`ends_with`, `too_long_message` (HS02) | `hs_validate_tool_name_length`, `hs_validate_tool_name_warnings` |
| `invalid_chars_message`, `toolNameAllowedByte`, `toolNameInvalidCharsMessage` (HS02) | `hs_validate_tool_name_invalid_chars` (the set and the `None` case; the text only up to order) |
| `issue_tool_name_warning` (HS01) | `hs_validate_and_warn_tool_name` (level, target, messages) |
| `Clone`, `PartialEq` of `Cow` (through `ProtocolVersion`), S2, S3 (HS04, HS04a–d) | `hs_negotiate_echoes_client_version`, `hs_negotiate_prefers_handshake_fallback`, `hs_negotiate_newest_handshake_version` (ties told apart by the address of the borrowed text) |
| `warn_no_initialize_version`, `debug_fallback` (HS04) | `hs_negotiate_tracing_events` |
| `unsupported_protocol_version_data`, `From<&str> for Cow<str>` (HS05; HS10, the internal-error messages of its error branch) | `hs_unsupported_protocol_version`, `hs_negotiate_rejects_without_handshake_version`; `hs_into_call_tool_result_result` (HS10) |
| `Result::and_then` (HS14), HS06–HS13 | `hs_into_call_tool_result_direct`, `hs_into_call_tool_result_result`, `hs_into_get_prompt_result` |

**Clippy.** `cargo clippy --locked --no-default-features --features <translated>,macros --lib` with
the `dev` and the `test` profile (2026-12-07, `nightly-2026-11-25`): exit 0 with and without patch
22, 29 and 62 lines starting with `warning` on both, none in the code patch 22 adds or changes or in
the three new test modules (the `match` of hunk S3 carries `#[allow(clippy::manual_map)]`).

**Linkage of the HS targets** (plan Section 19). The 15 start points (HS06–HS14 in the `{impl Trait
for Type}::method` form). `scripts/check-original-linkage.sh` drops the five patch-22 start points
(`patch22`: HS01, HS02, HS04, HS05, HS15; the helpers HS04a–d are reached from HS04 only) and the
three new `prim` opaque entries; the template allowance `SDK_EXTERNAL` keeps its two blocks, now in
the order `InputRequest`, `Extensions` (Aeneas's order with the HS start points, HSD4), and
`scripts/linkage/compare_env.py` allows the `partial_fixpoint` data of `Rmcp.Funs` to grow
(`Lean.Elab.PartialFixpoint.eqnInfoExt`, `recExt`; HSD2), each by at most one entry (`GROW_MAX`).
Run (2026-12-07, a fresh committed scratch clone of `c431a4f`, fix round 2 of the translation
review, before this record was amended into it; the amendment changes only this paragraph):
`scripts/check-original-linkage.sh` exit 0 (the unmodified-source run: 358 of 358 `Type::method`
patterns, "all 451 targets defined" (441 before plus HS03 and HS06–HS14); Funs.lean 664 blocks: 658
identical, 6 std trait instances equal up to committed-only fields; Types.lean 234, the templates 83
and 23 (the two `SDK_EXTERNAL` blocks accepted in the new order) identical; 3136 constants and 102
externals elaborated; "OK: the Phase 2 translation does not depend on any translation patch").
Controls (`python3 -I scripts/linkage/controls.py <run> <controls-dir>`, 2026-12-07, same clone): 91
of 91 cases have their expected outcome (the order-swap case of group D now swaps `InputRequest`,
`Extensions`; the four new group-B cases of the extension counts, HSD2, are refused). On the same
clone: `lake build --wfail Defs Proofs Specs Rmcp RmcpExternal` (3951 jobs), `scripts/lean-guard.sh`
`sources`, `build-log`, `axioms` (0 trusted, 0 native-code axioms) and `aeneas-archive`, and
`scripts/apply-patches.sh` into a scratch directory (the four blobs after patch 22 as recorded
above) all exit 0.

## Transport externals (translation patch 23, targets TR01–TR44)

Short commit hashes in this section other than upstream `7caec76` (for example `af0cf4f`, `2d3e7b6`,
`9ee6f76`) name commits of scratch clones of the development tree used during the reviews; they are
provenance only and are not part of any published branch.

Measured and drafted at the translation stage (2026-12-09, round 1; reviewed in translation review
rounds 1–4 and a follow-up review (on the original tree), rebuilt from transcripts and reviewed in
round 6, round 7, a follow-up review of the round-7 fixes and a final delta check (2026-12-09/10);
signed off by the spec owner on 2026-12-10 (TRD10)) under
the human decisions of
2026-12-08 (TRD1, scope M: the targets TR03–TR07, TR09, TR10, TR19, TR30–TR38, TR43, TR44 and
TR14 as listed, TR20–TR26, TR11, TR12, TR13, TR08, TR02 and TR01 through a patch; TRD2 as
worded on 2026-12-09, HTTP response bodies opaque values under the no-content rule, the response
head modelled exactly with exact `StatusCode` constants; TRD3, URI and Authority parsing
opaque `ExtModel` functions, the allowlist logic exact; TRD4, an exact model of
`String::from_utf8_lossy`, one U+FFFD per maximal invalid subpart). The stage tree was
re-created from session transcripts after the original scratch tree (`30a17aa`) was lost in a
reboot (commit `fe442ac`, human decision 2026-12-09); the texts of `formal/README.md` lines 436–443
and 639–646 and `docs/TRUSTED_BASE.md` lines 428–434 (line numbers at `a9a2185`) were re-drafted in
the rebuild. The rebuilt tree was reviewed in round 6, round 7 and a follow-up review of the
round-7 fixes (2026-12-09/10; the follow-up, with two reviewers, was decided by the lead, as the
round-7 fixes were not text-only); not signed off. The round-7 findings (TR7-1 to TR7-10) are fixed
in the round-7 fix commits (worker `2d3e7b6` and lead records `9ee6f76`); the follow-up's findings
(TR8-1 to TR8-11; TR8-11 by the lead) are fixed in the commit "transport translation, follow-up
fixes (worker)" and in the lead's records; the findings of the final delta check (TR9, 2026-12-10)
are fixed in the commit "transport translation, final-check fixes (worker)" that adds this
sentence and in the lead's records. Re-run on the rebuilt tree: the translation, the Rust
tests and clippy, the linkage check and its controls, the Lean build, the guards, and the mutants
named below; re-run in the follow-up review of 2026-12-10 on `9ee6f76`: the mutation of the
controls and the translation run without the TR tests (both below, with their numbers). Carried
over from the original tree and not re-run: the 20 hunk-revert measurements of patch 23
([`../issues/aeneas-transport.md`](../issues/aeneas-transport.md), "Measurement (2026-12-09)"),
the 69 recorded mutants last run in rounds 3–5 except the 13 that review round 7 re-ran on the
rebuilt tree, and the equivalence arguments of the patch header ("Why the behaviour is
unchanged", re-drafted text). Cross-checks of the rebuild: its translation reproduces the
`Funs.lean` sha256 `8483e86f…` of round 1 on the original tree, the 13 re-run mutants are killed,
and the replayed history contains every committed blob id quoted in the session transcripts (the
commit message of `fe442ac`), which links the rebuilt test code of rounds 3–5 to that of the
original tree. The targets:
`crates/rmcp/src/transport/common/http_header.rs` TR01 `validate_custom_header`, TR02
`extract_scope_from_header` (upstream lines 30–73 at `7caec76`); `common/server_side_http.rs` TR03
`session_id` (lines 16–18), TR04–TR07 the `ServerSseMessage` constructors; `session/local.rs` TR08
`EventId::from_str` (lines 212–230), TR09 the `Default` of `SessionConfig`; `session/store.rs` TR10
`SessionState::new`; `streamable_http_server/tower.rs` TR11 `quality_is_acceptable`, TR12
`split_unquoted` with the helpers TR12a `split_unquoted_ranges` and TR12b `unquoted_step` (new
functions of patch 23), TR13 `accepted_media_types` with the helpers TR13a `push_accepted_essences`,
TR13b `accepted_essence_range` and TR13c `parameter_is_acceptable` (new), TR14
`validate_protocol_version_header` (lines 434–467), TR19 `jsonrpc_http_status`, TR20–TR26 the `Host`
and `Origin` allowlist helpers (lines 1068–1230); `common/client_side_sse.rs` TR30–TR34 the SSE
retry policies and their `Default`s; `streamable_http_client.rs` TR35–TR38, TR43, TR44. TR01–TR03,
TR08, TR11–TR14 and TR20–TR26 translate through `23-transport.patch` (linkage `patch-23`; TR21
reaches the patched TR20); the other 18 from the unmodified source (linkage `ORIGINAL`, TRD1). Out
of scope: the request `_meta` through `Extensions`, the other tower validators, the `mcp_headers`
additions, the client worker helpers, SSE reconnection and replay (observations only).

Models, in `formal/trusted/Rmcp/FunsExternal.lean` (section "Transport targets") and
`TypesExternal.lean` (section of the transport types), each with its source in its docstring
(`rust-src` of `nightly-2026-11-25`, `http 1.6.0`, `bytes 1.12.2`, `http-body 1.1.0`,
`http-body-util 0.1.5`, `uuid 1.26.1`, pinned in `PINNED_DEPS`; the `prim` functions are the
original expressions, moved by patch 23, except six new functions of `tower.rs`, which are not
upstream expressions: the five slicing functions `char_at`, `slices`, `accept_count`,
`accept_value`, `essence_slices` of S1 and S2, and `trim_start` of S2, with which S2 locates the
start of the trimmed essence, where upstream calls `trim` only):

| Model | Status |
|---|---|
| the `prim` functions of `http_header.rs` (`header_name_string`, `find`, `strip_quote`, `find_quote`, `find_scope_end`), `session/local.rs` (`split_once`) and `tower.rs` (`char_at`, `slices`, `accept_count`, `accept_value`, `essence_slices`, `trim`, `trim_start`, `split_once`, `trim_matches`, `strip_suffix`, `get_header`, `unsupported_version_message`) | exact (byte-level `str` searches, `ExtModel.findBytes`, `findEncoded`, `trimEncoded`, the `White_Space` table of patch 06; `get_header` the first value of the lowercased name, `ExtModel.headerNameOf?`) |
| `server_side_http::prim::new_v4_string` (TR03) | exact text (`ExtModel.uuidHyphenated` of `ExtModel.uuidV4Bits`) of the opaque `ExtModel.uuidRandomBits` (one value) |
| `tower::prim::{static_text_body, text_body}` (TR14) | `ok` of the opaque `ExtModel.textBody` of the text bytes (TRD2; why opaque: the body is read only through `http_body::Body::poll_frame`, whose receiver is `Pin<&mut Self>`, `http-body-1.1.0/src/lib.rs` lines 62–65, returning `Frame`s, `src/frame.rs` lines 3–17) |
| `String::from_utf8_lossy` | exact (TRD4; `ExtModel.utf8LossyChars`, `utf8LossyStep`: `Borrowed` for valid UTF-8, else one U+FFFD per maximal invalid subpart, `alloc/src/string.rs`, `core/src/str/lossy.rs`) |
| `HashMap::insert` | exact up to the order of the entries (no hashing; a new key appended; stated exception below) |
| `String::len`, `Arc::new`, `From<String> for Arc<str>`, `TryFrom` through `Into`, `u8::is_ascii_digit`, `u32::saturating_pow`, `usize`/`u64` `from_str` (`ExtModel.unsignedFromAscii`, every `IntErrorKind`), `str::is_char_boundary`, the `str` `Index`/`SliceIndex` impls of `Range`, `RangeTo`, `RangeFrom` (`get_unchecked*` `fail undef`, unreachable), `str::Bytes::any`, the `Duration` constructors, order and `saturating_mul` | exact |
| `http`: `HeaderName` (`PartialEq`, `Eq`, the derived `Hash`, `ExtModel.headerNameHashBytes`, `from_static`, `as_str`), `HeaderValue::{from_str, to_str}` (`ExtModel.isValidHeaderAscii`), `HeaderMap` (the name-value pairs in `iter` order), `StatusCode::{OK, BAD_REQUEST, NOT_FOUND}`, `Response::builder`, `Builder::{status, body}`, `From<Infallible> for http::Error` | exact; `Debug for http::Error` total, not exact (stated exception, as `ParseIntError`'s `Debug`) |
| `http::Uri::{try_from, scheme_str, authority}` | `ok` of three opaque functions over the abstract `Uri` (TRD3); the scheme of `scheme_str` is the UTF-8 bytes (`ExtModel.SliceString.toStr`) of a Lean `String` within the slice bound (`ExtModel.SliceString`), so UTF-8 by construction, as a Rust `&str` (human decision TRD8 of 2026-12-10, review finding TR6-3: TR24 and TR20 apply `to_ascii_lowercase`, which fails `undef` off UTF-8, to them) |
| `Authority::{try_from, host, port_u16}` | as of this cycle `ok` of three opaque functions over the abstract `Authority` (TRD3); exact since 2026-12-17, with the type (HVD3, HVD6: "Exact `Authority`" in the patch 27 section). The host of `host` is a `SliceString` too (TRD8) |

New `opaque` declarations, no axiom (12; 53 in all by the count of `TRUSTED_BASE.md`, 41 before; as
of this cycle: the four of `Authority` were removed on 2026-12-17, HVD3, HVD6):
`ExtModel.uriTryFrom`, `uriSchemeStr`, `uriAuthority`, `authorityTryFrom`, `authorityHost`,
`authorityPortU16` (TRD3), `textBody` (TRD2), `uuidRandomBits`, and the carriers
`ExtModel.UriCarrier`, `AuthorityCarrier`, `BoxBodyCarrier` and `HttpAnyMapCarrier` (the `AnyMap` of
`http::Extensions`). The text results of `uriSchemeStr` and `authorityHost` are
`ExtModel.SliceString` values (a Lean `String` and the proof that its UTF-8 encoding has at most
`Usize.max` bytes), so the `Str` that `scheme_str` and `host` return is valid UTF-8 by construction
(human decision TRD8 of 2026-12-10, TR6-3); this is a property of the type, not of a value, and the
no-content rule below is unchanged. Under the no-content rule, in the words of the review rule
"`transport/` values" of `docs/TRUSTED_BASE.md` (human decisions of 2026-12-09): a statement may
branch on the outcome of any of the three URI functions (six until 2026-12-17, HVD3) and must then
hold for every outcome (the allowlist results of TR20–TR26 are to be stated so); statements may also
branch on the joint outcome of several of these functions if the conclusion holds for every
combination (human decision of 2026-12-10, TRD9); facts true of every value of `uuidRandomBits` are
allowed (the session id text has 36 characters, `-` at positions 8, 13, 18 and 23, lowercase
hexadecimal digits elsewhere, the version digit `4` and the variant digit `8`–`b`); no statement
states or relies on a particular value of these declarations or relates two of their values. Stated
exceptions: the `Debug` of `http::Error`; the `HashMap::insert` model (no hashing; keys compared
with their `Eq` instance, a new key appended, so the entry order is not Rust's and no statement may
depend on it, the review rule "`HashSet` order" extended to `HashMap` entries by the human decisions
of 2026-12-09; faithful for TR43, whose `HeaderName` keys have a derived `Eq` and `Hash` that
agree); the panic of `Uuid::new_v4` when the operating system's random source fails
(`uuid-1.26.1/src/rng.rs` lines 53–63); the single value of `uuidRandomBits` (the model returns the
same session id on every call, Rust fresh random bits, so that Rust's ids differ: a fact of the Rust
code only, checked by the tests `tr_session_id_distinct_values` and
`tr_session_id_random_bits_vary`, which the model cannot express); the eager evaluation of hunks S1
and S2 (time; the memory of the two collected `Vec`s is modelled by the size bound of
`ExtModel.collectVec`, TRD12, TRD26); allocation (memory convention).

Translation runs (2026-12-09, Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust
`nightly-2026-11-25`, scratch clone of the stage after the `handler/server` cycle (HS01–HS15) with
these and the lead-owned changes): `scripts/aeneas-translate.sh` exit 0 (1897 translated items, 573
`start_from` patterns matched, 435 of 435 `Type::method` patterns, 47 `_` globs; "all 634 targets
defined in Funs.lean; no sorry"; `Funs.lean` sha256
`8483e86f4e4a53ad60ac9c765ab4e91d0c04db1df6d820003370c48122613c37`, the new pin (with
`chrono 0.4.45`; `802c9264…` since the re-pin CP1, only the `chrono` source paths changing), with
the two `initialize` exception lines of unchanged text, now at 9713 and 14783 (9538 and 14608
before); a run without the TR tests of patch 02 byte-identical in `Funs.lean`, `Types.lean`, the two
templates and `translation.json`; re-run in round 2 on the clone of `af0cf4f` with the round-2
changes, the same counts, `formal/translation/` byte-identical, with the crates.io index of a cached
snapshot and `CARGO_NET_OFFLINE=true`, since `serde 1.0.229` was yanked on crates.io after the run
of round 1; re-run online after the rebase onto the separate serde pin bump SP1
(`serde_core 1.0.230`): the same counts and the same `Funs.lean` sha256, `Types.lean` and
`translation.json` differing from the round-2 output only in the `serde_core` source paths; re-run
in round 3 with the six TR tests added then: the same counts, `formal/translation/` byte-identical,
and again a run without the TR tests byte-identical in the five files; re-run in round 4 with the
eight TR tests added then and in round 5 with the six TR tests added then: the same again; re-run on
2026-12-10 with the round-6 fixes, the nine TR tests and the `SliceString` results of `uriSchemeStr`
and `authorityHost`: exit 0, the same counts, "all 634 targets defined in Funs.lean; no sorry",
`formal/translation/` byte-identical, the same `Funs.lean` sha256, no pin changed; re-run on
2026-12-10 with the round-7 fixes, the four TR tests added then: the same again, exit 0, "all 634
targets defined in Funs.lean; no sorry", `formal/translation/` byte-identical; the run without the
TR tests re-run in the follow-up review of the round-7 fixes (2026-12-10, on `9ee6f76`, the module
`tr_boundary_tests` removed from patch 02): `Funs.lean`, `Types.lean`, `translation.json` and both
templates byte-identical, exit 0; re-run on 2026-12-10 with the follow-up fixes (four asserts and a
longer version in two TR tests, the `prim` comment of patch 23 rewritten at the same line count):
exit 0, the same counts, "all 634 targets defined in Funs.lean; no sorry", `formal/translation/`
byte-identical, the same `Funs.lean` sha256, and again a run without the TR tests byte-identical in
the five files; re-run on 2026-12-10 with the final-check fixes, two asserts added to one TR test
and header text of patches 02 and 23: exit 0, the same counts, "all 634 targets defined in
Funs.lean; no sorry", `formal/translation/` byte-identical, the same `Funs.lean` sha256). Every
target has a `def` with a body in `Funs.lean`:
`transport.common.http_header.validate_custom_header`, `.extract_scope_from_header`,
`transport.common.server_side_http.session_id`, the four `ServerSseMessage` constructors,
`….session.local.EventId.Insts.CoreStrTraitsFromStrEventIdParseError.from_str`, the `Default` of
`SessionConfig`, `….session.store.SessionState.new`, the tower functions TR11–TR14 with TR12a,
TR12b, TR13a–TR13c, TR19, TR20–TR26, the three `SseRetryPolicy::retry` impls and two `Default`s of
`client_side_sse`, and TR35–TR38, TR43, TR44 of `streamable_http_client`. New in the templates: the
externals modelled above. `scripts/aeneas-translate.sh` pins `http 1.6.0`, `bytes 1.12.2`,
`http-body 1.1.0`, `http-body-util 0.1.5` and `uuid 1.26.1` (`PINNED_DEPS`), whose sources the
models cite (`http-body` by the `Body` and `Frame` citations of `ExtModel.textBody` and of the
`BoxBody` type, which give the reason the bodies of hunks V1 and V3 are opaque). The rmcp workspace
declares `rust-version = "1.88"` with resolver 3, so Cargo's MSRV-aware resolution keeps `uuid` at
1.26.1 (1.27 onward require Rust 1.89); the meta probe (`meta-probe/Cargo.toml`) declares the same
`rust-version` and resolver, since without them its own resolution picked `uuid` 1.29.3 and its
`PINNED_DEPS` check failed (first CI run of this area, 2026-12-11; fixed at the owner's request,
the CI run of the fix passed); since decision MP1 the CI step checks that the probe's
`rust-version` and resolver equal the workspace's and that every crates.io package of its
dependency graph (`cargo tree --frozen`) is in the checked lock ("`_meta` helper externals").
Measurement of each hunk (20 runs, one hunk or part reverted each): patch header, "Why each hunk is
needed", and [`../issues/aeneas-transport.md`](../issues/aeneas-transport.md); reproducers
`transport-1` and `transport-2` STILL PRESENT (`scripts/aeneas-issues.sh`, 2026-12-09 and again
2026-12-10, again with the round-7 fixes; all 46 standalone reproducers STILL PRESENT then), and
`transport-3` (`patch=none`, Issue 3 of the issue file, the loop of borrowed slices) added with the
follow-up fixes: STILL PRESENT, all 47 STILL PRESENT (2026-12-10). The five slicing `prim` functions
of S1 and S2 (`char_at`, `slices`, `accept_count`, `accept_value`, `essence_slices`) are new
functions, not upstream expressions (`tower.rs` lines 59–95 at `7caec76`, `split_unquoted` and
`accepted_media_types`, have only `get_all(ACCEPT).iter()` and `to_str().ok()` of them), each with
an exact model, including the `fail panic` of the `expect` of `char_at` and of `essence_slices`;
that the loops with them compute what the original chain computes, with the `expect`s never failing,
is the S1/S2 argument of the patch header ("Why the behaviour is unchanged"). Why they are in `prim`
(patch header, "prim of S1 and S2";
[`../issues/aeneas-transport.md`](../issues/aeneas-transport.md), "Measurement (2026-12-10)"): for
`essence_slices`, measured in the crate (review round 7, reviewer a: an S2 variant whose nested
`while` loops push `&value[essence_start..essence_end]` into a `Vec<&str>` stops Aeneas with exit 1,
"Internal error … Found an already registered mapping: abs@50 -> borrow@2", and the body of
`accepted_media_types` is not translated); for `slices`, measured standalone only, on S1's pattern
(reviewer b, re-run by the worker with the pinned bundle: a one-file crate whose `while` loop pushes
`&value[start..end]` into a `Vec<&'a str>` gives the same internal error, exit 1, now the reproducer
`transport-3`; the pushes without a loop translate, exit 0); for `char_at`, `accept_count` and
`accept_value`, a design choice, not measured; whether `get_all` inline meets `transport-1` is not
measured (it has the same `AsHeaderName` bound as `get` in V2, `http-1.6.0/src/header/map.rs` lines
940–943). The other measured reasons are the `Pattern` error B2 and the iterator adapters with no
model over the Aeneas library's abstract `Iterator`; neither `transport-1` (hunk V2) nor
`transport-2` (hunk H1) is the reason. `trim_start`, new too, is in `prim` for the reason of `trim`
(one model per expression; `str::trim` inline translates, hunks A2 and O1; `trim_start` inline not
measured).

Blob ids (`git hash-object`, abbreviated; upstream; after patches 01–22; after patch 23):
`transport/common/http_header.rs` `6c2abbc`, `6c2abbc`, `b06b313`;
`transport/common/server_side_http.rs` `ba248ba`, `ba248ba`, `c49797d`;
`transport/streamable_http_server/session/local.rs` `a3e6d19`, `a3e6d19`, `6ea5906`;
`transport/streamable_http_server/tower.rs` `35f0ecf`, `ddebe72`, `74f5884` (`0fa6378` and `8c52b77`
before the patch-02 regeneration of AU9, `9ff6eb0` and `76b9a8e` before the final-check fixes,
`e82dfcd` and `953021d` before the follow-up fixes, `df9d24b` and `22f9fc1` before the four tests of
round 7, `66a53be` and `82c4c2d` before the nine tests of round 6).

Tests (patch 02, 51 `tr_*` tests in the new module `tr_boundary_tests` of `tower.rs`). With F the
translated features and `macros` (`request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client`, `auth`, `macros`, joined by
commas), recorded run (2026-12-10, the final-check fixes, `nightly-2026-11-25`) of
`cargo test --locked --no-default-features --features F --lib`: 1057 passed, 0 failed with patches
01–22 and with patches 01–23 (1006 before plus the 51 TR tests; 1053 with the 47 TR tests of
round 6, 1044 with the 38 of round 5). The upstream integration test
`tests/test_custom_headers.rs` (TR01 through the reqwest client; `required-features`
`transport-streamable-http-client-reqwest`, outside the translated configuration, as in the S34
table above), in `crates/rmcp` of each copy, `cargo test --locked --no-default-features --features
F,transport-streamable-http-client-reqwest --test test_custom_headers`: exit 0, 39 passed, 0 failed
with patches 01–22 and with patches 01–23 (round 5; again on 2026-12-10, in round 6, with the
round-7 fixes, with the follow-up fixes and with the final-check fixes). Mutation check (copy with
patches 01–23, the whole lib suite, each mutant alone; list in the patch 02 header): 137 mutants,
the 98 of round 5 (the 76 of round 4, the 21 of review round 4, B01–B21, and one of round 5,
`prim::trim_start` keeping the tab), the 17 of review round 6 (M01–M17, TR6-2), the 12 of review
round 7 (F01, F16, F20–F22, F29–F31, F40, F45, F48, F49; TR7-1), the 8 of the follow-up review of
the round-7 fixes (X1–X8, TR8-1) and the 2 of the final delta check (Y1, Y2, TR9-1). 126 killed, 7
equivalent, 3 survivors on unmodified upstream lines, and X6 surviving (a fifth reserved name
`"x-other"` in the local array of H1: a test pins finitely many names). Round 5 kills 86: the
73 of round 4; the eight non-equivalent survivors B01–B08 of review round 4
(W1, W2), killed by five of the six tests added in round 5 (a counter with the version-4 bits set
and ids with 32 random bits by `tr_session_id_random_bits_vary`; the class boundaries of the scope
end, the closing quote and `prim::trim` by the three char-set tests; the trimmed echo by
`tr_validate_protocol_version_header_echo_verbatim`); B14–B16 and B21 by earlier tests; the
`trim_start` mutant by the sixth, `tr_accepted_media_types_trim_char_set`. After the follow-up
review (X2) the new asserts on `".0"` and `".000"` of `tr_quality_whole_part_of_zeros` kill B13 (an
empty whole part with a fraction read as an explicit zero in TR11, hunk Q1), both forms (B13a on
the patched last line, `!(whole == "0" || whole.is_empty() && !fraction.is_empty())`, and B13b a
new line after the `prim::split_once` line mapping that whole part to `"0"`), run of 2026-12-10.
Review round 6 (TR6-2) found 17 further mutants, of which 11 survived the 38 tests of round 5 (M01
`!(whole.trim() == "0")`, M02 `prim::strip_quote` also stripping `'`, M03 E1 also splitting at
`.`, M04 `prim::trim_matches` also trimming `.`, M05 `prim::strip_suffix` stripping every trailing
`:*`, M07 `prim::slices` trimming the pieces, M11 E1 splitting `s.trim()`, M12 the echoed version
lowercased, M13 a fifth reserved name "authorization", M14 `'` quoting in `unquoted_step`, M15 `/`
escaping inside quotes); the nine tests added from the reviewer's probes kill each of the 11 alone
(run of 2026-12-10: M01 by `tr_quality_whole_part_with_white_space`, M02 by
`tr_extract_scope_opening_quote_char_set`, M03 and M11 by
`tr_event_id_delimiter_char_set_and_no_trim`, M04 by `tr_normalize_host_trimmed_char_set`, M05 by
`tr_parse_allowed_origin_strips_one_any_port_suffix`, M07 by `tr_split_unquoted_keeps_white_space`
and `tr_split_unquoted_quote_and_escape_char_set`, M12 by
`tr_validate_protocol_version_header_echo_keeps_case`, M13 by
`tr_validate_custom_header_standard_names_allowed`, M14 and M15 by
`tr_split_unquoted_quote_and_escape_char_set`), and the other six (M06, M08–M10, M16, M17) stay
killed by earlier tests; B12 below is now killed too. The run of round 6 (2026-12-10, on the
rebuilt tree) re-ran 46 of the 115 mutants (47 runs: B13 in its forms B13a and B13b; reviewer b's
42 of round 6, which hold the 17 M mutants, the 7 equivalents, B01–B08, B13, B14–B16, B21 and five
earlier ones, and B09–B12); the other 69, last run on the original tree (rounds 3–5), were killed
by tests that are unchanged since (the replayed history contains every committed blob id quoted in
the transcripts, commit message of `fe442ac`; since then only tests and asserts were added, and one
test's version lengthened, re-run with F16 and X8), and adding tests cannot let a killed mutant
survive. Review
round 7 re-ran 13 of the 69 on the rebuilt tree, all killed: reviewer a 11 (the six U1 mutants,
N9, N12, N14, N25, last-event-id replaced in the local array of H1; with A3 of round 1, one of the
46, 12 in all), reviewer b the six U1 mutants, the constant UUID of round 3, N25 and N26, among 33
recorded mutants it re-ran, each with its recorded outcome. Review round 7 (TR7-1) found seven
further survivors of the lib suite: F01 (`unquoted_step` with the delimiter branch before the
quote branch, differing only for the delimiter `"`), F16 (the echo cut to 32 chars), F20 and F21
(a host matched by suffix in A3 and O3), F22 (a scheme matched by prefix in O3; killed only by
`test_custom_headers`), F30 (`HEADER_MCP_METHOD` a fifth entry of the local array of H1) and F31
(`"x-extra"` a fifth entry, at its start or its end); the four tests added in the round-7 fixes
kill each alone (run of 2026-12-10, copy with patches 01–23, the whole lib suite and
`test_custom_headers`): F01 by `tr_split_unquoted_quote_or_backslash_delimiter`, F16 by
`tr_validate_protocol_version_header_echo_long_version`, F20–F22 by
`tr_allowlists_compare_whole_hosts` (F22 also by `test_custom_headers`), F30 and both forms of F31
by `tr_validate_custom_header_mcp_names_allowed` (a name the test does not list, reserved in the
same way, would survive). F29, F40, F45, F48 and F49 were killed by earlier tests in the
reviewer's run. The follow-up review of the round-7 fixes (TR8-1, on `9ee6f76`) ran X1–X8: a host
matched by prefix in A3 (X1) and in O3 (X3), a host that is a suffix of the entry matched in A3
(X2) and in O3 (X4), the scheme comparison of O3 dropped (X5), `"x-other"` a fifth entry of the
local array of H1 (X6), a backslash escaping outside quotes in `unquoted_step` (X7) and the echo
cut to 100 chars (X8, `{version_str:.100}`, the length of the test then). X1, X3, X4 and X8
survived; X2 was killed only by `tr_host_allowlist_trim_keeps_bom`, which does not test it; X5
and X7 were killed by earlier tests; X6 survives (the limit just stated). The follow-up fixes fold
the reviewer's four asserts (hosts `example.com.evil` against `example.com` and `example.com`
against `api.example.com`, and the same as `http` origins) into
`tr_allowlists_compare_whole_hosts` and lengthen the version of
`tr_validate_protocol_version_header_echo_long_version` to 1000 chars; each of X1–X4 and X8 is then
killed alone by its intended assert (run of 2026-12-10, copy with patches 01–23, the whole lib
suite and `test_custom_headers`), and F16, F20 and F21, re-run, stay killed by the same tests. A
cut to 1000 chars or more survives that test, as any cut at least as long as the tested version
would (`{version_str:.1000}` survives, `{version_str:.999}` is killed; run of 2026-12-10, the
final-check fixes). The final delta check added Y1 (A3 matching a host that is a prefix of the
entry, `allowed.host.starts_with(host.host.as_str())`) and Y2 (O3 the same for the origin host,
`a_host.starts_with(o_host.as_str())`), which survive without the two asserts that the final-check
fixes add to `tr_allowlists_compare_whole_hosts` (the host `example` against `example.com`, the
origin `http://example` against `http://example.com`, decided by the lead); with them each is
killed alone by its intended assert, and X1–X4, F20 and F21, re-run, stay killed (run of
2026-12-10, copy with patches 01–23, the whole lib suite and `test_custom_headers`). Seven survive
and are
equivalent: the three of round 4 and B17–B20 (an escaped char splitting when
unquoted: escaped implies quoted; one `Accept` value too many: `accept_value` is `None` past the
end; the essence start without the first part's start, which is always 0; the port matched with
the entry's scheme after the schemes compared equal). Three survive on unmodified upstream
expressions, each on a line that no hunk of patch 23 changes (context lines at most; coverage only,
no patch evidence), of the four of round 5: B09 `to_str` as `from_utf8` in TR14 (`tower.rs` line
439 at `7caec76`, a context line between hunk V2, line 438, and hunk V3, lines 442–447; a value that
is valid UTF-8 but not visible ASCII, space or tab), B10 the fallback of TR22 dropped (line 1097;
hunk A2 changes line 1088 only), B11 the scheme of TR24 not lowercased (line 1136; hunk O1 changes
line 1128 only); the fourth, B12 the request id of TR08 trimmed (`session/local.rs` line 217; hunk
E1 changes line 215 only), is killed since round 6 by `tr_event_id_delimiter_char_set_and_no_trim`
(`"1/2 "`). A mutant whose only failing tests capture `tracing` events
(`hs_negotiate_tracing_events`, `hs_validate_and_warn_tool_name`) is re-run, as those tests can fail
spuriously under parallel test threads (review round 3, V5); none did in round 5 or in the runs of
2026-12-10. The char-set tests take their expectation from a table of the 25 Unicode White_Space
code points, not from `char::is_whitespace`; the table equals the set that `char::is_whitespace`
uses at `nightly-2026-11-25` (`core/src/char/methods.rs` lines 1086–1092,
`core/src/unicode/unicode_data.rs` lines 923–946). The second column names what each test checks.

| Models (and target paths) | Exercised by (what is checked) |
|---|---|
| `String::from_utf8_lossy` | `tr_from_utf8_lossy_one_replacement_per_maximal_invalid_subpart` (`Borrowed` or `Owned`, the exact text) |
| `new_v4_string`, `uuidHyphenated`, `uuidV4Bits` (TR03) | `tr_uuid_display_and_v4_bits` (the text of fixed values; the version and variant bits and the text form of 64 drawn ids), `tr_session_id_distinct_values` (64 drawn ids pairwise distinct), `tr_session_id_random_bits_vary` (each of the 122 bits not fixed by `new_v4` takes both values among 64 ids); Rust facts the model, one value, cannot express |
| `HeaderValue::{from_str, to_str}`, `isValidHeaderAscii` | `tr_header_value_from_str_and_to_str` (accepted and rejected texts, an opaque byte) |
| `Duration`, `u32::saturating_pow` (TR30–TR34) | `tr_duration_saturation_and_u32_pow` (exact values at the bounds) |
| `StatusCode` constants, `Response::builder`, `Builder::status`, `body` (TR14, TR19) | `tr_status_code_constants_and_builder`, `tr_validate_protocol_version_header_cases` (codes, the default head, a kept builder error) |
| `Hash` of `HeaderName`, `headerNameHashBytes`, `from_static` | `tr_header_name_hash_writes` (the written words and bytes) |
| `local::prim::split_once`, `unsignedFromAscii` (TR08) | `tr_event_id_parse_and_error_variants` (parsed values; the variant and `IntErrorKind` of each error, not which half fails when both would give the same kind), `tr_event_id_split_at_first_slash` (the split at the first `/`), `tr_event_id_delimiter_char_set_and_no_trim` (over every char, a split only at `/`; no trim of the text or its halves) |
| `header_name_string` and the local array of H1 (TR01) | `tr_validate_custom_header_reserved_names` (each name, the lowercase error text), `tr_validate_custom_header_every_reserved_header` (every entry of `RESERVED_HEADERS`), `tr_validate_custom_header_standard_names_allowed` (of the 81 standard names of `http 1.6.0`, only `accept` rejected), `tr_validate_custom_header_mcp_names_allowed` (the SEP-2243 names and two non-standard names allowed) |
| `find`, `strip_quote`, `find_quote`, `find_scope_end` (TR02) | `tr_extract_scope_from_header_cases`, `tr_extract_scope_quoted_value_keeps_case` (the extracted value), `tr_extract_scope_first_key_first_quote_unicode_space` (the first key, the first closing quote, the end at Unicode White_Space), `tr_extract_scope_boundaries` (the key at position 0, no quoted-pair, a quote in an unquoted value, spaces kept, white space before the quote, a non-ASCII char before the key), `tr_extract_scope_unquoted_end_char_set`, `tr_extract_scope_quoted_end_char_set`, `tr_extract_scope_opening_quote_char_set` (over every char: the unquoted value ends exactly at `,`, `;` and White_Space, the quoted value only at `"`, only `"` opens a quoted value) |
| `char_at`, `slices`, S1 (TR12) | `tr_split_unquoted_utf8_and_edges`, `tr_split_unquoted_escaped_backslash`, `tr_split_unquoted_keeps_white_space`, `tr_split_unquoted_quote_and_escape_char_set`, `tr_split_unquoted_quote_or_backslash_delimiter` and the upstream `media_type_parsing_tests` (the pieces, untrimmed; an escaped backslash ends the escape; over every char, only `"` quotes and only `\` escapes; `"` as the delimiter never splits) |
| `accept_count`, `accept_value`, `essence_slices`, `trim`, `trim_start`, `split_once` (TR11, TR13) | `tr_accepted_media_types_edges`, `tr_accepted_media_types_stop_at_zero_weight`, `tr_accepted_media_types_skip_non_ascii_utf8`, `tr_accepted_media_types_empty_value_and_bare_q`, `tr_quality_whole_part_of_zeros`, `tr_quality_whole_part_with_white_space`, `tr_accepted_media_types_trim_char_set` and the upstream `media_type_parsing_tests` (the essences in order; over every readable byte, the essence trimmed exactly of White_Space; a value that is not visible ASCII, space or tab, invalid UTF-8 or not, skipped; an empty value, a bare `q`; only the whole part `0`, without white space, is a zero; a first or a last `split_once` give the same result here) |
| `get_header`, `unsupported_version_message`, `text_body`, `static_text_body` (TR14) | `tr_validate_protocol_version_header_cases`, `tr_validate_protocol_version_header_empty_value`, `tr_validate_protocol_version_header_echo_verbatim`, `tr_validate_protocol_version_header_echo_keeps_case`, `tr_validate_protocol_version_header_echo_long_version` (status and exact body bytes; the version neither trimmed before the lookup nor in the echo, its case kept, a long version echoed whole) |
| `trim_matches`, `trim` (TR20–TR23) | `tr_host_allowlist_examples`, `tr_host_allowlist_port_less_host`, `tr_normalize_host_ascii_lowercase_only`, `tr_normalize_host_bracket_trim_order`, `tr_normalize_host_trimmed_char_set` (brackets and their trim order, over every char only the brackets trimmed, ASCII-only lowercase, the port rule), `tr_allowlists_trim_unicode_whitespace`, `tr_host_allowlist_trim_keeps_bom` (Unicode White_Space trimmed, U+FEFF kept), `tr_allowlists_compare_whole_hosts` (the host compared whole: an allowed host matches no host that it is a prefix or a suffix of and no host that is a prefix or a suffix of it) |
| `strip_suffix`, `trim`, the opaque URI functions only through their outcomes (TR24–TR26) | `tr_origin_allowlist_examples`, `tr_allowlists_trim_unicode_whitespace`, `tr_origin_allowlist_host_and_null_kinds`, `tr_parse_origin_trim_char_set`, `tr_parse_allowed_origin_strips_one_any_port_suffix`, `tr_allowlists_compare_whole_hosts` (parsed origins and entries, one `:*` stripped, Unicode White_Space trimmed, over every char exactly White_Space; the host compared whole, as for TR23, and the scheme compared whole, an allowed scheme matching no scheme that it is a prefix of; a `null` entry and a tuple origin, and the reverse, do not match) |

**Clippy.** `cargo clippy --locked --no-default-features --features F --lib` with the `dev` and the
`test` profile (2026-12-09, translation round 5, and again 2026-12-10 with the 47 and with the 51
TR tests, `nightly-2026-11-25`): exit 0 with and without patch 23, 29 and 62 lines starting with
`warning`
on both (again with the follow-up fixes), the same lines with and without patch 23, none in the
code patch 23 adds or changes or in the new test module (`#[allow(clippy::nonminimal_bool)]` on
`quality_is_acceptable`; two narrow `dead_code` allows, patch header "Warnings").

**Linkage of the TR targets** (plan Section 19). The 33 start points (eight in the `{impl Trait for
Type}::method` form). `scripts/check-original-linkage.sh` drops the 15 patch-23 start points
(`patch23`: TR01–TR03, TR08, TR11–TR14, TR20–TR26; the helpers TR12a, TR12b, TR13a–TR13c are reached
from TR12 and TR13 only) and the four new `prim` opaque entries; the other 18 transport start points
are `ORIGINAL`. Step 5 runs `lean-guard.sh sources`, which passes with the `DUPNS` exemption of
`scripts/lean_guard.py` for `structure bytes.bytes.Bytes` in `TypesExternal.lean` (decision TRD6).
The derived `Eq` of `HeaderName` has `assert_fields_are_eq` on the committed side only; the text
step reads it as a std trait instance by the narrowed rule of human decision TRD6 (2026-12-09):
`STD_SRC` matches `/rustc/` only, and of the pinned `http-1.6.0` sources only three of the instances
that `#[derive(Clone, Eq, PartialEq, Hash)]` generates for `HeaderName` (`PartialEq`, `Eq`, `Hash`;
the `Clone` is not translated; `src/header/name.rs` line 32; `HTTP_SRC`, `HTTP_DERIVED`, by exact
name) are read so. Run 2026-12-09 (translation rounds 2, 3, 4 and 5, the same results) in a
committed clean clone of this tree (`.aeneas` and `formal/.lake/packages` symlinked, the two
templates of the translation run copied in): exit 0. Re-run 2026-12-10 on the committed round-6
worker tree (parent `a9a2185`; this record was then added to that commit, a text-only change), in
the rebuilt clone with the templates of its translation run: exit 0, the same results as below,
and the controls "97 of 97", exit 0. Re-run 2026-12-10 on the committed round-7 worker tree, on an
earlier form of `2d3e7b6` that differs only by this sentence (not in the reviewed history): exit 0,
the same results as below, and the controls "97 of 97", exit 0; the follow-up reviewers re-ran it
on `9ee6f76` (exit 0, 97 of 97). Re-run 2026-12-10 on the committed tree of the follow-up fixes
(the worker commit "transport translation, follow-up fixes (worker)" before this sentence was
added to it, a text-only change): exit 0, the same results as below, and the controls "97 of 97",
exit 0. Re-run 2026-12-10 on the committed tree of the final-check fixes (the worker commit
"transport translation, final-check fixes (worker)" before this sentence was added to it, a
text-only change): exit 0, the same results as below, and the controls "97 of 97", exit 0.
Funs.lean: 705 blocks from the unmodified source, 698 identical, 7 std trait instances equal up
to committed-only fields (the `Eq` and `PartialOrd` of `str`, `String` and `Duration`, the `Eq`
of `HeaderName`); Types.lean 248 of 248,
FunsExternal_Template.lean 113 of 113, TypesExternal_Template.lean 28 of 28 identical; elaborated:
3301 constants and 137 externals, 57 generated instances of committed-only types, 6 std trait
instances equal up to committed-only fields; "OK: the Phase 2 translation does not depend on any
translation patch". Since the ORIGINAL transport targets, the `Ord` instance of `String` sets `min`
on both sides and is identical, so the controls (`scripts/linkage/controls.py`) use the `Eq`
instance of `str` for the head cases and the `PartialOrd` instance of `String` and its `le` for
group B (6 instances); five `http` cases (TRD6, see `formal/docs/TOOLCHAIN.md`); the case
"TR4 not defeq, projected in env0" has no external projections (review TT1-a-1): "96 of 96 cases
have their expected outcome", exit 0; after review round 2 a sixth `http` case, the `Eq` block of
`HeaderName` from another line of `name.rs` (refused: `HTTP_SRC` fixes the line, review TT2-a-6):
"97 of 97", exit 0. Mutation of the controls (round 2 run): with the earlier wide
`STD_SRC` (all of `http-1.6.0`) the two refusing `http::Error` cases fail (the text step accepts the
extra field); with `compare_env.py` ignoring the env0 projections the env0 case fails, where its
earlier form (the run's external projections kept) still passed. Re-run in the follow-up review of
the round-7 fixes (2026-12-10, on `9ee6f76`): with `STD_SRC` widened to all of `http-1.6.0`, "94 of
97" cases have their expected outcome, exit 1 (both "http::Error Debug" cases and "http instance
from another line" fail); with `compare_env.py` ignoring the env0 projections, "95 of 97", exit 1
("B TR4 not defeq, projected in env0" and "C first" fail). Build `lake build --wfail Defs
Proofs Specs Rmcp RmcpExternal` exit 0 (3979 jobs); guards `sources`, `build-log`, `axioms` (0
trusted, 0 native) and `aeneas-archive` exit 0; `lean_guard.py selftest` exit 0.

**Patch-induced premises for TR12 and TR13** (translation patch 23, human decision TRD12 of
2026-12-10; the patch header lists both). Each is a premise a statement needs although the original
function would not, and the statement's docstring says so; both come from one bound, the size of a
`Vec<&str>` (16 bytes per element on the translated 64-bit target).

1. The pieces of `split_unquoted` (hunk S1; TR12, premise (F)). The patched copy collects the pieces
   into a `Vec<&str>` (`prim::slices`, modelled with `ExtModel.collectVec`), where the original
   `split` with its stateful closure (`tower.rs` lines 59–74 at `7caec76`) is lazy and allocates
   nothing. The model therefore panics with "capacity overflow" when 16 times the number of pieces
   exceeds `isize::MAX`, from `2^59` pieces; (F) states the bound, and
   `Theorems.tower.split_unquoted_fail` shows it needed for the model.

2. The essences of `accepted_media_types` (hunk S2; TR13, clause (1) of `Defs.Tower.AcceptFits`).
   `prim::essence_slices` collects the kept essences into a `Vec<&str>` (`ExtModel.collectVec`),
   where the original chain of lazy `split`, `flat_map` and `filter_map` (`tower.rs` lines 76–95 at
   `7caec76`) collects nothing; the model panics from `2^59` kept essences, and
   `Theorems.tower.accepted_media_types_fail` shows the clause needed.

Both are unreachable in practice: `2^59` pieces need at least `2^59 − 1` bytes of input (one
delimiter per extra piece), and for `2^59` kept essences the values and their `,` bytes together
number at least `2^59`, while on the translated target `x86_64-unknown-linux-gnu` a virtual address
has at most 57 bits, so every `&str` has fewer than `2^57` bytes, and the header values held at
once, with their `,` bytes, fewer than `2^57` in all. The patched Rust never reaches the final
collection past the bound: `Vec::push` grows by doubling (`RawVec::grow_amortized`,
`alloc/src/raw_vec/mod.rs` lines 524–555, the doubled capacity at line 544), so the push that takes
the `Vec<(usize, usize)>` of TR12a (16-byte pairs; for TR13 the ranges of one value's entries or of
one entry's parameters) or the `Vec<(usize, usize, usize)>` of TR13a (24-byte triples) to `2^58 + 1`
elements requests at least `2^63` bytes, more than `isize::MAX`, and panics first. Panics of these
intermediate vectors below the bound depend on the capacity history and fall under the stated
exception of the memory convention (`trusted/Rmcp/FunsExternal.lean`, module docstring, lines
95–103). No test reaches the bound; the patch-02 tests `tr_split_unquoted_*` and
`tr_accepted_media_types_*` check the pieces and the essences below it (table above).

## `Router` results (translation patch 24, targets RT01–RT03)

Measured and drafted at the translation stage (2026-12-12) under the human decisions RTD1 (scope A
(a patch with hunks L1, L2, G1), no new model, no `opaque`, no `exclude`; signed off on 2026-12-13,
RTD4) and RTD2 (the boundary test of the answer to a peer on an older protocol version), with Aeneas
`nightly-2026.12.08-0a8562f`, Charon `0.1.338`, Rust `nightly-2026-11-25`. Targets, all three
private functions that `24-router.patch` creates in `crates/rmcp/src/handler/server/router.rs`
(linkage `patch-24`; none `ORIGINAL`, as none exists in the unmodified source): RT01
`list_tools_result` (hunk L1, the `tools/list` result of the async `Router::handle_request`,
upstream lines 119–125 at `7caec76`), RT02 `list_prompts_result` (hunk L2, the `prompts/list`
result, lines 142–148) and RT03 `mark_tools_list_changed` (hunk G1, the body of `get_info` after the
handler's `get_info`, lines 153–160, with the function item `Default::default` written as a
closure). Not covered: `Router`, `ToolRouter`, `PromptRouter` themselves, `handle_request`,
`handle_notification`, `get_info` and the other `Router` methods (async, or in the same `Service`
impl: Charon stops on them, the patch header, "Why each hunk is needed").

No new model and no new `opaque` constant (`formal/trusted/Rmcp/` is unchanged), no axiom. The
translation of RT01–RT03 reaches only what earlier cycles translate or model:
`ListToolsResult::default` (MH10, `ORIGINAL`) and `ListPromptsResult::default` (RP32, `ORIGINAL`),
both the `paginated_result!` `Default` (`model.rs` lines 1940–1956); the derived `Default` of
`ToolsCapability`, translated (`model/capabilities.rs` lines 55–62, through the existing `Option`
`Default`); and `Option::get_or_insert_with`, the reviewed model of patch 14 (decision JD2; this
file, "Capability builder externals"). The two External templates of the translation are
byte-identical to those of the translation before patch 24 (`diff` against a translation of
`ae60487`: no line added or removed). Compared as multisets of blocks (text between blank lines),
`Funs.lean` gains exactly five blocks and loses none (1209 before, 1214 after): the three
definitions and, for the closure of RT03, its `call_once` (which calls
`model.capabilities.ToolsCapability.Insts.CoreDefaultDefault.default`) and its `FnOnce` instance;
`Types.lean` gains only the closure type `handler.server.router.mark_tools_list_changed.closure :=
Unit` (330 blocks before, 331 after). Every other block of both files is unchanged, but both are
reordered: in `Funs.lean` five existing blocks move earlier, each just before the new definition
that calls it (`with_all_items` and the `Default` of `ListToolsResult` and of `ListPromptsResult`,
and the derived `Default` of `ToolsCapability`); in `Types.lean` existing declarations change places
(`CacheScope` through `ServerResult` against the capability, `Implementation` and `ProtocolVersion`
declarations).

Tests (patch 02, mod `router_boundary_tests` of `router.rs`, 4 `rt_*` tests; they use only the
upstream API, so they compile and run with and without patch 24). The request contexts are built
through peer info (peer info naming the version, no `_meta`), or inline (no peer info, the peer
marked with `set_inline_protocol_version` as `service/server.rs` line 660 does, and `_meta` with the
version and `clientCapabilities`, the keys the first inline request must carry, lines 595–615);
after the mark `request_metadata_required()` is true (`service.rs` lines 1073–1076). Thirteen of the
fourteen contexts below arise under `serve_server`: peer info for the versions older than
2026-07-28, the negotiated version the handshake ends with (it stores the client's params as sent,
`service/server.rs` lines 680–682, the default `initialize` stores them again, `handler/server.rs`
line 384, and only `service/server.rs` lines 699–710 replace the version with the negotiated one; no
list request runs before line 710); 2026-07-28 through peer info, which the handshake never leaves
stored (`negotiate_protocol_version`, `service/server.rs` lines 478–509, never yields 2026-07-28,
which has no `initialize`: `has_initialize`, `model.rs` lines 183 and 230–232) but a later
`initialize` in the session stores, with the version it names as given (`router.rs` line 149
forwards it; `handler/server.rs` lines 135–138 and 384; `set_peer_info` overwrites, `service.rs`
lines 1049–1051; RTD3 item 9); the inline and rejected inline contexts. The fourteenth, no version,
arises only under `serve_directly`, which takes the peer info from its caller, a version or none
(`service.rs` lines 1301–1340, the peer info at 1330–1331). `rt_list_tools_result_unstripped` and
`rt_list_prompts_result_unstripped` (RT01, RT02, through `Router::handle_request`): for fourteen
contexts (each version older than 2026-07-28 and 2026-07-28 itself, through peer info and inline; no
version; and three later requests of an inline 2026-07-28 session that the handler rejects: no
`_meta`, `_meta` without `clientCapabilities`, `_meta` naming `1999-01-01`) the answer is `Ok` with
`ListToolsResult`/`ListPromptsResult` holding the router's items sorted by name, `result_type`
`Some(COMPLETE)`, `meta`, `next_cursor`, `ttl_ms` and `cache_scope` `None`, equal to
`with_all_items(list_all())`, serialized with `"resultType": "complete"` and without `ttlMs` and
`cacheScope`, and `Default::default()` for an empty router: the Router neither strips `result_type`
for an older peer nor fills the cache hints for a 2026-07-28 peer (RTD2).
`rt_handler_without_router_strips_for_legacy_peer` (the contrast, the same requests answered by
the handler alone through `ServerHandler`'s `handle_request`): for `tools/list` and `prompts/list`,
`result_type`, `ttl_ms` and `cache_scope` all `None` for each older version, and exactly
`Some(COMPLETE)`, `Some(0)` and `Some(CacheScope::Private)` for 2026-07-28 (`model.rs` lines
5138–5139), through peer info and inline alike; and `Err` with code -32602 for the two requests
missing required `_meta` (`handler/server.rs` lines 115–131) and -32022 for `1999-01-01` (lines
95–102), where the Router answers `Ok`. `rt_get_info_marks_tools_list_changed` (RT03: the
handler's info with `capabilities.tools = Some(ToolsCapability { list_changed: Some(true) })` from
each of `None`, `Some` with `None`, `Some(false)`, `Some(true)`, every other field unchanged).
1061 library tests pass on the copy with patches 01–23 and the RT tests and on the copy with patches
01–24 (translation fix round 1; rerun after fix rounds 2 to 4). Mutation check (patch 02 header):
18 mutants of the lines patch 24 adds, 16 killed, 2 equivalent (first draft); 13 mutants of the
upstream async arms, all killed, four of them only by the inline contexts of fix round 1.

Linkage: RT01–RT03 are dropped from the unmodified-source run (`patch24` of
`scripts/check-original-linkage.sh`, `PATCH24_TARGETS` of `scripts/aeneas-translate.sh`).
`scripts/check-original-linkage.sh` exit 0 (2026-12-12, on the committed scratch clone; unmodified-
source run with 455 Phase 2 start points, 366 of 366 `Type::method` patterns, "all 469 targets
defined"; 3301 constants and 137 externals of the unmodified-source translation compared with the
committed one). Negative check (2026-12-12): with RT03 `mark_tools_list_changed` left in the
ORIGINAL set (dropped from `patch24`), the script exits 1: Charon "failed to resolve item path
`rmcp::handler::server::router::mark_tools_list_changed`: path ... does not correspond to any
item" (exit 101), "translation of the unmodified source failed". Controls
(`scripts/linkage/controls.py`): 97 of 97 (no new case: patch 24 adds no instance, opaque entry or
SDK type).

### Observations for the owner (RTD3)

Recorded for the owner's classification after the specification stage (human decision RTD3); no
extra targets, and the classification of everything here is the owner's. RPS8 as defined covers
only the two list arms, that is the value they return (`result_type` unstripped, no cache hints;
pinned by the RT tests above); the other observations are outside it. Citations are upstream lines
at `7caec76`, re-checked on 2026-12-12. Each item is marked "from reading" or "observed in a
reviewer's scratch session, not in a repository test" (reviewer probes that drive a real
`serve_server` session over an in-memory duplex stream, and for item 8 also a `handle_request`-level
probe; item 4 also rests on a reviewer's scratch compile, which fails with E0277; their output is
not committed).

1. The routed `tools/call` and `prompts/get` arms (`handler/server/router.rs` lines 99–118 and
   126–141) return `Ok(ServerResult::from(result))` for a routed item without going through
   `ServerHandler`'s `handle_request`, so none of its steps runs for them: the `_meta`
   protocol-version check (`handler/server.rs` lines 95–102), the required-metadata check
   (115–131), the SEP-2663 task gate of `tools/call` (234–247: a `CallToolResponse::Task` for a
   request that did not declare the tasks capability becomes -32021; the routed arm, `router.rs`
   lines 99–112, returns `ServerResult::from(result)`, which maps `Task` to `CreateTaskResult`,
   `model/mrtr.rs` lines 127–135), the `InputRequiredResult` gate (308–313), the legacy strip
   (320) and the `RESOURCE_NOT_FOUND` mapping (328–332). From reading; items 5, 6 and 8 observe
   parts of it.
2. `Router`'s `get_info` always sets `capabilities.tools.list_changed` to `Some(true)`
   (`router.rs` lines 153–160), whatever the handler's value. From reading; pinned by
   `rt_get_info_marks_tools_list_changed`.
3. `ToolRouter::add_route` (`handler/server/router/tool.rs` lines 436–440), `merge` (442–447) and
   `remove_route` (456–458) never call the notifier; only `disable_route` (472–479) and
   `enable_route` (483–489) call `notify_if_visible`. From reading.
4. The `Router`'s `get_info`, which RT03 serves, is not what a `serve_server` session answers
   `initialize` with: `router.rs` line 149 passes `InitializeRequest` to the handler, whose
   `handle_request` calls `self.initialize` (`handler/server.rs` lines 135–138), whose default reads
   the handler's own `get_info` (line 431, reached through `negotiate_initialize`, lines 385 and
   427–431); `service/server.rs` has no call of `get_info`. `discover` is likewise answered from the
   handler's own `get_info`: `router.rs` line 149 forwards `DiscoverRequest` to the handler, whose
   `handle_request` calls `self.discover` (`handler/server.rs` lines 139–140), whose default
   (454–462) reads `get_info` (line 460), and `serve_server` passes a client's opening `discover` (a
   bootstrap probe before any lifecycle, `service/server.rs` lines 565–567) to the service's
   `handle_request` (617–628). The `Service` method is read by `serve_directly` (`service.rs` line
   1331), which for `RoleServer` passes it to the no-op default `configure_direct_peer`
   (`service.rs` line 134), and by wrappers that forward it
   (`transport/streamable_http_server/tower.rs` lines 519–521; `DynService`, `service.rs` lines
   395–397 and 457–459). So no SDK serving path shows RT03's `listChanged` to a client. From
   reading; in the scratch sessions of item 5 the routed server answered `initialize` with
   `"capabilities":{}`. Moreover, the SDK's streamable HTTP server cannot serve a `Router`:
   `StreamableHttpService` requires `S: ServerHandler` (`transport/streamable_http_server/tower.rs`
   lines 1495–1498 and 1549–1551), which `Router<S>` does not implement (it implements only
   `Service<RoleServer>`, `router.rs` lines 74–165), so the `tower.rs` forwarder cited above (lines
   519–521) never wraps a `Router`, and the behaviour of items 1 and 5–8 is reached through
   `serve_server` or `serve_directly` over another transport only. From reading; a reviewer's
   scratch compile of `StreamableHttpService::new` with a `Router` fails with E0277.
5. After an `initialize` on 2025-11-25 (and on each older version for the list requests), routed
   `tools/call` and `prompts/get` answer with `"resultType":"complete"`, as do `tools/list` and
   `prompts/list`; the handler alone answers the list requests without `resultType`. Observed in a
   reviewer's scratch session, not in a repository test (the list arms are pinned by the RT
   tests at the `handle_request` level).
6. A routed tool returning an `InputRequiredResult` reaches a peer on 2025-11-25 as
   `{"requestState":"s","resultType":"input_required"}`, where the handler path answers -32600
   ("InputRequiredResult requires negotiated protocol version 2026-07-28 or newer"). Observed in a
   reviewer's scratch session, not in a repository test.
7. In an inline session opened on 2026-07-28, the Router answers later `tools/list` and
   `prompts/list` requests with no `_meta`, with `_meta` lacking `clientCapabilities`, or with
   `_meta` naming `1999-01-01`, where the handler returns -32602 or -32022 (routed `tools/call` and
   `prompts/get` without `_meta` likewise succeed). Observed in a reviewer's scratch session; the
   list part is also pinned at the `handle_request` level by the RT tests (the rejected inline
   contexts: `Ok` from the Router, the error code from the handler alone).
8. A routed tool returning a task result reaches a peer that declared no tasks capability (on
   2025-11-25 after `initialize`, and in an inline 2026-07-28 session whose `_meta` declares no
   tasks) as `{"resultType":"task",…}` / `Ok(CreateTaskResult)`, where the handler path answers
   -32021 (item 1). Observed in reviewers' scratch sessions (a real `serve_server` over a duplex,
   and a `handle_request`-level probe), not in a repository test.
9. In a `serve_server` session a repeated `initialize` replaces the negotiated peer info with the
   client's requested version, unnegotiated and unchecked against the supported versions (any
   string), while the client was answered with the negotiated one. The request reaches the service
   (`service.rs` line 1635; `RoleServer` keeps the default `enforce_peer_request_association`, which
   returns `Ok`, lines 173–179), `Router` forwards it (`router.rs` line 149), `ServerHandler`'s
   `handle_request` calls `initialize` with no handshake check (`handler/server.rs` lines 135–138),
   whose default stores the request's params, the version as sent, as peer info (line 384), and
   `set_peer_info` overwrites (`service.rs` lines 1049–1051); only the first handshake is followed
   by the overwrite with the negotiated version (`service/server.rs` lines 699–710). Later requests
   are then handled under the new version: `is_2026_07_28_or_later` (`handler/server.rs` lines
   88–92) selects the cache-hint fill or the legacy strip and also governs the `InputRequiredResult`
   gate (308–313) and the `RESOURCE_NOT_FOUND` mapping (328–332); `legacy_request`
   (`handler/server.rs` lines 132–133, through `uses_legacy_lifecycle`, `service.rs` lines 201–206)
   gates `ping` (143–149), `subscriptions/listen` (178–181) and `subscribe`/`unsubscribe` (216–233);
   the server's own requests to the client are checked by `RoleServer::enforce_outbound_request`
   (`service/server.rs` lines 54–69, called at `service.rs` line 895), and fail with -32600 without
   reaching the client once the version is 2026-07-28 or later; for non-inline sessions
   `client_info()` and `client_capabilities()` (`service.rs` lines 1267–1287) read the new params,
   which feeds the task gate of `tools/call` (`handler/server.rs` lines 235–237). Versions compare
   as strings (the derived `PartialOrd`, `model.rs` line 152), so any string from `"2026-07-28"` up
   counts as 2026-07-28 or later. Not specific to `Router`; outside RT01–RT03; for the owner's
   classification. Observed in a reviewer's scratch session: cache hints filled, `ping` -32601 and
   `peer.list_roots()` failing with -32600 after the second `initialize`; an `initialize` naming
   `1999-01-01` stored as given (legacy answers return, `roots/list` reaches the client); an
   arbitrary string (`zzz-not-a-version`) stored and treated as 2026-07-28 or later. The rest from
   reading.

Classification by the spec owner (human decision RTD11, 2026-12-13): items 1 and 5–8, with the
`resultType` half of RTSR-1 (the candidate finding RPS8), are bug H83 (medium severity); item 9 is
bug H84 (medium severity); item 3 is bug H85 (low severity); items 2 (RTSR-3) and 4 are recorded
behaviours, not bugs; the cache-hint half of RTSR-1 stays part of bug H58. See
`formal/docs/FINDINGS.md`. The item texts above are unchanged; H83 limits item 1's
`RESOURCE_NOT_FOUND` mapping to `prompts/get`: for `tools/call` the handler returns an error of
`call_tool` before the mapping (`handler/server.rs` line 238).

## `ToolRouter` externals (translation patch 25, targets TRR01–TRR17)

Measured and drafted at the translation stage (2026-12-14) under the human decisions TRRD1–TRRD4
(2026-12-14: TRRD1 scope Medium; TRRD2 `ToolRoute` opaque and the `HashMap`/`HashSet`/`Cow`/`prim`
models; TRRD3 the notifier as a ghost call counter, backed by patch-02 tests that count its calls;
TRRD4 a stable-sort model of `slice::sort_by` with its stated exception and the second
`dupNamespace` exemption of `scripts/lean_guard.py`; reviewed and signed off on 2026-12-14, TRRD9),
with Aeneas `nightly-2026.12.08-0a8562f`, Charon `0.1.338`, Rust `nightly-2026-11-25`. Targets, the
registration and visibility API of `ToolRouter<S>` in
`crates/rmcp/src/handler/server/router/tool.rs` (upstream lines at `7caec76`): TRR01 `new`
(389–391), TRR02 `Default::default` (350–359), TRR03 `add_route` (436–440), TRR04 `merge` (442–447),
TRR05 `remove_route` (456–458), TRR06 `has_route` (462–464), TRR07 `disable_route` (472–479), TRR07a
the private `notify_if_visible` (552–558), TRR08 `enable_route` (483–489), TRR09 `is_disabled`
(494–496), TRR10 `with_disabled` (503–506), TRR11 `set_notifier` (509–511), TRR12 `clear_notifier`
(513–515), TRR13 `list_all` (581–590), TRR14 `get` (596–601), TRR15 `Add::add` (604–614), TRR16
`AddAssign::add_assign` (616–623) and TRR17 `ToolRoute::name` (211–213); all eighteen translate
through `25-tool-router.patch` (hunks N1, N2, A, L, M; linkage `patch-25`: N1 changes the type
`ToolRouter`, so none is `ORIGINAL`). Not covered (TRRD1): `IntoIterator::into_iter` (its
`IntoValues` instance hits `subscriptions-2`), the `WithToolAttr` builders (Charon errors through
their bounds), `with_route`, `with_sync_tool`, `with_async_tool`, `bind_peer_notifier`,
`deferred_peer_notifier`, `call`, `Clone` and `Debug` of `ToolRouter`.

Models, in `formal/trusted/Rmcp/TypesExternal.lean` (section "Types of the `ToolRouter`
registration and visibility API") and `FunsExternal.lean` (section "`ToolRouter` registration and
visibility"), with their sources (`rust-src` of `nightly-2026-11-25`, hashbrown 0.17.1 as pinned by
the toolchain's `library/Cargo.lock`; the `prim` functions are the original expressions, moved by
patch 25) and the tests that back them (patch 02, mod `tool_router_boundary_tests`):

| Model | Source | Backed by |
|---|---|---|
| `ToolRoute S`: abstract over the `opaque` carrier `ExtModel.ToolRouteCarrier : Type → NonemptyType` (TRRD2) | `tool.rs` lines 158–163: `call: Arc<DynCallToolHandler<S>>` (Charon: coroutines, GATs; `aeneas-tool-router.md` Issue 7), `attr: Tool` | no target builds, calls or clones a route; `attr` only through `toolAttr` |
| `ExtModel.toolAttr` (opaque) and `prim::tool_attr` = `ok (toolAttr route)` (hunk A) | `&route.attr` (upstream `&self.attr.name` line 212, `&item.attr.name` line 437, `\|r\| &r.attr` line 600) | `trr_tool_route_name`, `trr_add_route_keys_by_name_and_replaces`, `trr_get_has_route_is_disabled` |
| `prim::Notifier`: the ghost counter `calls` (TRRD3); `prim::notifier` = `calls := 0`; `prim::notify` = `calls + 1` (hunks N1, N2) | `Notifier(Arc::new(f))` (upstream `Arc::new(f)`, line 510); `(notifier.0)()` (upstream `notifier()`, line 556) | the `AtomicUsize` counts of `trr_disable_route_notifies_when_visible`, `trr_enable_route_notifies_when_registered`, `trr_notifier_set_clear_and_clone`, `trr_with_disabled_hides_without_notifying`, `trr_merge_unions_and_replaces`, `trr_add_and_add_assign_merge`, `trr_key_and_attr_name_differ` (before/after each operation) |
| `prim::visible_tools`: the `toolAttr` of each entry whose `attr.name` (bytes) is in no element of `disabled`, in entry order (hunk L) | `map.values().filter(\|item\| !disabled.contains(&item.attr.name)).map(\|item\| item.attr.clone()).collect()` (upstream lines 582–587); `PartialEq for Cow` (`alloc/src/borrow.rs` lines 386–395) | `trr_list_all_sorted_and_visible`, `trr_key_and_attr_name_differ` (the filter is by the attr's name, not the key) |
| `prim::extend_names`: the `HashSet::insert` model folded over `other` (hunk M) | `disabled.extend(other)` (upstream line 443); `HashSet::extend` (`set.rs` lines 1232–1241), hashbrown `src/set.rs` 1291–1293 and `src/map.rs` 4867–4882 | `trr_merge_unions_and_replaces`, `trr_add_and_add_assign_merge` |
| `slice::sort_by`: stable insertion sort `ExtModel.sortBy` (TRRD4; exact for a total-preorder comparator, stated exception) | `alloc/src/slice.rs` lines 192–197 (`stable_sort(self, \|a, b\| compare(a, b) == Less)`), 871–876 | `trr_list_all_sorted_and_visible` (byte order of names, upper case before lower case, `""` first) |
| `Cow`: `Borrow::borrow`, `Ord::cmp`, `Hash::hash` (through the `Deref` model; exact) | `alloc/src/borrow.rs` lines 186–193, 375–383, 446–454 | the queries with `&str` (`has_route`, `get`, `enable_route`, `remove_route`) and the sort in the tests above |
| `HashMap::into_values`, `IntoValues::next` (exact up to the order) | `std/src/collections/hash/map.rs` lines 642–644, 2379–2385 | `trr_merge_unions_and_replaces` (the other's routes added, one replacing self's) |
| `HashMap::remove` (the first equal key; exact for distinct keys) | `map.rs` lines 1390–1396; hashbrown `src/map.rs` 1956–1965 | `trr_get_has_route_is_disabled` (remove keeps the disabled state; removing an absent name changes nothing), `trr_remove_route_does_not_notify` (the remaining names; no notifier call) |
| `HashSet::new` (`randomState`), `contains`, `remove` | `set.rs` lines 149–151, 806–812, 1081–1087; hashbrown `src/set.rs` 850–855, 1161–1166 | `trr_new_and_default_are_empty`, `trr_disable_route_notifies_when_visible`, `trr_enable_route_notifies_when_registered` (the `bool` results) |

The `Cow` models `Deref::deref` and `PartialEq<Cow>::eq` (earlier cycles) take their type arguments
in any universe since this cycle (`Type _`), because the translation of `ToolRouter<S>` (with
`S : Type _`) passes them instances at a universe variable; their bodies are unchanged (no semantic
change; approved with patch 25, human decision TRRD6). `Borrow::borrow` of `Cow` carries the
second `set_option linter.dupNamespace false in` of `FunsExternal.lean` (TRRD4;
`scripts/lean_guard.py`, `DUPNS`, with seven new selftest cases). Two new `opaque` constants
(`ToolRouteCarrier`, `toolAttr`; 55 in all), no axiom.

Translation runs (2026-12-14, Aeneas `nightly-2026.12.08-0a8562f`, Charon `0.1.338`, Rust
`nightly-2026-11-25`, scratch clone of `643d961` with these and the lead-owned changes):
`scripts/aeneas-translate.sh` exit 0 (1951 translated items, 593 `start_from` patterns matched, 449
of 449 `Type::method` patterns, 47 `_` globs; "all 655 targets defined in Funs.lean; no sorry", 637
before); `Funs.lean` sha256 `8e9bf6063aec2eec590b2830ce6f05daa83990d513ac96c032e20970a858f3e9`, the
new pin, with the two `initialize` exception lines of unchanged text, now at 10415 and 15422 (9824
and 14831 before). A second run leaves `Funs.lean`, `Types.lean`, the two templates and
`translation.json` byte-identical; so does a run without the TRR tests of patch 02. A run of
`643d961` itself (exit 0) reproduces its committed translation byte for byte and gives the templates
before this cycle. Against it, the External templates gain only what this section models: three
types (`IntoValues`, `prim::Notifier`, `ToolRoute`) and fifteen functions (`HashMap::remove`,
`into_values`, `IntoValues::next`, `HashSet::new`, `contains`, `remove`, `Borrow::borrow`,
`Ord::cmp` and `Hash::hash` of `Cow`, `slice::sort_by`, and the five `prim` functions); one existing
entry (`tool_name_validation::prim::issue_tool_name_warning`) moves, unchanged. Compared as
multisets of blocks (text between blank lines), `Funs.lean` gains exactly 28 blocks and loses none
(1214 before, 1242 after): the eighteen targets, `merge_loop` and `merge_loop.body`, the closure of
`list_all` (`call_mut`, `call_once` and their `FnMut`/`FnOnce` instances) and four `Cow` trait
instances (`Borrow`, `Eq`, `PartialEq`, `Hash`); `Types.lean` gains three (331 before, 334 after):
the structure `ToolRouter` (fields `map`, `transparent_when_not_found`, `disabled`,
`notifier : Option prim.Notifier`), the closure type of `list_all` (`Unit`) and the trait
declaration `MaybeSend` (the bound of `S`). Every other block is unchanged, but both files are
reordered: in `Types.lean` `ToolAnnotations`, `Tool` and `ToolNameValidationResult` move earlier,
before `ToolRouter`; in `Funs.lean` `ToolNameValidationResult::new`, `validate_tool_name` and
`validate_and_warn_tool_name` move earlier, before `add_route`, which calls the last.
`Add`/`AddAssign` call `merge`; every target has a real body (no `sorry`, no `axiom` in
`Funs.lean`/`Types.lean`). `lake build --wfail Defs Proofs Specs Rmcp RmcpExternal` exit 0; the
guards `sources`, `build-log`, `axioms` and `aeneas-archive` exit 0; `--check-deps` exit 0. Re-run
in translation review rounds 1, 2 and 3 (2026-12-14, with the TRR tests of each round): exit 0,
`formal/translation/` and the two templates byte-identical, `Funs.lean` matching its pin.

Tests (patch 02, mod `tool_router_boundary_tests` of `router/tool.rs`, 21 `trr_*` tests; they use
only the public API and the pub fields `map`, `transparent_when_not_found` and `ToolRoute::attr`
(read and written), so they compile and run with and without patch 25; the patch 02 header lists
each). 1082 library tests pass on the copy with patches 01–24 and the TRR tests and on the copy with
patches 01–25 (2026-12-14, translation review round 3; 1061 before the TRR tests). Mutation check
(patch 02 header): 18 mutants of the lines patch 25 adds or of the functions it changes (N1 two, N2
three, A three, L seven, M three); in review round 1 two that make `remove_route` call the notifier
(H85; they survived the twelve tests of the first draft); in review round 2 reviewer a's five (T1,
T2: `visible_tools` drops `_meta` or every optional field of the clone; T3: the filter compares
names ignoring ASCII case; T4: `disable_route` notifies after the insert; T5: `get` hides a route
with `_meta`), which survived the thirteen tests of round 1; in review round 3 the reviewers' five
(M1: `visible_tools` keeps one tool per name; M5: `merge` skips the names disabled in self; M10:
`ToolRoute::name` trims the name; MB1: `merge` inserts the other's routes under their keys; MB2:
`list_all` drops tools of equal names), which survived the seventeen tests of round 2, each killed
by one of the four tests of round 3 alone (TRRD7); all 30 killed, none equivalent. clippy: 29 and 51
warnings (dev and test profile) on the copies before the TRR tests, with them, and with patch 25,
none in `router/tool.rs`; patch 25 adds no `#[allow]`.

Linkage: TRR01–TRR17 (with TRR17 `ToolRoute::name`) are dropped from the unmodified-source run
(`patch25` of `scripts/check-original-linkage.sh`, `PATCH25_TARGETS` of
`scripts/aeneas-translate.sh`): hunk N1 changes the type `ToolRouter`, so none is `ORIGINAL`;
`ToolRoute` joins `SDK_OPAQUE` (TRRD2). `scripts/check-original-linkage.sh` exit 0 (2026-12-14, on
the committed scratch clone; unmodified-source run with 455 Phase 2 start points, 366 of 366
`Type::method` patterns, "all 469 targets defined"; 3301 constants and 137 externals of the
unmodified-source translation compared with the committed one; 59 generated instances of
committed-only types; rerun with the same counts in translation review rounds 2 and 3). Negative
check (2026-12-14): with TRR17 `ToolRoute::name` left in the ORIGINAL set (dropped from `patch25`),
the script exits 1: Aeneas "Unexpected error" at `handler/server/router/tool.rs` 212:8-212:23 (the
error hunk A avoids), "translation of the unmodified source failed". Controls
(`scripts/linkage/controls.py`): 98 of 98 (translation review rounds 1 to 3), with two changes to
group D. The case "the two blocks in the other order refused" found the `InputRequest` and
`Extensions` blocks adjacent in the committed template; the blocks of `prim::Notifier` and
`ToolRoute` now lie between them, so the swap is written as two edits (96 of 97 before the edit, 97
of 97 after it, first draft). The new case "a ToolRoute block refused" (finding TTb-3) adds the
block Aeneas emits for `ToolRoute` from the unmodified source (`handler/server/router/tool.rs` lines
159:0-163:1) on both sides of the types template; since translation review round 2 (finding TUa) it
is added before `InputRequest`, so the refusal names `tool.rs` (after `InputRequest` it named
`mrtr.rs`, as for any third block), and the case expects that message. Negative runs (translation
review round 3, 2026-12-14, scratch copies of the script with the linkage directory of the passing
run): with the block put first in the single allowed list of `SDK_EXTERNAL` (v1), 87 of 98: the
ToolRoute case fails, and so do 10 positive cases, whose templates hold only the `InputRequest` and
`Extensions` blocks; with the block allowed as an alternative (the list with it first, or the list
without it; v2), 97 of 98, only the ToolRoute case failing.

### Observations for the owner (patch 25)

Recorded at translation, before the statements were drafted, for the owner's classification (the
classification follows the items). Citations are upstream lines of `handler/server/router/tool.rs`
at `7caec76`. Each item is marked "from reading" or "from a test" (a patch-02 test that pins it).

- **O1.** `list_all` filters by the route's `attr.name` (`!self.disabled.contains(&item.attr.name)`,
  line 585), while `has_route` (462–464), `is_disabled` (494–496), `get` (596–601),
  `disable_route`'s visibility check and the notification (`notify_if_visible`, 552–558) use the map
  key. `add_route` keys each route by its `attr.name` (436–440), so the two agree for routes added
  through the API as long as no `attr.name` is changed afterwards through `map`; through the public
  field `map` (line 327) a route can be stored under a key other than its name, and then disabling
  the name hides it from `list_all` but not from `get`, `has_route` or `call` (which also checks the
  key, lines 564–571), with no notification, while disabling the key hides it from `get` and
  `has_route` but `list_all` still lists it. From a test (`trr_key_and_attr_name_differ`), except
  `call` (from reading). Two more consequences, from a test (translation review round 3, TRRD7):
  `merge` (442–447), and through it `Add` (610–613) and `AddAssign` (620–622), re-keys the other
  router's routes by their `attr.name` (it calls `add_route`, 436–440, on each value of
  `other.map`), so a route stored there under another key ends up under its name and silently
  replaces a route of self with the same name (`trr_merge_rekeys_by_attr_name`, for `merge` only;
  corrected on 2026-12-16: through `Add` and `AddAssign` from reading, lines 611 and 621, proved
  about the patched copy by TRR15 and TRR16); and `list_all` lists each route of a repeated
  `attr.name`, so a `tools/list` answer can carry the same name more than once
  (`trr_list_all_lists_routes_of_equal_names`: names `["n", "n"]`; `disable_route("n")` hides both;
  the `tools/list` step from reading, `router.rs` 119–124). Also from a test: `merge` registers the
  other router's routes whose name is disabled (in self or in the other router); they stay hidden
  until `enable_route`, as the doc comment of `remove_route` (lines 449–455) documents
  (`trr_merge_keeps_routes_of_disabled_names`). Also from a reviewer's scratch probe (not a
  repository test): `list_all` advertises each route's `attr` (581–590) while `call` looks up the
  requested name as a map key (564–571), so a `tools/call` of an advertised name can run the handler
  of another route, listed under another name.
- **O2.** `merge` (442–447), and through it `Add` (610–613) and `AddAssign` (620–622), takes the
  other router's disabled names and routes but drops its `notifier` and
  `transparent_when_not_found`: the result keeps self's callback (or none) and self's flag. From
  tests: `trr_merge_unions_and_replaces` for `merge`; `trr_add_and_add_assign_merge` for `+` (the
  other router's routes and disabled name taken, self's notifier kept) and `+=` (its routes taken,
  self's notifier kept). From reading, lines 611 and 621, and proved about the patched copy by TRR15
  and TRR16 (corrected on 2026-12-16): that both keep self's flag and drop the other router's
  notifier and flag, and that `+=` takes its disabled names.
- **O3.** `disable_route` calls the notifier before it inserts the name into the disabled set
  (lines 474–478), `enable_route` after it removes the name (484–487): a callback that inspected
  the router synchronously would see the old state on disable and the new state on enable. The SDK's
  callbacks (`bind_peer_notifier`, lines 519–529; `deferred_peer_notifier`, 532–550) only spawn a
  task that sends `notifications/tools/list_changed`, and the router is mutably borrowed during the
  call. From reading.
- **O4.** `with_disabled` (503–506) inserts the name like `disable_route` but never calls the
  notifier, also when it hides a visible tool of a router that has one. From a test
  (`trr_with_disabled_hides_without_notifying`).
- **O5.** The SDK's own callbacks can panic: both call `tokio::spawn` (lines 523 and 542, the second
  once the peer slot is filled), which panics when called from a thread outside a Tokio runtime
  (tokio 1.54.2, as resolved on 2026-12-14 (not pinned; cited only for a stated exception, no model
  relies on it), `src/task/spawn.rs` lines 101–103 and 211–214). In `disable_route` the call
  precedes `self.disabled.insert(name)` (lines 476–478), so a `disable_route` called from a thread
  outside a Tokio runtime on a router with an SDK notifier bound (`bind_peer_notifier`, or the
  deferred notifier of `Router::new` once a peer is bound) panics before the insert and leaves the
  tool enabled; in `enable_route` the call follows the removal (484–486), so the tool is enabled
  when the panic occurs. The model's `notify` is always `ok` (stated exception, `TRUSTED_BASE.md`,
  bullet "`ToolRouter` registration and visibility", item (1)). From a test for the state a
  panicking callback leaves (`trr_panicking_notifier_on_disable_leaves_tool_enabled`,
  `trr_panicking_notifier_on_enable_leaves_tool_enabled`, with a callback that panics; added in
  translation review round 2, findings TUa-1, TUb-7); from reading for the panic of the SDK's
  callbacks outside a runtime (translation review round 1, finding TTa-2).

The TRR tests also pin the classified bugs H70 (a later route of the same name replaces the earlier
one, invalid names registered and listed: `trr_add_route_keys_by_name_and_replaces`,
`trr_merge_unions_and_replaces`) and H85 (`add_route`, `remove_route`, `merge`, `Add` and
`AddAssign` make no notifier call: the counts of `trr_add_route_keys_by_name_and_replaces`,
`trr_remove_route_does_not_notify` (added in translation review round 1, findings TTa-1 and TTb-1:
no call when `remove_route` removes a visible tool, an absent name or a disabled tool),
`trr_merge_unions_and_replaces`, `trr_add_and_add_assign_merge`); `formal/docs/FINDINGS.md` cites
these tests under H85.

Classification by the spec owner (human decision TRRD10): O1 is bug H87 (low severity), with the
re-keying and shadowing by `merge`, the repeated names of a `tools/list` answer, the removal by key
of `remove_route` (TRR05, TRRD14 (2)) and an advertised name running the handler of another route;
O5 is bug H88 (low severity); O2, O3 and O4 are recorded behaviours, not bugs. See
`formal/docs/FINDINGS.md`. Found at the spec stage (module docstring of
`specs/Specs/Handler/Server/Router/Tool.lean`) and classified by the spec owner (human decision
TRRD17, 2026-12-15): TRRSR-1, related to O2 (cross-reference H85), `a + b` keeps the left operand's
notifier, is a recorded behaviour, with O2–O4; TRRSR-2, related to O1, the relative order of listed
tools with equal names follows the hash table, is part of bug H87. O1's case of a tool hidden by
disabling its name makes no notifier call, so the router sends no
`notifications/tools/list_changed`; an application can still send it itself with
`Peer::notify_tool_list_changed` (`service/server.rs` line 957, in `impl Peer<RoleServer>`). The
item texts above are unchanged, except for the clauses marked in O1 and O2.

**Known gap: the stored key and the stored name** (human decision PRRD13, 2026-12-16; patch 02 stays
as signed off). That replacing a route keeps the stored key of `map` (`HashMap::insert`; TRR03,
TRR04, TRR15, TRR16, through `keyFor`, `insertRoute` and `mergeEntries`) and that adding an equal
name to `disabled` keeps the stored one (`HashSet::insert`, also through `extend`; TRR04, TRR07,
TRR10, TRR15, TRR16) is pinned by no patch-02 test. Found by the two records reviewers of the
`PromptRouter` cycle: a mutant of `add_route` that replaces the stored key passes the 21 `trr_*`
tests (both reviewers) and the whole library suite (one reviewer), and so do mutants of
`disable_route` and `with_disabled`, and of `extend_names`, that replace the stored name (the same
one reviewer, whole suite). The two texts are equal; only `Cow::Borrowed` against `Cow::Owned`
differs. The evidence is the std documentation (`std/src/collections/hash/map.rs` lines 1308–1311;
`set.rs` lines 1016–1018: "the set is not modified: original value is not replaced, and the value
passed as argument is dropped") and, for the key, one reviewer's test outside the repository (a
`Cow::Owned` name added onto a `Cow::Borrowed` key), which passes on the real code and fails on the
mutant; in the follow-up review, tests outside the repository on the unmodified crate showed the
stored name kept by `disable_route`, `with_disabled` and `merge`, and failed on the mutants. The
same gap of `PromptRouter`: PRRD10, next section.

## `PromptRouter` externals (translation patch 26, targets PRR01–PRR12)

Measured and drafted at the translation stage (2026-12-15, with Aeneas `nightly-2026.12.08-0a8562f`,
Charon `0.1.338`, Rust `nightly-2026-11-25`) under the human decisions PRRD1–PRRD3 (2026-12-15:
PRRD1 scope PRR01–PRR12; PRRD2 `PromptRoute` opaque with the opaque projection `ExtModel.promptAttr`
and the models of `From<String> for Cow<str>`, `prim::prompt_attr` and `prim::all_prompts`; PRRD3
patch 26, the `prr_*` tests and the linkage-script entries to translation review), reviewed in
rounds 1–3 and a follow-up review, and **signed off on 2026-12-16** (PRRD4 the patch and its tests;
PRRD5 the trust base of PRRD2). The 15 statements of PRR01–PRR12 were signed off on 2026-12-16
(PRRD8, with the limits of PRRD9) and are proved. Targets, the registration API of `PromptRouter<S>`
in `crates/rmcp/src/handler/server/router/prompt.rs` (upstream lines at `7caec76`): PRR01 `new`
(144–148), PRR02 `Default::default` (115–121), PRR03 `add_route` (158–160), PRR04 `merge` (162–166),
PRR05 `remove_route` (168–170), PRR06 `has_route` (172–174), PRR07 `list_all` (191–195), PRR08
`Add::add` (198–208), PRR09 `AddAssign::add_assign` (210–217), PRR10 `PromptRoute::name` (64–66),
PRR11 `with_route` (150–156) and PRR12 the identity `IntoPromptRoute` of `PromptRoute` (85–92).
PRR03, PRR04, PRR07–PRR11 translate through `26-prompt-router.patch` (hunks A, L; linkage
`patch-26`: PRR03 and PRR10 contain hunk A, PRR07 hunk L, PRR04 and PRR11 call `add_route`, PRR08
and PRR09 call `merge`); PRR01, PRR02, PRR05, PRR06 and PRR12 translate from the unmodified source
with `PromptRoute` opaque (linkage `ORIGINAL`). Not covered (PRRD1): `PromptRoute::new` and
`new_dyn` and the `IntoPromptRoute` impls of `(P, H)` and of the `#[prompt]` adapter (Charon: GATs,
coroutines, through the type of the field `get`), `IntoIterator::into_iter` (`subscriptions-2`),
`Clone` of `PromptRouter` and of `PromptRoute` (hunk C, measured and not adopted: the linkage check
fails), the async `get_prompt`, and `Debug`.

Models, in `formal/trusted/Rmcp/TypesExternal.lean` (section "Types of the `PromptRouter`
registration API") and `FunsExternal.lean` (section "`PromptRouter` registration API"), with their
sources (`rust-src` of `nightly-2026-11-25`; the `prim` functions are the original expressions,
moved by patch 26) and the tests that back them (patch 02, mod `prompt_router_boundary_tests`):

| Model | Source | Backed by |
|---|---|---|
| `PromptRoute S`: abstract over the `opaque` carrier `ExtModel.PromptRouteCarrier : Type → NonemptyType` (PRRD2) | `prompt.rs` lines 9–14: `get: Arc<DynGetPromptHandler<S>>` (Charon: coroutines, GATs; `aeneas-prompt-router.md` Issue 3), `attr: Prompt` | no target builds, calls or clones a route; `attr` only through `promptAttr` |
| `ExtModel.promptAttr` (opaque) and `prim::prompt_attr` = `ok (promptAttr route)` (hunk A) | `&route.attr` (upstream `&self.attr.name` line 65, `item.attr.name` line 159) | `prr_prompt_route_name`, `prr_add_route_keys_by_name_and_replaces` |
| `prim::all_prompts`: the `promptAttr` of every entry, in entry order (hunk L) | `map.values().map(\|item\| item.attr.clone()).collect()` (upstream line 192); `HashMap::values` (`std/src/collections/hash/map.rs` lines 576–578); the derived `Clone` of `Prompt` (`model/prompt.rs` line 10) | `prr_list_all_sorted_by_name_bytes`, `prr_list_all_returns_the_whole_prompt`, `prr_list_all_keeps_empty_values_and_element_order`, `prr_list_all_byte_order_and_many_routes`, `prr_list_all_lists_routes_of_equal_names`, `prr_key_and_attr_name_differ` |
| `From<String> for Cow<str>` = `Cow::Owned s` (exact) | `alloc/src/string.rs` lines 3486–3488 | `prr_long_names_and_owned_keys` (the key is `Cow::Owned`), `prr_add_route_keys_by_name_and_replaces` (the key is the name, byte for byte) |

The other externals the targets reach are earlier models, unchanged (the callees of the PRR blocks
of `Funs.lean`): `HashMap::new` (R15), `insert`, `contains_key` and `remove` (with `Cow<str>` keys
and `str` queries since patch 25), `into_values` and `IntoValues::next` (patch 25), `slice::sort_by`
(the stable sort of patch 25, TRRD4; `list_all` compares `String` names by `Ord::cmp`, a total
order), the `Cow` instances (`Borrow`, `Hash`, `Eq`), the `Clone`, `Deref` and `Ord` (`cmp`) of
`String`, the `Eq`, `Hash` and `ToOwned` of `str`, and the `BuildHasher` of `RandomState`; and,
from the Aeneas library, `Vec::deref_mut` and `Into` through `From` (`core.convert.IntoFrom`).
`HashMap::get` is reached only by the async `get_prompt`, which is not covered. Two new `opaque`
constants (`PromptRouteCarrier`, `promptAttr`; 57 in all), no axiom.

Translation runs (2026-12-15, Aeneas `nightly-2026.12.08-0a8562f`, Charon `0.1.338`, Rust
`nightly-2026-11-25`, the scratch clone of `1c09971` with these and the lead-owned changes):
`scripts/aeneas-translate.sh` exit 0 (1977 translated items, 605 `start_from` patterns matched, 457
of 457 `Type::method` patterns, 47 `_` globs; "all 667 targets defined in Funs.lean; no sorry", 655
before); `Funs.lean` sha256 `79779d1dc9ec3c30a31771a5477fb85754afb06ce15c4e26a1694bcbd36a8fea`, the
new pin, with the two `initialize` exception lines of unchanged text, now at 10710 and 15717 (10415
and 15422 before). A second run leaves `Funs.lean`, `Types.lean`, the two templates and
`translation.json` byte-identical; so do the run with the nine `prr_` tests of the scout draft and
the runs with the eleven of the fix round of translation review round 1 and with the 19 of the fix
round of round 2 (2026-12-15). A
run of `1c09971` itself (exit 0) reproduces its committed translation byte for byte and gives the
templates before this cycle. Against it, the External templates gain only what this section models:
one type (`PromptRoute`, 52 blocks before, 53 after) and three functions (`From<String> for
Cow<str>`, `prim::prompt_attr`, `prim::all_prompts`; 340 before, 343 after); none is lost or moved.
Compared as multisets of blocks (text between blank lines), `Funs.lean` gains exactly 19 blocks and
loses none (1242 before, 1261 after): the twelve targets, `merge`'s loop and loop body, the closure
of `list_all`'s `sort_by` (`call_mut`, `call_once` and their `FnMut`/`FnOnce` instances) and the
std instance block of `From<String>` for `Cow<'a, str>`
(`alloc.borrow.CowAStrString.Insts.CoreConvertFromString`, which `add_route` uses); the twelve
targets include PRR12, the identity `into_prompt_route`, as a method block (Aeneas emits no
instance block of `IntoPromptRoute` for `PromptRoute`); `Types.lean` gains three (334 before, 337
after): the structure `PromptRouter` (field `map`), the closure type of `list_all` and the trait
`IntoPromptRoute`. `Add`/`AddAssign` call `merge`, `with_route` calls `add_route`; every target has
a real body (no `sorry`, no `axiom` in `Funs.lean`/`Types.lean`). `lake build --wfail Defs Proofs
Specs Rmcp RmcpExternal` exit 0; the guards `sources`, `build-log`, `axioms` and `aeneas-archive`
exit 0; `--check-deps` exit 0.

Tests (patch 02, mod `prompt_router_boundary_tests` of `router/prompt.rs`, 19 `prr_*` tests; they
use only the public API and the pub fields `map` (read, iterated and written) and
`PromptRoute::attr` (read and written), so they compile and run with and without patch 26; the patch
02 header lists each). Nine were drafted at the scout stage; the tenth
(`prr_list_all_returns_the_whole_prompt`) and the `" a b "` and `" x "` checks were added at the
translation stage; in the fix round of translation review round 1 (lead decision, finding PT-1) the
eleventh (`prr_title_and_long_names_are_not_keys`, reviewer b) and reviewer a's checks (a second
argument and icon, `name()` and the lookups against a title that differs from the name, `+=` with an
equal name, `remove_route("A")`, a merged route `""`) were adopted as AI-drafted reviewer proposals,
marked so in their comments, and two checks were added for reviewer a's surviving mutants K8 (a
title and an icon on the route of the identity `into_prompt_route`) and K10 (the whole attr of a
merged route). In the fix round of translation review round 2 (lead decision, findings PT2-1, PT2-2)
eight tests were adopted from both reviewers' AI-drafted proposals, adapted to the module's helpers
with overlapping checks merged and marked so in their comments:
`prr_list_all_keeps_empty_values_and_element_order`, `prr_list_all_orders_by_attr_name_not_by_key`,
`prr_keyed_route_removed_by_key_kept_by_add_route_rekeyed_by_merge`,
`prr_list_all_lists_equal_prompts_under_two_keys`, `prr_with_route_keeps_the_whole_attr`,
`prr_long_names_and_owned_keys`, `prr_list_all_byte_order_and_many_routes` and
`prr_list_all_is_stable_for_equal_names`. 1101 library tests pass on the copy with patches 01–25 and
the PRR tests and on the copy with patches 01–26 (2026-12-15; 1082 before the PRR tests, 1092 with
ten, 1093 with eleven).

Mutation check (patch 02 header, "PRR tests"; each mutant alone, non-test code only, the 19 tests,
fix round of translation review round 2): 75 mutants run, 66 distinct by their descriptions (M1 =
K3, M2 = K2, M10, C1 and C2 = three of the translation stage, `merge` keeping self's route,
`list_all` without the sort and `add_route` keying by the trimmed name; N1 = J17, N3 = J9, N6 = J12,
N15 = J6; N8 differs from the translation stage's `merge` inserting the other's routes under their
keys only in whether a key equal to the name is `Cow::Borrowed` or `Cow::Owned`), all killed, none
equivalent. In round 1 the 11 tests killed 45 of the then 46 distinct mutants and M9 was recorded as
equivalent; that claim was wrong (finding PT2-1) and is withdrawn. Until round 3 this record said 72
distinct (and 46 of 47 for round 1), which missed six repeats (finding PT3-1). The runner's logs of
the fix round were lost; in round 3 the two reviewers ran the sets again between them, all killed
(the translation stage's 26, K0–K10 and the J set reconstructed from these descriptions).

Outside these sets the same reviewers tried further mutants, and 13 that change behaviour pass the
19 tests (confirmed in the follow-up review of round 3, 2026-12-16): `add_route` replacing the
stored key of an equal name or dropping NUL from the key; `name()` trimming control characters;
`all_prompts` cutting the description to 1024 characters, keeping at most 128 entries or dropping
the icons' `sizes`; `list_all` comparing only the first 64 bytes of the names; `remove_route`
trimming the end of the name; `has_route` ignoring a trailing NUL; `+=` keeping the other's keys,
always or only into an empty router; `with_route` or `merge` re-keying self's routes by their names.
"All killed" speaks of the 75 only; none of the 13 shows a hunk or a model to be wrong.

| Set | Mutants | Result | Passed the ten tests of the translation stage |
|---|---|---|---|
| Translation stage | 26: A seven (`PromptRoute::name` returns `""` or the trimmed name; `add_route` keys by `""`, the trimmed name, the lower-cased name or the description, or keeps the earlier route of a name), L fourteen (`all_prompts` returns an empty vector, drops the description, `_meta`, `arguments`, `title` or `icons` of the clone, keeps one prompt per name, takes the names from the map keys, skips empty names or keeps only the first entry; `list_all` without the sort, sorted in reverse, ignoring case, or by length first), 5 in code patch 26 does not change (`merge` inserting the other's routes under their keys or keeping self's route; `remove_route` doing nothing; `has_route` ignoring ASCII case; the identity `into_prompt_route` clearing the description) | 26 killed | none (six had passed the nine tests of the scout draft) |
| Reviewer b (M1–M12) | `add_route` keys by the title; `name()` returns the title, is truncated to 16 bytes, lower-cased or ASCII-only; `list_all` sorts by title first; `add_route` keys by the name truncated to 64 bytes; `all_prompts` clears the title of prompts without a description; `list_all` with `sort_unstable_by` (M9); `merge` keeps self's route; `remove_route` trims the name; `has_route` also matches attr names | 12 killed (M9 by `prr_list_all_is_stable_for_equal_names`) | M1–M6, M8, M9, M11 |
| Reviewer a (K0–K10) | K0 (control) `Add` with the operands swapped; K1 `+=` with the left operand winning; K2 `name()` returns the title; K3 `add_route` keys by the title; K4 `remove_route` ignoring ASCII case; K5, K6 `all_prompts` keeping only the first argument or icon; K7 `merge` skipping empty names; K8 the identity `into_prompt_route` clearing title and icons; K9 `add_route` dropping the icons; K10 `merge` dropping the other's arguments | 11 killed | K1–K8, K10 |
| Round-2 reviewer a (J1–J9, J12–J14, J16, J17; J10, J11, J15 not in the set) | J1–J3 `all_prompts` turning `Some(vec![])` arguments, a description `Some("")` or `Some(vec![])` icons into `None`, J4 sorting each prompt's arguments, J5, J6 turning an empty `_meta` or a title `Some("")` into `None`; J7 onwards: `list_all` ordered by key; `add_route` also evicting other keys' routes of the same name; `name()` truncated to 64 bytes; `remove_route` only when the attr name equals the key; J13 (control) `has_route` only then; `with_route` dropping title and icons; `merge` into an empty router taking the other map unchanged; `add_route` keying by a leaked `Cow::Borrowed` | 14 killed | all but J13 (passed the eleven tests of round 1, reviewer a's measurement) |
| Round-2 reviewer b (C1, C2, N1–N8, N11, N15; N9, N10, N12–N14 not in the set) | C1, C2 (controls) `list_all` without the sort, `add_route` keying by the trimmed name; `add_route` keying by a leaked `Cow::Borrowed`; `list_all` by UTF-16 code units; `name()` truncated to 64 bytes; `all_prompts` keeping at most 8 entries; the identity `into_prompt_route` dropping `_meta` and arguments; `remove_route` only when the key equals the attr name; `list_all` deduplicating; `merge` keeping the other's key when it differs from the name; `with_route` skipping the empty name; `all_prompts` turning an empty title into `None` | 12 killed | N1–N7, N11, N15 (passed the eleven tests of round 1, reviewer b's measurement) |

M9 (`list_all` with `sort_unstable_by`) is killed by `prr_list_all_is_stable_for_equal_names`: the
field `map` is pub (upstream line 112), so a test reads the order in which line 192's chain sees the
values and compares `list_all` with the stable sort by name of that order (ten fresh maps of 60
routes under distinct keys with three names). The test relies on two iterations of an unchanged std
`HashMap` yielding the same order, which holds for the pinned std and hashbrown but is not a
documented guarantee. What stays true: under the order rule (rule "`HashSet` order" of
`TRUSTED_BASE.md`) no Lean statement uses the order of prompts of equal names, and the model of
`all_prompts` is exact only up to the order of the association list and the clone of each `Prompt`.

**Known gap: the stored key** (human decision PRRD10, 2026-12-16; patch 02 stays as signed off).
That replacing a route keeps the stored key of the map is pinned by no patch-02 test: the first of
the 13 surviving mutants above, `add_route` replacing the stored key of an equal name, passes the 19
tests. The model of `HashMap::insert` keeps it, and the statements of PRR03, PRR04, PRR08, PRR09 and
PRR11 (`keyFor`, `insertRoute`, `mergeEntries`, `IsMergeOf`) conclude it. The evidence is: (1) the
std documentation of `HashMap::insert` (`std/src/collections/hash/map.rs` lines 1308–1311: "If the
map did have this key present, the value is updated, and the old value is returned. The key is not
updated, though"), and the code it calls (`hashbrown` 0.17.1, `src/map.rs` lines 1806–1822: an
occupied bucket has only its value replaced); (2) runs by the reviewers of the specification stage
(2026-12-16), outside the repository: in round 2 one reviewer compared the definitions, written in
Rust, with the code on 200,000 random cases, once on the unmodified crate and once on the patched
copy (38,305 of them `add_route` onto a `Cow::Borrowed` key), the other on runs of 100,000 random
cases on the unmodified crate (rerun by the lead with the seeds 1, 3 and 5: exit 0 each, 300,000
merges per run), and in the follow-up review small tests on the unmodified crate. The runs that put
a route onto a `Cow::Borrowed` key tell it from the new `Cow::Owned` key, and there the stored key
never changed. In the records review both reviewers repeated such runs with programs of their own,
with the same result, and a mutant of `add_route` that replaces the key failed them. They ran on
macOS (aarch64), not on the translated target, with the features `server` or `server` and `client`
only; their programs are not in the repository.

clippy: 29 and 51 lines starting with "warning" (28 and 50 warnings; dev and test profile) on the
copies with patches 01–25 and the PRR tests and with patches 01–26 (the counts of the TRR stage,
unchanged by the fix rounds), none in `router/prompt.rs`; patch 26 adds no `#[allow]`.

Linkage: PRR03, PRR04, PRR07–PRR11 are dropped from the unmodified-source run (`patch26` of
`scripts/check-original-linkage.sh`, `PATCH26_TARGETS` of `scripts/aeneas-translate.sh`), with the
new opaque entry `…::router::prompt::prim`; PRR01, PRR02, PRR05, PRR06 and PRR12 stay start points
(`ORIGINAL`). `PromptRoute` joins `SDK_OPAQUE` (PRRD2), and, as those five reach it, its
abstract-type block (`handler/server/router/prompt.rs` lines 10:0-14:1) is the third allowed block
of `SDK_EXTERNAL`, between `InputRequest` and `Extensions` (Aeneas's order).
`scripts/check-original-linkage.sh` exit 0 (2026-12-15, on a committed clean scratch clone of this
tree; unmodified-source run with 460 Phase 2 start points, 369 of 369 `Type::method` patterns, "all
474 targets defined" (455, 366 and 469 recorded at patch 25: the five `ORIGINAL` PRR start points);
"TypesExternal_Template.lean: 3 allowed SDK block(s) of SDK_EXTERNAL"; 3328 constants and 144
externals of the unmodified-source translation compared with the committed one; 59 generated
instances of committed-only types; 6 std trait instances equal up to committed-only fields). The
text step lists 8 std trait instances; the one new since patch 25 is the `Eq` of `Cow`
(`alloc.borrow.Cow.Insts.CoreCmpEq`), which PRR05 and PRR06 bring to the unmodified side. The
committed block alone sets `assert_fields_are_eq`; as the instance has parameters, the script does
not decide that field (its log: "differs from the default of the unmodified side (the env0 value is
not closed)") and accepts it because no definition of env0 or of the external models projects it.
That branch was accepted for `Ord::min` of `String` (YD5) and, as an extension, of `str` (JD4); its
use for the `Eq` of `Cow` is new and was accepted on 2026-12-16 as a further extension (PRRD6). Two
reviewers compared the two dumps and found the elaborated instances identical.
Negative check (2026-12-15): with PRR10 `PromptRoute::name` left in the ORIGINAL set (dropped from
`patch26`, committed in the scratch clone), the script exits 1: Aeneas "Unexpected error" at
`handler/server/router/prompt.rs` 65:8-65:23 (the error hunk A avoids), "aeneas exited with 1",
"translation of the unmodified source failed". Controls (`scripts/linkage/controls.py`): 103 of 103,
with five new cases in group D (the `PromptRoute` block missing, with other source lines, with
another type, after `Extensions`, and in the functions template, each refused). The committed
`PromptRoute` block cites the lines of the patched copy (28:0-32:1), so `tmpl_case` now also takes
an edit for one side only and each case edits each side's own block; the first draft, with the same
edit on both sides, gave 98 of 103 (the five new cases did not find the block on the committed
side). Negative run (2026-12-15, the scratch clone's linkage script with the `PromptRoute` block
removed from `SDK_EXTERNAL`, the linkage directory of the passing run): 92 of 103: the ten positive
cases (nine of group A and the accepted case of group D, whose templates hold the three blocks)
fail, and so does "the PromptRoute block missing refused" (then accepted). In the fix round of
translation review round 1 (finding PT-7) three cases were renamed to say what they test ("a fourth
SDK block refused", "the blocks without InputRequest refused", "the blocks without Extensions
refused"), with the group-D docstring and the comment of `SDK_EXTERNAL`, no change of logic; the
controls and the negative run give the same counts (103 of 103; 92 of 103).

### Observations for the owner (patch 26)

Recorded at translation, before the statements were drafted, for the owner's classification (public
as usual, human decision PRRD7; classified after the proofs, human decision PRRD12, below). Numbered
as in the scout's list (O1–O10), with one added at the translation stage (O11). Citations are
upstream lines of `handler/server/router/prompt.rs` at `7caec76` (blob `509fb42`) unless stated;
`router.rs` is `handler/server/router.rs` at `7caec76`. Each item is marked "from reading" or "from
a test" (a patch-02 test that pins it).

- **O1.** Silent replacement and no name validation. `add_route` inserts with `HashMap::insert`
  (line 159), so a later route of the same name replaces the earlier one with no error, no log and
  no return value, on every registration path: `with_route` (154), `merge` (163–165), `Add` (205),
  `AddAssign` (215), and `Router::with_prompt` and `with_prompts` (`router.rs` 58–71). No name is
  validated and none is warned about, unlike `ToolRouter::add_route` (`router/tool.rs` 436–440,
  which calls `validate_and_warn_tool_name`, a warning only): `""`, `"bad name"`, `" x "` (kept
  with its spaces, so `has_route("x")` is false), a 200-byte name and the homoglyph
  `"t\u{43e}\u{43e}l"` (Cyrillic о) are registered and listed. From a test
  (`prr_add_route_keys_by_name_and_replaces` for `add_route`, `prr_with_route` for `with_route`,
  `prr_merge_unions_and_replaces` for `merge`, `+` and `+=`, `prr_title_and_long_names_are_not_keys`
  for a 30-byte non-ASCII name and a title that is not the key); the `Router` paths and the
  comparison with `ToolRouter` from reading.
- **O2.** Map key versus `attr.name`. Through the public field `map` (line 112) a route can be
  stored under a key other than its `attr.name`. `list_all` lists the `attr` (line 192, so the name
  `"n"`), while `has_route` (172–174), `remove_route` (168–170) and the lookup of `get_prompt` (line
  180) use the key (`"k"`): `has_route("n")` is false, `remove_route("n")` removes nothing and
  `remove_route("k")` removes the route; if another route is stored under the key `"n"` (clause
  added at the specification stage, after PRRD7), `has_route("n")` is true because of that route
  (from the test `prr_keyed_route_removed_by_key_kept_by_add_route_rekeyed_by_merge`) and
  `remove_route("n")` removes it, while the listed `"n"` stays (from reading); `list_all` sorts by
  the attr names, not by the keys; an `add_route` of a route named `"n"` adds a second entry and
  leaves the one keyed `"k"` (158–160). `merge` (162–166), and through it `Add` and `AddAssign`,
  re-keys the other router's routes by their `attr.name` (it calls `add_route` on each value of
  `other.map`), so such a route ends up under its name, also when merged into an empty router, and
  silently replaces a route of self with that name. Through `Router`, a `prompts/get` checks
  `has_route` (`router.rs` line 127) and otherwise falls to the service's own handler (`router.rs`
  137–139): the advertised `"n"` does not reach this route, while `"k"`, which is not advertised,
  runs it. The same shape as bug H87 of `ToolRouter`. From a test (`prr_key_and_attr_name_differ`:
  listing, `has_route`, `remove_route("n")`, `merge` into a router with `"n"`;
  `prr_keyed_route_removed_by_key_kept_by_add_route_rekeyed_by_merge`: removal by `"k"`,
  `add_route`, `merge` into an empty router and `+`; the re-keying through `+=` is from reading,
  line 215; `prr_list_all_orders_by_attr_name_not_by_key`: the order), except `get_prompt` and the
  `Router` path (from reading).
- **O3.** A name listed twice: two keys whose routes carry the same `attr.name` give a `list_all`
  (and so a `prompts/list` answer) with that name twice; their relative order follows the hash
  table. From a test (`prr_list_all_lists_routes_of_equal_names`; equal prompts under two keys,
  both listed: `prr_list_all_lists_equal_prompts_under_two_keys`; the order of equal names is the
  order a second iteration of the map yields, for the pinned std:
  `prr_list_all_is_stable_for_equal_names`). Also, from reading: if the
  other router's map holds two routes with equal `attr.name` under different keys (possible only
  through the pub `map`), `merge`, `+` and `+=` keep the one `into_values` yields last (each
  `add_route` replaces the previous, line 159, in the loop of 162–166), so the winner follows the
  hash-table order of `RandomState` and can differ between runs.
- **O4.** Ordering: `list_all` sorts by `String::cmp` (line 193), byte order and case-sensitive:
  `""` first, upper case before lower case (`"B" < "a"`), non-ASCII after ASCII (`"c" < "é"`).
  `Router`'s `prompts/list` returns the whole list with no cursor (`router.rs` 142–147). From a
  test (`prr_list_all_sorted_by_name_bytes`); the `Router` answer from reading.
- **O5.** Lookups: `remove_route` of an absent name does nothing and reports nothing (168–170, no
  return value); `has_route` (172–174) is an exact byte match of the key, with no normalisation
  (`"A"` and `"a "` are not `"a"`), and so is `remove_route` (`remove_route("A")` and
  `remove_route(" a ")` leave `"a"`). From a test (`prr_remove_route_and_has_route`,
  `prr_title_and_long_names_are_not_keys`).
- **O6.** No change notification: `PromptRouter` has no notifier field (108–113), so `add_route`,
  `remove_route`, `merge`, `Add` and `AddAssign` change the advertised list without any
  `notifications/prompts/list_changed`; `Router::new` installs a notifier only on its `tool_router`
  (`router.rs` 31–34), and `Router::get_info` sets only `tools.list_changed` (`router.rs`
  153–160). An application can send it with `Peer<RoleServer>::notify_prompt_list_changed`
  (`service/server.rs` line 958, a `method!` in `impl Peer<RoleServer>`, lines 874–959; the method
  of that name at line 275 is `SubscriptionSink`'s, lines 139 ff.). From reading.
- **O7.** The `get_prompt` not-found error (180–187; the async `get_prompt` is not covered):
  `invalid_params` whose message echoes the requested name as given, with no length limit
  (`format!("prompt '{}' not found", context.name)`, line 182), and whose `data` lists every
  registered prompt name, sorted (`available_prompts`, `list_all`, line 184). Never reached from
  `Router`'s own `prompt_router` (`has_route` is checked first, `router.rs` line 127, O2); reached
  through any `get_prompt` that `#[prompt_handler]` generates
  (`crates/rmcp-macros/src/prompt_handler.rs` lines 33–46 at `7caec76`, which calls the router's
  `get_prompt` for any name), including that of the service `Router` falls back to (`router.rs`
  137–139). From reading.
- **O8.** `Debug`: the derived `Debug` of `PromptRouter` (line 108) needs `S: Debug`; the `Debug` of
  `PromptRoute` (16–24) prints only `name`, `description` and `arguments` (not `title`, `icons`,
  `_meta` or the handler). Not targets (PRRD1). From reading (the empty router's text `PromptRouter
  { map: {} }` from a test, `prr_new_and_default_are_empty`).
- **O9.** Clones share handlers: the `Clone` of `PromptRoute` clones the `Arc` of the handler (line
  29) and the `Clone` of `PromptRouter` clones the map (line 126), so a cloned router calls the same
  handler closures. Not targets (PRRD1). From reading.
- **O10.** `IntoIterator` (131–138) yields the routes with `into_values`, in hash-table order,
  unspecified. Not a target (PRRD1, `subscriptions-2`). From reading.
- **O11.** (Added at the translation stage.) On `merge`, `+` and `+=` the right operand's route wins
  for an equal `attr.name`: for a name in both routers the result holds the other's route. From a
  test (`prr_merge_unions_and_replaces`: `merge` for `"b"`, `+` for `"x"`, `+=` for `"y"`).

Classification by the spec owner (human decision PRRD12, 2026-12-16): O2 with O3 is bug H89 (low
severity; cross-reference H87), O1 with O11 is bug H90 (low severity; cross-reference H70); O4 to
O10 are recorded behaviours, not bugs (O6: cross-reference H85). See `formal/docs/FINDINGS.md`. The
item texts above are unchanged, except for the clause marked in O2.

## HTTP `Host` and `Origin` check externals (translation patch 27, targets HV01–HV11)

Measured and drafted at the translation stage (2026-12-17, with Aeneas `nightly-2026.12.08-0a8562f`,
Charon `0.1.338`, Rust `nightly-2026-11-25`) under the human decisions HVD1–HVD3 (2026-12-17: HVD1
the scope; HVD2 patch 27, the models below, the pin `tokio-util 0.7.20` and the `hv_*` tests to
translation review; HVD3 the exact `Authority` model, its own step). **The patch, its tests and the
models of this section were signed off by the spec owner on 2026-12-17 (HVD6); the statements of
HV01–HV11 on 2026-12-18 (HVD8).** Targets, in
`crates/rmcp/src/transport/streamable_http_server/tower.rs` (upstream lines at `7caec76`): HV01
`bad_request_response` (1303–1311), HV02 `forbidden_response` (1061–1066), HV03 `parse_host_header`
(1313–1338), HV04 `validate_origin_header` (1357–1388), HV05 `validate_dns_rebinding_headers`
(1340–1355), HV06 the `Default` of `StreamableHttpServerConfig` (336–352), HV07 `with_allowed_hosts`
(355–361), HV08 `disable_allowed_hosts` (363–366), HV09 `with_allowed_origins` (367–373), HV10
`enforce_origin_validation` (375–378) and HV11 `disable_allowed_origins` (380–384). All translate
through `27-http-checks.patch` (hunks D, B1, B2, H1, V1, V2, S1, S2; linkage `patch-27`); none is
`ORIGINAL`. Not covered (HVD1): the protocol-version and standard-header checks of the same file
that earlier cycles did not cover, `warn_on_portless_allowed_origins`, the other setters, the async
`handle*` methods and the 405 response built inline in `handle`.

Models, in `formal/trusted/Rmcp/TypesExternal.lean` (section "Types of the HTTP `Host` and `Origin`
checks") and `FunsExternal.lean` (section "HTTP `Host` and `Origin` checks"), with their sources
(`rust-src` of `nightly-2026-11-25`, `http-1.6.0`, `tokio-util-0.7.20`; each cited range was read
for this table) and the tests that back them (patch 02, mod `http_checks_boundary_tests`):

| Model | Source | Exact? | Backed by |
|---|---|---|---|
| `CancellationToken`: abstract over the `opaque` carrier `ExtModel.CancellationTokenCarrier` | `cancellation_token.rs` lines 57–59 (`inner: Arc<tree_node::TreeNode>`) | abstract type | no target clones, cancels or tests a token |
| `prim::SharedSessionStore`: abstract over the `opaque` carrier `ExtModel.SharedSessionStoreCarrier` (hunk D) | the newtype of `Arc<dyn SessionStore>`; upstream field, line 295 | abstract type | `hv_session_store_field`; no target calls a store |
| `CancellationToken::new` = `ok` of the `opaque` `ExtModel.newCancellationToken` | lines 159–163 | opaque value; one value for every call, where Rust's tokens are independent | `hv_default_configuration` |
| `Result::inspect_err` | `core/src/result.rs` lines 1015–1024 | exact | `hv_parse_host_header_cases`, `hv_tracing_events` |
| `Vec::clear` | `alloc/src/vec/mod.rs` lines 3133–3150 | exact (content) | `hv_setters_change_their_own_fields` |
| `From<InvalidHeaderValue> for http::Error` | `src/error.rs` lines 134–140 | exact | not reached by a target's values |
| `CONTENT_TYPE`, `StatusCode::FORBIDDEN` | `src/header/name.rs` line 470; `src/status.rs` line 408 | exact | `hv_response_builders` |
| `TryFrom<&str> for HeaderValue` = `from_str` | `src/header/value.rs` lines 485–492 | exact | `hv_response_builders` |
| `http::response::Builder::header` (`ExtModel.appendHeader`) | `src/response.rs` lines 605–618; `src/header/map.rs` lines 1528–1566, 2434–2465 | exact but for the error `MaxSizeReached` (stated exception, HVD2: `map.rs` lines 1900–1945) | `hv_response_builders` (one header on an empty map) |
| `prim::get_header` of patch 23, its model unchanged, called with `"host"` and `"origin"` (hunks H1, V2) | `HeaderMap::get`, `src/header/map.rs` lines 865–883, 4136–4139; why these keys read what the constants `HOST` and `ORIGIN` read: the patch 27 header, "Why the behaviour is unchanged" | exact | `hv_first_of_repeated_values`, `hv_host_before_authority`, `hv_origin_absent_null_and_not_text` |
| the seven `prim::warn_*` = `ok ()` (hunks H1, V1, V2) | the moved `tracing::warn!` events | stated exception: the event is not modelled | `hv_tracing_events` |

The other externals the targets reach are earlier models, unchanged. Three new `opaque` constants
(the two carriers and `newCancellationToken`; 60 in all after this step, 56 after the next, "Exact
`Authority`" below), no axiom.

Need of each hunk: the patch header, "Why each hunk is needed", and
[`../issues/aeneas-http-checks.md`](../issues/aeneas-http-checks.md). Each hunk, and the header
reads and the events of H1 and V2 apart, was left out alone and the crate translated again
(2026-12-17, 16 runs; after review round 1 replaced two further `prim` functions by `get_header`,
the six runs on H1 and V2 were repeated, with the same outcomes): D, H1, V1, V2, S1, S2 and the
events of H1 and V2 stop Charon or Aeneas; B1, B2 and the header reads translate but leave externals
without a model.

Translation runs (2026-12-17, a scratch clone of `b9cc434` with these changes):
`scripts/aeneas-translate.sh` exit 0 (2037 translated items, 616 `start_from` patterns, 462 of 462
`Type::method` patterns; "all 678 targets defined in Funs.lean; no sorry", 667 before); `Funs.lean`
sha256 `3814be21716461ef2094b153b3fedc4c10ee5370bfb08e6d3c999ab82ae5c480`, the new pin, with the two
`initialize` exception lines of unchanged text, now at 10733 and 15740 (10710 and 15717 before).
The same tree without the HV tests of patch 02 gives the same `Funs.lean`, `Types.lean`, templates
and `translation.json`, byte for byte. Compared with the committed translation as multisets of
blocks, apart from the line numbers of `tower.rs`, `Funs.lean` gains 34 blocks and loses none (1261
before, 1295 after): the eleven targets, the loops of HV07 and HV09, the closures of HV03 and HV04,
two instances of std traits for types of `http` (`From<InvalidHeaderValue> for http::Error`,
`TryFrom<&str> for HeaderValue`) and the constant `DEFAULT_MAX_REQUEST_BODY_BYTES`; `Types.lean`
gains nine (337 before, 346 after): the structure `StreamableHttpServerConfig` and eight closure
types. Every target has a real body.

Tests (13 `hv_*` tests, listed in the patch 02 header; AI-drafted, and extended after review rounds
1 and 2 and a follow-up review from the AI-drafted proposals of their reviewers): 1114 library tests
pass on the copy with patches 01–26 and on the copy with patches 01–27 (1101 before). The two
integration tests that assign the field `session_store` (features `client`, `server`, `macros`,
`transport-streamable-http-client-reqwest`, `transport-streamable-http-server`):
`test_streamable_http_event_store` (2 tests) and `test_streamable_http_session_store` (4 tests) pass
on the unmodified source; on the copy with patches 01–27 they do not compile (four "mismatched
types" errors, `test_streamable_http_event_store.rs` line 154 and
`test_streamable_http_session_store.rs` lines 80, 157 and 232: what hunk D changes); with the
conversion added at these four places (a scratch edit, in no patch) all six pass there: `.into()` at
two, `(store.clone() as Arc<dyn SessionStore>).into()` at line 157 and `.map(Into::into)` at line
232, where the plain `.into()` does not compile.

Mutation check (2026-12-17; each mutant alone, non-test code of the copy with patches 01–27, the 13
tests): 98 mutants, all killed in one run, on the final patch and on the tests as they were before
the lines of the follow-up review; and seven more from that review, run separately on the present
tests, all killed. The 98 were not run again on the present tests, which only add assertions. The
last three rows are from the reviews. Round 1: the 22 changes that its two reviewers reported as
surviving the tests of that round, rebuilt from their descriptions (23 mutants, as one is built for
both headers); rebuilt so, all 23 survived those earlier tests. Round 2: the four survivors of each
of its reviewers, rebuilt in the same way; all eight survived the 12 tests of that round. One change
was reported by both, so seven are distinct. Follow-up review: seven of the 14 mutants of its
reviewer survived the tests of the run of 98; rebuilt, all seven survived them here too, and each is
killed by one of the changed tests.

| Hunk | Mutants |
|---|---|
| B1 (6) | the body in upper case; trimmed; status 403; the content type without `charset`; no content type; the header twice |
| B2 (4) | an empty body; status 400; a content type added; a newline appended |
| H1 (15) | the last `Host` value; `Origin` read for `Host`; an empty, a non-text or a repeated `Host` skipped; `x-forwarded-host` first; each of the three events dropped; the malformed event with the non-text message; level INFO; the default target; another field name; the encoding message for a malformed `Host`; the field dropped |
| V1 (4) | the event dropped; emitted also for an allowed `Host`; its field with the host only; the target constant `..::tower::prim` |
| V2 (10) | the last `Origin` value; an empty or a non-text `Origin` skipped; `Host` read for `Origin`; `x-origin` for a missing `Origin`; each of the three events dropped; the refused event with the malformed message; level ERROR |
| S1 (6) | appending to the old list; reversed; blanks dropped; duplicates dropped; entries trimmed; only the first 100 entries |
| S2 (6) | stored in `allowed_hosts`; reversed; blanks dropped; the flag set; the flag cleared; duplicates dropped |
| D (4) | the `Debug` of the newtype shown; another `Debug` text; a setter dropping the store; another keep-alive in `Default` |
| code patch 27 does not change (12) | `Origin` checked before `Host`; `Origin` not checked; an empty `Origin` list checked; the flag ignored; a missing `Origin` refused; `:authority` before `Host`; its port dropped; `disable_allowed_origins` keeping the flag; `enforce_origin_validation` clearing the list; `0.0.0.0` among the default hosts; `Origin` enforced by default; `disable_allowed_hosts` storing `*` |
| review round 1 (23) | events: the missing-`Host` event also when the authority of the URI is used; the `Origin` evaluated, with its event, after a refused and after a malformed `Host`; the refused-`Origin` event only with a port; none for `null`; the malformed `Host` and `Origin` trimmed in the event; `host` and `origin` recorded as `Debug` text; a value marked sensitive logged in clear (`Host`, `Origin`). Response of HV01: `content-type` marked sensitive; a trailers frame. Setters: adjacent duplicates dropped (hosts, origins); entries lowercased, Unicode and ASCII (hosts, origins); a URL dropped; brackets added to an IPv6 address; an entry cut at NUL (hosts). HV05: an `Origin` equal to the request's `Host` let through |
| review round 2 (8) | HV05: the `Origin` not read when the host comes from the URI (twice, one per reviewer), whenever the URI has an authority, or for an empty Host list. HV04: with the flag set, every listed `Origin` refused, or every `Origin` admitted for a list that is not empty. HV01: a body without an exact length. HV10: the flag toggled |
| follow-up review (7), run separately | HV05: the `Origin` not read when the Host list is empty and the host comes from the URI. HV03: port 80 supplied for an `http` URI without a port; a URI authority with user information refused; port 80 of a `Host` dropped. HV04: with the flag set, an allowed `Origin` with an explicit port refused. HV07: the flag cleared. HV11: the flag kept when the list is already empty |

"All killed" speaks of these 98 and these seven only. What the tests do not cover: the source line,
module path and callsite name of an event (they change with the move); an iterator that panics or
reports a wrong size; a `Host` entry that has a port (O6; an upstream integration test has one);
anything before or after these functions, that is the async callers, the HTTP library in front and a
request over a connection, HTTP/2 or a browser. They compare on chosen inputs only; they prove no
equality of the two copies.

clippy: 29 and 51 lines starting with "warning" (dev and test profile) on both copies, none in
`tower.rs`.

Linkage: the eleven targets are dropped from the unmodified-source run (`patch27` of
`scripts/check-original-linkage.sh`, `PATCH27_TARGETS` of `scripts/aeneas-translate.sh`).
`scripts/check-original-linkage.sh` exit 0 (2026-12-17, on the committed trees of step 1 and of the
fix rounds after review rounds 1 and 2, with the same numbers; unmodified-source run with 460 Phase
2 start points, 369 of 369 `Type::method` patterns, "all 474 targets defined", as at patch 26; text
step: 714 blocks of `Funs.lean`, 706 identical and 8 std trait instances equal up to committed-only
fields, 250 of 250 blocks of `Types.lean`, 119 of 119 and 29 of 29 template blocks identical; 3328
constants and 144 externals of the unmodified-source translation compared with the committed one; 60
generated instances of committed-only types, 59 before). Negative check (2026-12-17): with HV03
`parse_host_header` left in the `ORIGINAL` set (dropped from `patch27`, committed in a scratch
clone), the script exits 1: Aeneas "Detected groups of mixed mutually recursive definitions" at the
`tracing` events of `parse_host_header` (the first reported at `tower.rs` 1334:8-1334:85; what the
`warn_*` functions of `prim` avoid), "aeneas exited with 2", "translation of the unmodified source
failed". Controls (`scripts/linkage/controls.py`): 104 of 104, with one new case in group D (the
`SharedSessionStore` block on the unmodified side refused).

### Exact `Authority` (decision HVD3)

**Signed off on 2026-12-17 (HVD6); its own step, after patch 27.** The three functions
`Authority::try_from(&str)`, `Authority::host` and `Authority::port_u16` of `http-1.6.0`, opaque
since the `transport/` cycle (TRD3), are computable definitions now, and
`http.uri.authority.Authority` is a structure of its text. No axiom and no new `opaque` constant;
four fewer (`AuthorityCarrier`, `authorityTryFrom`, `authorityHost`, `authorityPortU16`): 56 in all
after this step. No statement, theorem docstring, definition or proof was changed in this step, and
all proofs build; the docstrings that called the parser opaque were reworded afterwards, and
TR22–TR26 confirmed over the exact model (HVD5).

| Model (`ExtModel.…`) | Source (`http-1.6.0/src/uri/`) | Exact? |
|---|---|---|
| the type: `text : String` within the slice bound | `authority.rs` lines 26–28 (`data: ByteStr`) | exact; the type also has texts that no parse returns |
| `isAuthorityPlain` | `authority.rs` lines 474–490 (`AUTHORITY_MAP`), `mod.rs` lines 154–182 (`URI_CHARS`) | exact |
| `authorityScan`, `authorityCheck` | `authority.rs` lines 494–595 (`validate_authority_bytes`), 111–116 (`parse_non_empty`), 88–102 (the error kinds) | exact |
| `authorityTryFrom` | `authority.rs` lines 382–388, 370–380, 450–470 (`create_authority`) | exact, with the error kind; two further `Err` branches only make it total (text that is not UTF-8 or above the slice bound, which no accepted `Str` is) |
| `authorityHostChars`, `authorityHost` | `authority.rs` lines 140–142, 428–446 (`fn host`) | exact on every text the parser accepts; an ordinary value where Rust would panic, on texts it refuses |
| `authorityPortU16` | `authority.rs` lines 196–198, 179–184 (`port`), `port.rs` (`Port::from_str`), `str::parse::<u16>` (`ExtModel.unsignedFromAscii`, the model of patch 23) | exact |

Two facts behind the last column are laws of this repository (`Proofs.External.Http`, restated in
`proofs/Proofs/Internal/External.lean`: `authorityTryFrom_utf8`,
`afterLast_ne_nil_and_mem_of_authorityTryFrom_eq_ok`; HVD8): the two further `Err` branches of
`authorityTryFrom` are not reached by a Rust `&str`, and the host of an accepted text exists (`fn
host` does not panic on it). The proofs need the first also because `decide +kernel` does not
evaluate `authorityTryFrom` on an accepted text (`Usize.max` does not reduce).

What stays opaque (TRD3): the `Uri` type, `uriTryFrom`, `uriSchemeStr` and `uriAuthority`. The
model therefore does not say that the authority of a URI is what `Authority::try_from` gives for a
part of its text, nor that it is an accepted text; `uriAuthority` may give any `Authority`.

**Differential check** ([`http-authority-diff/`](http-authority-diff/README.md); the form of the
archived "Differential check (Base64url and UTF-8)" above: a generator, a Rust program on the crate,
a Lean program on the model, `run.sh`). 2026-12-17, `http 1.6.0` from the committed `Cargo.lock`,
the pinned `rustc 1.102.0-nightly (739adecd4 2026-11-24)`, Lean `v4.36.0`: **637,813 comparisons, 0
mismatches** of the outcome (the error kind, or the host and the port).

| Category | Inputs | Accepted |
|---|---|---|
| `exhaustive`: every string of length 0 to 6 over `a 1 : @ [ ] % /` | 299,593 | 10,578 |
| `char`: every char below `U+0800` alone, first, inside and last | 8,192 | 314 |
| `number`: `h:` before every decimal number below 100,000 | 100,000 | 100,000 |
| `shaped`: random `[userinfo@]host[:port]` with names, addresses, IP literals and 0 to 6 port characters | 60,000 | 58,889 |
| `mutated`: such texts with one to three characters inserted, replaced or removed | 60,000 | 18,892 |
| `ascii`: random printable ASCII, 1 to 30 characters | 60,000 | 9,794 |
| `grammar`: random strings over twelve characters of the grammar, up to 24 | 40,000 | 1,483 |
| `unicode`: random chars of all planes | 10,000 | 115 |
| `long`: four shapes of 255 to 70,000 characters | 28 | 28 |

Sensitivity: 25 changes of the Lean model, one at a time, in a scratch clone, each run on the
637,813 inputs and compared input by input; the unchanged model gives 0 differences. Number of
inputs whose outcome differs:

| Place | Change (inputs that differ) |
|---|---|
| the plain set | without `~`: 12,178; with `"` added: 3,163 |
| the number of colons | 9 allowed in the scan, not 8: 1,204; 7 allowed in the scan: 1,362; 2 allowed in the final check, not 1: 3,521 |
| at `[` | an earlier `%` accepted: 2,160; a second `[` accepted: 6,065 |
| at `]` | a second `]` accepted: 3,412; the colon count kept: 17,033; the `%` flag kept: 4,689 |
| at `@` | the colon count kept: 2,463; the `%` flag kept: 6,101 |
| final checks left out | unequal brackets: 27,987; nothing after `@`: 19,566; a `%` left over: 30,747; a byte that ends the scan early: 98,447 |
| error kinds exchanged | for the early end: 98,447; for the empty text: 231; for unequal brackets: 45,496 |
| the host | without its closing bracket: 38,774; without the bracket case: 20,002 |
| the port | after the first colon: 5,084; a leading `+` refused: 514; limit 65534: 1; limit 65536: 2 |

A change of the host to the part after the first `@` does not build (the sublist lemma fails); 3,538
accepted inputs tell the two apart. What this does not show: nothing is proved about the crate;
inputs outside the list are not compared; the model runs as compiled code, not in the kernel (as
explained for the archived check).

### Observations for the owner (patch 27)

Behaviour seen while translating, classified by the spec owner on 2026-12-17 (HVD7;
[`../../docs/FINDINGS.md`](../../docs/FINDINGS.md)): O4 is bug H91 (but for its last part, a request
without `Origin` that passes also when the check is on, a recorded behaviour by HVD10, 2026-12-18),
the `Host` half of O1 bug H92, O2 bug H93 and the user-information half of O9 bug H94; the others
are recorded behaviours. The item texts below are those of the translation stage. Upstream lines of
`tower.rs` at `7caec76`. Each item is marked "from a test" (a patch-02 test pins it), "from
reading", or "from a reviewer's probe" (a run of a reviewer of round 1 or 2 on the unmodified source
with `hyper` 1.13.1, `axum` 0.8.9 and, for HTTP/2, `h2` 0.4.20, on 2026-12-17; not a test of this
repository). The quotations were read on 2026-12-17 in the texts of the RFC Editor and of the MCP
specification. Two further observations (HVD4) are recorded as bugs H95 and H96.

- **O1.** Only the first value of a repeated `Host` or `Origin` header is read (`HeaderMap::get`,
  lines 1314 and 1364). `Host: localhost` followed by `Host: evil.example` is accepted, and an
  allowed `Origin` followed by a refused one is too; in the other order both are refused. From a
  test (`hv_first_of_repeated_values`). No event reports the second value (from reading). RFC 9112,
  section 3.2, requires otherwise for `Host`: "A server MUST respond with a 400 (Bad Request) status
  code to any HTTP/1.1 request message that lacks a Host header field and to any request message
  that contains more than one Host header field line or a Host header field with an invalid field
  value." The HTTP library in front does not refuse such a request: both lines reach the service,
  which answers 200 with `localhost` first and 403 in the other order (from a reviewer's probe).
  For `Origin`, RFC 6454, section 7.3, binds the sender: "The user agent MUST NOT include more than
  one Origin header field in any HTTP request." A page cannot send such a request, as `Host` and
  `Origin` are forbidden request-headers in the Fetch standard; it comes from a client that writes
  the headers itself, and it matters where an intermediary reads the other value.
- **O2.** `Host` against the authority of the request target (`:authority` in HTTP/2): when both are
  present the `Host` value decides alone, also when it is malformed, and the two are not compared
  (lines 1314–1337). A request for `http://evil.example/` with `Host: localhost` passes. From a test
  (`hv_host_before_authority`); over a connection too: with HTTP/1.1, and with HTTP/2 a foreign
  `:authority` with `host: localhost` gets 200, the reverse 403 (from a reviewer's probe). As in O1,
  not from a page, but from a client that writes the header itself, or where an intermediary reads
  the other value. The RFCs require the opposite order. RFC 9112, section 3.2.2: "When an origin
  server receives a request with an absolute-form of request-target, the origin server MUST ignore
  the received Host header field (if any) and instead use the host information of the
  request-target." RFC 9113, section 8.3.1: "The recipient of an HTTP/2 request MUST NOT use the
  Host header field to determine the target URI if ":authority" is present." and "A server SHOULD
  treat a request as malformed if it contains a Host header field that identifies an entity that
  differs from the entity in the ":authority" pseudo-header field." Also, an HTTP/1.1 request for
  `http://localhost/mcp` without a `Host` line passes (from a reviewer's probe), where section 3.2
  of RFC 9112, quoted in O1, requires 400.
- **O3.** An empty Host allowlist admits every well-formed `Host` (lines 1101–1104), so
  `with_allowed_hosts` of an empty list is the same as `disable_allowed_hosts`, without a warning; a
  list whose entries are all blank admits none. `Host` is still required and parsed. From a test
  (`hv_empty_and_blank_allowlists`).
- **O4.** **The default configuration departs from a requirement of the MCP specification.** It
  checks no `Origin` at all (lines 345–346, 1361–1363; "disables Origin validation for backward
  compatibility", lines 254–255), so `Origin: null`, a foreign origin or bytes that are not text
  pass. From a test (`hv_empty_and_blank_allowlists`, `hv_decision_table`). The specification says:
  "Servers **MUST** validate the `Origin` header on all incoming connections to prevent DNS
  rebinding attacks" (versions 2025-03-26, which the server assumes without a version header,
  2025-06-18 and 2025-11-25, Transports, "Security Warning"; version 2026-07-28, Streamable HTTP,
  "Security & Endpoint", item 1, the page that line 1393 links). Versions 2025-11-25 and 2026-07-28
  add: "If the `Origin` header is present and invalid, servers **MUST** respond with HTTP 403
  Forbidden." What limits this in practice, from a reviewer's probe with the default configuration:
  a request with `Origin: https://evil.example` and a JSON body is answered with 200; a CORS
  preflight gets 405 without any `Access-Control-*` header; the content types that a page can send
  without a preflight (text, form, multipart) and a missing content type get 415 if `Accept` names
  both `application/json` and `text/event-stream`, and otherwise 406, as `Accept` is checked first
  (the 406 from reading, lines 2134–2169); a GET gets 400 or 406. So a page in a conforming browser
  should get a call carried out, or read an answer, only if something in front adds permissive CORS
  headers; requests that need no preflight still arrive and are refused. This is a conclusion from
  the answers, as no real browser was run. The default `Host` check (O6) is the other protection
  against DNS rebinding; with `disable_allowed_hosts` and the default `Origin` settings neither
  remains: any `Host` and any `Origin` got 200 (from a reviewer's probe). Separately, a request
  without `Origin` passes, also with an allowlist and with `enforce_origin_validation` (lines
  1364–1366), as the field's documentation says. From a test (`hv_origin_absent_null_and_not_text`,
  `hv_empty_and_blank_allowlists`).
- **O5.** `null`: an `Origin: null` in any ASCII case, also with white space around it, is compared
  with the entry `null` (any case) only (lines 1132–1134, 1215). From a test
  (`hv_origin_absent_null_and_not_text`). An entry `null` admits every page whose origin is written
  `null`. By RFC 6454 that is every origin that is "not a scheme/host/port triple" (sections 6.1 and
  6.2), and "Whenever a user agent issues an HTTP request from a "privacy-sensitive" context, the
  user agent MUST send the value "null" in the Origin header field" (section 7.3). What browsers do
  was not tested.
- **O6.** Ports: a Host entry without a port admits the host on every port (the default list admits
  `LOCALHOST:8080`), one with a port only that port, and it refuses a `Host` without a port, since
  no default port is supplied: `example.com:443` refuses `Host: example.com` (lines 1110–1113;
  TRSR-B13). An Origin entry without a port admits every port, which its documentation calls
  deprecated (lines 264–266; creating the service logs a warning for such an entry, lines 1232–1246,
  1559); one with the scheme's default port also an `Origin` without a port (lines 1163–1171). From
  a test (`hv_default_configuration`, `hv_origin_absent_null_and_not_text`) for the Host default
  list and the explicit Origin port; the Origin entry without a port from an earlier test of the
  comparison (`s34_t08_any_and_unspecified_match_everything`); the Host entry with a port from the
  statement TR23, as no `hv_` test compares one, and from an upstream integration test (entry
  `localhost:8080`: `localhost:8080` gets 200, `localhost:3000` 403; `tests/test_custom_headers.rs`
  lines 967–1034).
- **O7.** Names are compared as text after ASCII lower-casing, with no other normalisation: a
  trailing dot is kept, so `localhost.` is refused where `localhost` is allowed, and
  `https://app.example.` is not `https://app.example`; subdomains do not match. From a test
  (`hv_parse_host_header_cases`, `hv_default_configuration`, `hv_origin_absent_null_and_not_text`).
- **O8.** IP addresses are compared as text too: with `::1` allowed, `[::1]` passes and
  `[0:0:0:0:0:0:0:1]`, the same address, is refused; `127.1` and `127.0.0.2` are refused where
  `127.0.0.1` is allowed. Refusing is the safe side. From a test (`hv_default_configuration`).
- **O9.** Parts of a `Host` value that are not a host: user information is dropped without a word.
  `user@Example.com:0` is `example.com`, port 0; `localhost@evil.example` is `evil.example`,
  refused. From a test (`hv_parse_host_header_cases`, `hv_default_configuration`). In the other
  direction `evil.example@localhost` passes as `localhost` (from a reviewer's probe); as in O1, not
  from a page. User information in an `Origin` is ignored too (TRSR-B11). RFC 9110,
  section 7.2, has no user information in the field: `Host = uri-host [ ":" port ]`; a value with it
  is one "with an invalid field value", for which RFC 9112 (O1) requires 400. RFC 9110, section
  4.2.4, on URI references: "Before making use of an "http" or "https" URI reference received from
  an untrusted source, a recipient SHOULD parse for userinfo and treat its presence as an error; it
  is likely being used to obscure the authority for the sake of phishing attacks." A comma is a
  character of the name (`localhost,a.example` is one host; from the same test); RFC 3986 allows it
  in a registered name (`sub-delims`, section 3.2.2), so this half is no deviation.
- **O10.** The refusals differ in form: 400 with `content-type: text/plain; charset=utf-8` for a
  missing, undecodable or malformed `Host` (lines 1303–1311); 403 without a content type for a
  refused `Host` and for every `Origin` failure, a malformed or undecodable one included (lines
  1061–1066). The bodies are plain text, not JSON-RPC errors, and do not repeat the value; the
  events do, with no length limit of their own. From a test (`hv_decision_table`,
  `hv_tracing_events`); the length from reading. The 403 with a plain text conforms to the
  specification (versions 2025-11-25 and 2026-07-28), which requires the status and says of the body
  only that it "**MAY** comprise a JSON-RPC *error response* that has no `id`".
- **O11.** (Added after review round 1.) An `Origin` that names the request's own `Host` is not
  excused: once the `Origin` is checked it is compared with the allowlist only (lines 1380–1386), so
  `Host: localhost` with `Origin: http://localhost` is refused unless that origin is listed. From a
  test (`hv_decision_table`).
- **O12.** (Added after review round 1.) The refusals "Invalid Host header encoding" and "Invalid
  Origin header encoding" and the events "non-UTF-8" cover more than their words say:
  `HeaderValue::to_str` accepts visible ASCII, space and tab only, so valid UTF-8 outside ASCII is
  refused in the same way (`Host: höst`). The answers are from a test (`hv_parse_host_header_cases`,
  `hv_origin_absent_null_and_not_text`), the event for such a value from reading.
- **O13.** (Added after review round 1.) The setters accept any text without an error (the fields
  from a test, `hv_setters_change_their_own_fields`) and log nothing (from reading); creating the
  service warns only about Origin entries without a port (O6). A URL in `allowed_hosts`, such as
  `http://localhost:3000`, then matches no `Host`, and an entry of `allowed_origins` without a
  scheme (other than `null`) denotes no origin but still switches the check on. Both fail closed:
  the requests tried were refused with 403 (from a reviewer's probe).

## Protocol-header check externals (translation patch 27, PH hunks, targets PH01–PH11)

Measured and drafted at the translation stage (2026-12-18 and 2026-12-19, with Aeneas
`nightly-2026.12.08-0a8562f`, Charon `0.1.338`, Rust `nightly-2026-11-25`) under the human decisions
PHD1–PHD4 of 2026-12-18 and PHD5–PHD10 and PHD12 of 2026-12-19 (PHD1 the scope; PHD2 the four
`opaque` constants and the stated exceptions to translation review; PHD3 the PH hunks of patch 27;
PHD4 the pinned line, the spelled method name and the `ph_*` tests; PHD5 hunk G; PHD6 the HV
citations moved by the PH hunks; PHD7 the agent additions: the `allow` attributes, more tests, the
two forms of K without a reproducer, `take(2)` in A; PHD8 the review rule "Protocol-header values";
PHD9 the +147 of the HV citations and the two `allow` attributes; PHD10 the test cases and mutants
of translation review round 3; PHD12 those of the follow-up review). **The hunks, their tests and
the models of this section were signed off by the spec owner on 2026-12-19 (PHD15; three test
vectors changed afterwards, PHD29); the statements of PH01–PH11 and PHC1–PHC6 on 2026-12-20
(PHD24).** Targets, in `crates/rmcp/src/transport/streamable_http_server/tower.rs` (upstream lines
at `7caec76`): PH01 `validate_header_matches_init_body` (640–669), PH02
`validate_request_protocol_version_meta` (671–720), PH03 `validate_required_protocol_header`
(728–752), PH04 `validate_required_protocol_meta` (761–785), PH05 `invalid_request_jsonrpc_response`
(613–624), PH06 `invalid_params_jsonrpc_response` (626–637), PH07 `header_mismatch_jsonrpc_response`
(968–979), PH08 `is_legacy_request` (531–588), PH09 `message_has_per_request_protocol_version`
(469–476), PH10 `method_not_allowed_response` (590–596) and PH11 `validate_standard_headers`
(990–1059; exact for its version gate and its `initialize` branch, the tail relative to an opaque
outcome, PHD1). PH08 also reaches `uses_legacy_lifecycle` of `service.rs` (201–206). All translate
through the PH hunks of `27-http-checks.patch` (J, T, W, F, M, H, K, A, N, L1, L2 and G, the last
added at the translation stage, PHD5; linkage `patch-27`); none is `ORIGINAL`. Not covered (PHD1):
the async `handle*` methods, `mcp_headers::validate_request_headers` (the tail of PH11) and
`warn_on_portless_allowed_origins`.

Models, in `formal/trusted/Rmcp/FunsExternal.lean` (section "Protocol-header checks of the
Streamable HTTP server") and the docstring of `Extensions` in `TypesExternal.lean`, with their
sources (`rust-src` of `nightly-2026-11-25`, `http-1.6.0`, `bytes-1.12.2`, `serde_json-1.0.158`,
`rmcp` at `7caec76`; each cited range was read for this table) and the tests that back them (patch
02, mod `protocol_header_boundary_tests`):

| Model | Source | Exact? | Backed by |
|---|---|---|---|
| `Arc::clone` = the same value | `alloc/src/rcs/arc.rs` lines 2514–2549 | exact up to the reference count (the count test at line 2543 and the abort at 2544 are outside the memory convention) | the text ids of `ph_request_meta`, `ph_required_header_and_meta`, `ph_legacy_classification` and `ph_standard_headers` (PH02, PH03, PH04, PH08 for PH01, and PH11 clone a `RequestId::String`) |
| `ALLOW`, `StatusCode::METHOD_NOT_ALLOWED` | `src/header/name.rs` line 329; `src/status.rs` line 414 | exact | `ph_responses` |
| `prim::warn_init_version_mismatch` = `ok ()` (hunk W) | the moved `tracing::warn!` of lines 655–659 | stated exception: the event is not modelled | `ph_init_mismatch_event` (also the order of the field names: `message`, `header`, `body`) |
| `prim::request_meta` (hunk M) = the stored `_meta` (`ExtModel.extensionsRequestMeta`, opaque) or the empty map | `get_meta`, `model/meta.rs` lines 166–168; `static_empty`, 433–436; `Extensions::get`, `model/extension.rs` lines 89–94 | exact relative to the opaque store | `ph_request_meta`, `ph_required_header_and_meta`, `ph_legacy_classification` (also an `initialize` request with a stored `_meta`) |
| `prim::contains_header` (hunk H) = `get_header` finds a value | `HeaderMap::contains_key`, `src/header/map.rs` lines 963–968 | exact | `ph_required_header_and_meta` |
| `prim::header_protocol_version` (hunk H) | `get_header`, `to_str`, `serde_json::from_value` (`value/mod.rs` lines 1064–1069; the owned `Value` deserializer, `value/de.rs` lines 282, 389–396), `ProtocolVersion::deserialize` (`model.rs` lines 281–298) through the decoder of patch 09 | exact | `ph_legacy_classification` (known versions; within PH08 an unknown or non-text header never reaches it) |
| `prim::header_values` (hunk A) = the first two values of the name in `get_all` order (`take 2`), `collectVec` of 8-byte elements | `HeaderMap::get_all`, `src/header/map.rs` lines 940–948; `take(2)` as the original's two `next` (lines 1014–1018, PHD7) | exact; never fails (at most two elements) | `ph_standard_headers` (no value, one, two equal, two different in both orders, three) |
| `prim::is_initialize_value` (hunk A) = byte equality with the method name | `src/header/value.rs` lines 61–75, 587–592, 694–699; `bytes-1.12.2/src/bytes.rs` lines 773–777 | exact | `ph_standard_headers` (also a value marked sensitive: the flag is not compared) |
| `prim::method_mismatch_message` (hunk A) | the `format!` of lines 1028–1031 with `String::from_utf8_lossy` (TRD4) | exact | `ph_standard_headers` |
| `prim::init_mismatch_message`, `meta_mismatch_message` (hunk F) | the `format!` of lines 662–664 and 713–715; `Display for ProtocolVersion`, `model.rs` lines 162–166 | exact | `ph_init_body_header`, `ph_request_meta`, `ph_legacy_classification` |
| `prim::missing_meta_message` (hunk F) | the `format!` of lines 694–697; `[&str]::join`, `alloc/src/str.rs` line 75, `join_generic_copy` lines 148–219 with the macros of lines 83–121 | exact but for the overflow panic of `join` (stated exception, unreachable: at most two keys) | `ph_request_meta`, `ph_legacy_classification` |
| `prim::jsonrpc_error_body` (hunk J) = `ok` of the opaque `ExtModel.jsonRpcErrorBody` | lines 618, 622 (and 631, 635, 973, 977); `serde_json::to_vec`, `ser.rs` lines 2213–2220 | the head exact (built in the targets), the body opaque (TRD2 extended); no panic | `ph_responses` and every `ph_*` rejection (bytes compared with `serde_json::to_vec` of the expected error) |
| `prim::body_headers_check` (hunk T): the schema closure once on `ExtModel.toolsCallName` if `some`; the outcome `ExtModel.standardHeadersOutcome` (both opaque) | lines 1043–1058 | exact relative to the two opaque functions; stated exceptions: a stack overflow in `serde_json::to_value(message)` (`serde_json-1.0.158/src/value/mod.rs` lines 1022–1027, `src/value/ser.rs` lines 11–31) or in the drop of its value on a deeply nested message (not reachable through `expect_json`, whose `serde_json::from_slice`, `server_side_http.rs` line 256, stops at nesting 128, `src/de.rs` line 63), and in `collect_property_annotations` (`mcp_headers.rs` lines 118–138) on a deeply nested schema | `ph_standard_headers` (the closure called once with the tool's name as it is for `tools/call`, also an empty name and one with spaces and capitals, also for a notification with that method; never for `prompts/get`, for a `params.name` that is not text or for a custom `tools/callx`, `xtools/call` or `TOOLS/CALL`; a schema that the checks use, for a request and for a notification with the method `tools/call`; the request's id, also a text id, none for the notification) |

`ExtModel.handshakeMethod` spells the MCP method name by its characters (PHD4), as the whole word
is banned in Lean sources. The other externals the targets reach are earlier models, unchanged
(`prim::get_header` and `prim::static_text_body` of patch 23, `String::from_utf8_lossy`, the
decoder of patch 09, `missing_required_keys`). Four new `opaque` constants
(`extensionsRequestMeta`, `jsonRpcErrorBody`, `toolsCallName`, `standardHeadersOutcome`; 60 in
all), no axiom. Without hunk G, the `!=` on `&str` of PH01 and PH02 makes Aeneas list the field
`ne` in the 16 `PartialEq` instance records it emits (`core.cmp.PartialEq.ne.trait_default` where
Rust keeps the default), which needed four more models (the `ne` of `bool`, `char`, `String`
against `str` and `Arc`, the last with a stated exception for the pointer test of its `T: Eq`
specialization) and made the linkage check fail (below); with G no record has the field and these
models are gone.

Need of each hunk: the patch header, "Why each hunk is needed", and
[`../issues/aeneas-http-checks.md`](../issues/aeneas-http-checks.md). Each hunk, and each part of H
and K, was left out alone and the crate translated again (2026-12-18 and 2026-12-19, 24 runs on the
final form before G, besides the scout's runs of J, A, H and K): J, T, W, M, H (the two closures,
the fallback in both forms), K (five forms), L1, L2 and the function item of K stop Charon or
Aeneas; F (also each `format!` alone), A, N and the plain header reads of H translate but leave
externals without a model; without G the translation succeeds but the linkage check fails (measured
with G added alone to that form: translation exit 0, linkage text comparison OK). The two forms that
clippy asked for (a single pattern in `request_of`, a let-chain in `initialize_version`) translate
and are used; the function item for the closure of K does not.

Translation runs (2026-12-19, the work clone with hunk G): `scripts/aeneas-translate.sh` exit 0
(2108 translated items, 627 `start_from` patterns, 462 of 462 `Type::method` patterns, 47 `_`
globs; "all 689 targets defined in Funs.lean; no sorry", 678 before); `Funs.lean` sha256
`b94c286dbcbecfe1edb6d2ab51f71f4bd1047fa41a96f80561fd6bad4ea8d418`. With the changes of PHD7
(`take(2)` in A, the two statement-level `allow` attributes with a `reason`; 2026-12-19): exit 0,
"all 689 targets defined in Funs.lean; no sorry"; `Funs.lean`, `Types.lean` and
`translation.json` differ from the run before only in the `Source:` lines and line fields of the
items after line 898 of `tower.rs` (moved by 5 lines); `Funs.lean` sha256
`9f7208003b1a3e33de8622254b68ba75726ef58b2aec01537202db2c3685cfea`, the new pin, with the two
earlier `initialize` exception lines of unchanged text (now lines 10825 and 15867) and the new one
at 20163 (PHD4). Without the `ph_*` tests (patch 02 as at `f4c4caf`, the same patch 27, before
G), the translation was byte for byte the same as with them (`Funs.lean`, `Types.lean`, the two
templates, `translation.json`): the tests do not reach it. Compared with the committed translation
of `f4c4caf` as multisets of documented blocks, with the line numbers of `tower.rs` and
`service.rs` blanked, `Funs.lean` gains 37 blocks and loses none (1053 before, 1090 after): the
eleven targets, the six helpers of hunk K, `uses_legacy_lifecycle` of `service.rs`, nine
`call_once` of closures, the `Clone` of `NumberOrString`, the constructors
`ErrorData::invalid_request`, `invalid_params`, `header_mismatch` and `JsonRpcError::new`, the
constants `INVALID_REQUEST`, `HEADER_MISMATCH`, `STANDARD_HEADERS`, `HEADER_MCP_METHOD` and
`JSON_MIME_TYPE`; no earlier block changes. `Types.lean` gains nine closure types (321 before, 330
after) and loses none. Every target has a real body.

Tests (7 `ph_*` tests, listed in the patch 02 header; AI-drafted from the scout's six, with a test
of the event of PH01, and extended with the cases that the two reviewers of translation review round
1 drafted (reviewer a's `ph_review_extra`, reviewer b's cases (a)–(h)), split into the seven tests
without duplicates (PHD7); three vectors replaced or removed for the disclosure level, the replacing
assertion AI-drafted in that rework (PHD29): text ids and other ids at every target that passes the
request's id on, the order TR14 before PH01 and PH02, PH01 by case alone, PH02 by a trailing space,
the PH11 gate on valid UTF-8 that is not visible ASCII, a discover request in PH08 and PH11, the
version 2026-07-27 in PH08, `prompts/get` with a `params.name`, and a tool schema that the tail
uses; and the cases of translation review round 2, added to `ph_standard_headers` and
`ph_legacy_classification`: a text id in the error of the tail of PH11, a custom method
`tools/callx` whose params have a name, an empty tool name, and `uses_legacy_lifecycle(None, _)`;
and the cases of the two reviewers of translation review round 3 (PHD10; reviewer a's (a)–(e) and
reviewer b's A(1)–(4), merged without duplicates): a header that is a proper prefix of the body or
`_meta` version, also the empty header (PH01, PH02); a text id in the "not valid UTF-8" error of
PH01 and in the -32020 error of PH02 for a `_meta` version without a text header; an `initialize`
request with a `_meta` version in PH09 and PH08 (an unknown header refused by PH01 against another
body version, legacy when it equals the body version); in PH11 a sensitive `Mcp-Method` value, a
custom method `xtools/call` and `TOOLS/CALL`, a tool name with spaces and capitals, a `params.name`
that is not text, and a notification with the method `tools/call` (looked up, then accepted with
`Mcp-Name` and refused without it, with no id); and the cases P1–P5 of the follow-up review after
round 3 (PHD12, AI-drafted by its reviewer): the PH11 gate opened by `9`, `3` and `2026-07-28x` (a
request without `Mcp-Method` refused) and closed for `2026-07-27`, ` 2026-07-28` and `\t2026-07-28`
(P1); a header with a leading blank in PH01 (P2) and in PH02 (P3: before 2026-07-28 in string order,
and a mismatch against the `_meta` version); the field names of the event of PH01 in the order
`message`, `header`, `body` (P4); and the `Mcp-Param-*` check of the found schema for a notification
with the method `tools/call`, refused without the header with no id and accepted with it (P5): 1121
library tests pass on the copy with patches 01–26 and on the copy with patches 01–27 (1114 before),
with the cargo test line of `CONTRIBUTING.md` and `RUSTUP_TOOLCHAIN=nightly-2026-11-25` (2026-12-19,
after these cases, again after those of round 2, of round 3 and of the follow-up review; again on
2026-12-21, after the change below).

2026-12-20 and 2026-12-21: three test vectors (`ph_standard_headers`, `ph_request_meta`,
`ph_legacy_classification`) replaced or removed (disclosure level, PHD29).

Mutation check (2026-12-21; each mutant alone, non-test code of the copy with patches 01–27, the 7
tests): [`ph-mutants/`](ph-mutants/README.md) holds every mutant as its exact replacement (file, old
text, new text, expected outcome) and the runner, which applies each replacement outside the test
modules and runs the cargo test line filtered to `protocol_header_boundary_tests`. 136 mutants: the
51 of the translation stage, one more for `take(2)` (A5), the 22 of reviewer a and the 14 of
reviewer b of translation review round 1, reviewer b's WK8, rebuilt from the recorded description
"PH08 taking discover for initialize" (the recorded K8 is another form of it), the 4 of
translation review round 2 that had survived the tests of round 1 (r2a-T1, r2a-T2, r2a-L2, r2b-K10),
and every mutant of the two reviewers of translation review round 3 (PHD10): reviewer a's 15
(`ra3-*`) and reviewer b's 16 (`r3b-*`) less r3b-15 and r3b-16, which are byte for byte the same
replacements as ra3-G2 and ra3-G1, and the 14 of the follow-up review after round 3 (PHD12,
`f-*`). Result of the run on the final copy (`python3 -I
formal/trusted/evidence/ph-mutants/run.py`, exit 0): 133 killed, 3 survive, all equivalent: `a-M17`
(responses and errors sent to the tail of PH11: they serialize without a `method` member, so
`validate_request_headers` returns `Ok(())`, `mcp_headers.rs` lines 328–330, and no `tools/call` is
found, as the original's `return Ok(())`), `A5` (hunk A collecting every value instead of the first
two: the callers use only `is_empty`, `len() > 1` and the first value) and `ra3-H1` (the fallback
of PH08 reading the header with `std::str::from_utf8` instead of `to_str`: TR14 runs first in PH08,
line 536, and refuses a header that is not visible ASCII, so the fallback reads only visible ASCII,
on which both agree). Of the reviewers' mutants, 18 had survived the tests of the review
round (reviewer a: M1–M6, M16, M18, M20 and the equivalent M17; reviewer b: G1, H1, K1, K2, ARC, T1,
L2 and WK8); the cases added since kill the 17 that are not equivalent, and the cases of round 2
kill its 4. Of the 29 of round 3, 12 had survived the tests of round 2 (reviewer a: ra3-G1, ra3-G2,
ra3-T1, ra3-T2, ra3-A1; reviewer b: r3b-1 to r3b-7) and ra3-H1 is equivalent; the cases of round 3
kill the 12. Of the 14 of the follow-up review, 7 had survived the tests of round 3 (f-H1 to f-H5,
f-W1, f-T3); the cases P1–P5 kill them. Earlier, during the work: one mutant of A (the values
reversed) proved equivalent (two or more values are refused in any order) and was replaced; one of H
(PH02 reading the header with `std::str::from_utf8`) survived until two headers of valid UTF-8 that
is not visible ASCII (`2026-07-28é`) were added to `ph_request_meta`; one of G (PH02 comparing
without case) survived until a header and a `_meta` version that differ only in case were added to
it.

| Origin | Hunk | Mutants |
|---|---|---|
| translation stage | J (3) | the body pretty-printed; only the error object serialized; the last byte dropped |
| translation stage | T (4) | the body checks skipped; the schema looked up for `tools/list`; the schema looked up by another key; the schema closure called once more |
| translation stage | W (5) | the event dropped; level INFO; the default target (`..::tower::prim`); the field `body` with the header text; the event also on a match |
| translation stage | F (4) | PH01's message with the versions swapped; the keys joined without a space; only the first key; the `_meta` version as `Debug` text |
| translation stage | M (3) | the stored `_meta` ignored; PH09 reading the client capabilities; PH04 reading another key |
| translation stage | H (6) | a non-text value counted as absent by PH03; the fallback reading the last value; the fallback altering the text; PH02 accepting non-ASCII UTF-8 as text; PH11 treating a non-text header as a new version; PH01 reading `Mcp-Method` |
| translation stage | K (10) | discover counted as initialize; ping counted as discover; PH08 passing another id to PH01; notifications skipping the tail; the tail's error without the request id; two `Mcp-Method` values accepted; an absent `Mcp-Method` rejected; PH08 taking discover for initialize (K8: `is_discover_request` instead of `is_initialize_request`); `request_of` losing the request with id 7; PH08 checking the keys of another version |
| translation stage | A (5) | only the first value; the value compared without case; a non-text value shown empty; a value that starts with the method name accepted; every value collected (A5, equivalent) |
| translation stage | N (2) | another body text; an empty body |
| translation stage | G (3) | PH01 and PH02 with the comparison negated; PH02 comparing without case |
| translation stage | L1 (2) | the per-request version negated; no message counted as a per-request version |
| translation stage | L2 (2) | the version test negated; 2026-07-28 counted as a version with the handshake |
| translation stage | none (3) | PH06 with code -32600 (J4); PH07 without the id (J5); the tail's error without the request id (T3); lines no hunk changes |
| review a (22) | K, T, H, G, J, W, F, M, A, N, L1, L2 | a constant id 7 in `initialize_version`, in the tail and in the duplicate error (M1–M3); the schema not passed (M4); the PH11 gate through `from_utf8` (M5); PH01 without ASCII case (M6); a pretty-printed body (M7); level INFO (M8); the keys joined with `,` (M9); the stored `_meta` ignored (M10); `take(1)` (M11); another 405 body text (M12); L1 and L2 negated (M13, M14); an empty value absent for PH03 (M15); the `tools/call` filter removed (M16); responses and errors sent to the tail (M17, equivalent); PH02 trimming the header before the comparison (M18) or when it reads it (M20); `Mcp-Method` without case (M19); PH04 not exempting discover (M21); a streamed body without an exact size (M22) |
| review b (14 + WK8) | G, H, K, T, J, W, F, A, N, M, L1, L2 | PH01 without ASCII case (G1); the PH11 gate through `from_utf8` (H1); TR14 after PH01 and PH02 (K1); discover through the `initialize` branch of PH11 (K2); a text id lost in PH02's mismatch error (ARC); the schema closure also for `prompts/get` (T1); a newline after the body (J1); an extra event field (W1); the header as `Debug` text in PH01 (F1); identical duplicate `Mcp-Method` values accepted (A1); the 405 body in another case (N1); an empty `_meta` version ignored by PH09 (M1); every request with a per-request version (L1); `has_initialize` as `<= 2025-11-25` (L2); PH08 taking discover for initialize in the `is_initialize` closure (WK8) |
| review round 2 (4) | T, L2, K | the `tools/call` filter as a prefix test (r2a-T1); an empty tool name not looked up (r2a-T2); `is_some_and` for `is_none_or` in `uses_legacy_lifecycle` (r2a-L2); a text id lost at the tail of PH11 (r2b-K10) |
| review round 3, a (15) | A, T, G, K, J, F, M, L2, H, W, none | a sensitive `initialize` value refused (ra3-A1); the `tools/call` filter as a suffix test (ra3-T1); the tool name trimmed (ra3-T2); PH01 and PH02 accepting a header that is a prefix of the version (ra3-G1, ra3-G2); PH03 exempting discover instead of `initialize` (ra3-K1); PH02 treating discover as any request (ra3-K2); the result of the `initialize` branch of PH11 ignored (ra3-K4); the body re-serialized through a `Value` (ra3-J1); PH01's message without its prefix (ra3-F1); PH09 counting a `_meta` version that is not a string (ra3-M1); `has_initialize` as `!= 2026-07-28` (ra3-L2); the fallback of PH08 reading UTF-8 (ra3-H1, equivalent); the field `body` through `Display` (ra3-W1); the `Allow` header twice (ra3-N1; a line no hunk changes) |
| review round 3, b (14) | none, T, M, J, W, F, H, K, A | a constant id 7 in the -32020 error of PH02 for a `_meta` version without a text header and in the not-UTF-8 error of PH01 (r3b-1, r3b-2; lines no hunk changes); the tool name lowercased (r3b-3); the `tools/call` filter without ASCII case (r3b-4); a `params.name` that is not text looked up as `""` (r3b-5); no lookup for a notification (r3b-6); the stored `_meta` of an `initialize` request ignored (r3b-7); the body through a `Value` (r3b-8); the field `header` through `Display` (r3b-9); the missing keys reversed (r3b-10); PH03 counting two values as absent (r3b-11); the PH11 gate reading the last of two values (r3b-12); a constant id 7 in the `Mcp-Method` mismatch error (r3b-13); an empty `Mcp-Method` value treated as absent (r3b-14) |
| follow-up review after round 3 (14) | H, W, K, M, J, A, none, T, G | the PH11 gate only for exactly `2026-07-28` (f-H1), opened at `2026-07-27` (f-H2), or reading the header without its leading blanks (f-H3); the fields of the event in the other order (f-W1); a constant id 7 in the error of a notification (f-K1); two `Mcp-Method` values accepted (f-K3); one of the two `_meta` keys selecting the discover lifecycle (f-K4); the stored `_meta` of a discover request ignored (f-M1); non-ASCII escaped in the body (f-J1); the shown `Mcp-Method` value trimmed (f-A1); PH01 removing the leading blanks of the header (f-H4; a line no hunk changes); PH02 removing them (f-H5); the schema not passed for a notification (f-T3); PH01 comparing only the lengths (f-G2) |

The counts speak of these 136 only. What the tests do not cover: the source line, module path and
callsite name of the event (they change with the move); an iterator that panics or reports a wrong
size; the tail of PH11 beyond the request id, the schema lookup and one schema property (for a
request and for a notification with the method `tools/call`; `mcp_headers` is not covered); anything
before or after these functions (the async callers, `handle`, a request over a connection). They
compare on chosen inputs only; they prove no equality of the two copies.

clippy (2026-12-21, the final copies): exit 0, 29 and 51 lines starting with "warning" (dev and
test profile) on both copies, as before the PH hunks, none in `tower.rs` or `service.rs`; the
`#[allow(clippy::redundant_closure, reason = "..")]` of PHD3 and PHD9 sits on just the two `let`
statements of `is_legacy_request` whose closures clippy flags without it (31 lines then, the two
`redundant_closure` warnings at these closures).

Linkage: the eleven targets are dropped from the unmodified-source run (`patch27` of
`scripts/check-original-linkage.sh`, `PATCH27_TARGETS` of `scripts/aeneas-translate.sh`; 22
`patch-27` targets in all). Without hunk G (the step-1 commit `c95271f`, 2026-12-19) the script
exits 1: 714 blocks of `Funs.lean`, 698 identical, 14 std trait instances equal up to committed-only
fields, and "DIFFERS in committed Funs.lean" for
`model.NumberOrString.Insts.CoreCmpPartialEqNumberOrString` and
`transport.auth.metadata_resolver.AddressClass.Insts.CoreCmpPartialEqAddressClass`, which gain the
field `ne := core.cmp.PartialEq.ne.trait_default ..` (and become `impl_def`) on the committed side
only. With G (2026-12-19, the committed tree `734e258`), exit 0: unmodified-source run with 460
Phase 2 start points, 369 of 369 `Type::method` patterns, "all 474 targets defined", as at HV; text
step: 714 blocks of `Funs.lean`, 706 identical and 8 std trait instances equal up to committed-only
fields, 250 of 250 blocks of `Types.lean`, 119 of 119 and 29 of 29 template blocks identical; 3328
constants and 144 externals compared; 60 generated instances of committed-only types, as at HV.
Negative checks (2026-12-19, each committed in a scratch clone of the tree with G): with PH05
`invalid_request_jsonrpc_response` and PH09 `message_has_per_request_protocol_version` left in the
`ORIGINAL` set, the script exits 1: Charon "could not find region" at `model/meta.rs` 323:42 (the
`get_meta` that hunk M moves into `prim`), "charon reported errors", "translation of the unmodified
source failed"; with PH10 `method_not_allowed_response` left in it, the script exits 1 at the target
check of `scripts/aeneas-translate.sh` ("patch-.. target
transport.streamable_http_server.tower.method_not_allowed_response is translated from the unmodified
source"). Controls (`scripts/linkage/controls.py`, 2026-12-19): 105 of 105, with one new case in
group D (a block of the patch-27 function `prim::request_meta` in the functions template of the
unmodified side, refused with a message naming `tower.rs`).

### Observations for the owner (PH hunks of patch 27)

Classified by the spec owner on 2026-12-19 (PHD13) and, for O20–O22, on 2026-12-20 (PHD28;
[`../../docs/FINDINGS.md`](../../docs/FINDINGS.md)): O1 is bug H97, O9 with O10 bug H98 and O12 bug
H99 (low severity); the others are recorded behaviours. The item texts below are those of the
translation and specification stages; O1–O19 each re-checked at the translation stage (O20–O22
raised at the specification stage), "from a test" when a `ph_*` test shows it on the patched and the
unmodified copy, "from reading" otherwise. Upstream lines of `tower.rs` at `7caec76`.

- **O1** The version comparisons of PH02 (lines 688–689) and PH11 (998) compare texts, not versions:
  `9`, `3` and `2026-07-28x` count as from 2026-07-28 on. From a test (`ph_request_meta`,
  `ph_standard_headers`). PH08 classifies a `_meta` or header version by text too, through
  `has_initialize` (`model.rs` lines 230–232, `self.as_str() < NO_INITIALIZE.as_str()`, reached at
  `service.rs` line 205): a version that sorts before `2026-07-28`, also an unknown one, selects the
  legacy lifecycle unless both required `_meta` keys select the discover lifecycle (O16). From a
  test for the `_meta` version `2026-07-27` (`ph_legacy_classification`); from reading for other
  texts such as `""`.
- **O2** A header value that is not visible ASCII is treated as absent by PH02 and PH11, as present
  by PH03, and is refused by PH01 (-32600, "not valid UTF-8") and by TR14 (400 text), which PH08
  runs first, so it never reaches PH08's fallback. From a test (`ph_request_meta`,
  `ph_standard_headers`, `ph_required_header_and_meta`, `ph_init_body_header`,
  `ph_legacy_classification`).
- **O3** PH01 says "is not valid UTF-8" also for valid UTF-8 that is not visible ASCII, such as `é`,
  because `HeaderValue::to_str` accepts visible ASCII only. From a test (`ph_init_body_header`).
- **O4** `server/discover`: when its `_meta` has no protocol version, PH02 requires the `_meta`
  protocol fields for it whatever the header (lines 686–701, the missing-key error -32602). With a
  `_meta` version it compares that version with the header like any request (lines 703–718) and, as
  for any request, does not check `clientCapabilities`. PH04 exempts it (771–776). PH03 requires the
  header for it when `stateless_protocol_metadata_required` is set (733–751). From a test
  (`ph_request_meta`, `ph_required_header_and_meta`).
- **O5** Notifications, responses and errors are exempt from PH02 and PH04; the `_meta` version of a
  notification is never compared with the header; PH11 still checks notifications, with no id in its
  error. From a test (`ph_request_meta`, `ph_required_header_and_meta`, `ph_standard_headers`).
- **O6** `ClientJsonRpcMessage` has no batch variant (`model.rs` lines 776–785); how a batch body
  fails before these checks (`expect_json`) was not measured. From reading.
- **O7** PH02 on a request other than `initialize` (exempt, lines 678–680): without a `_meta`
  version, the missing-key error if the request is `server/discover` (whatever the header, O4) or
  the header is text from 2026-07-28 on, else `Ok`; with a `_meta` version, the -32020 error without
  a text header, else a text comparison, whatever the version. The messages repeat the header text;
  so do those of PH01 (lines 662–664) and of PH11's `initialize` branch (lines 1028–1031, lossily).
  From a test (`ph_request_meta`, `ph_init_body_header`, `ph_standard_headers`).
- **O8** Header names are matched in any case (`http`), values case-sensitively: `Initialize` is
  refused as an `Mcp-Method`, and PH01 and PH02 compare byte for byte. From a test
  (`ph_standard_headers`, `ph_init_body_header`, `ph_request_meta`).
- **O9** Of a repeated `MCP-Protocol-Version` only the first value is read (PH01, PH02, PH08, PH11);
  repeated `Mcp-Method` values are refused in the `initialize` branch, even identical ones. From a
  test (`ph_init_body_header`, `ph_request_meta`, `ph_legacy_classification`,
  `ph_standard_headers`).
- **O10** PH11 skips all SEP-2243 checks when the version header is absent, not visible ASCII (also
  valid UTF-8 such as `2026-07-28é`) or before 2026-07-28 in string order. From a test
  (`ph_standard_headers`).
- **O11** An `initialize` request whose `MCP-Protocol-Version` header names an unknown version: in
  legacy session mode `handle_post` calls PH08 first (line 2179), whose TR14 answers its 400 text
  before PH01 unless the request's `_meta` holds a protocol version: PH09 reads the `_meta` of an
  `initialize` request too (lines 469–476), so TR14 then admits any version (lines 535–536, 453),
  PH01 (lines 541–545) accepts a header that repeats the body version, PH08 returns `true` (lines
  554–560) and PH11's `initialize` branch passes it without `Mcp-Method` (lines 1014–1017). In
  stateless mode (lines 2383–2409) its version is checked only by PH01 (2387–2392), which accepts
  any version the header repeats; PH03, PH02 and PH04 exempt it, and PH11 checks only its
  `Mcp-Method` values (1003–1035). Without the header, PH08 takes it as legacy whatever its body
  version (from a test, `ph_legacy_classification`: `initialize` with `2099-01-01` and no header),
  and both modes pass it on past these checks (TR14 and PH01 accept a missing header, lines 438 and
  640–669). From a test for PH08 (`ph_legacy_classification`, also the `_meta` case: with the
  `_meta` version `2099-01-01`, the header `2099-01-01` is refused by PH01 against the body version
  `2025-06-18` and is legacy with the body version `2099-01-01`; PH11's `initialize` branch without
  `Mcp-Method` from `ph_standard_headers`, on a request without `_meta`) and from reading for the
  two modes.
- **O12** On the `GET` path (lines 2020, 2023) and on the `DELETE` path (line 2512, when PH08 finds
  the request not legacy), PH10 answers `Allow: POST`, although `handle` routes `GET` there only
  when it supports it and `DELETE` only in legacy session mode (lines 1967–1977: `GET, POST,
  DELETE`, `GET, POST` or `POST`). From reading; the head of PH10 from a test (`ph_responses`).
- **O13** PH08 returns `true` for every `initialize` request that passes TR14 and PH01, whatever its
  version; for other requests the `_meta` version decides before the header, and without either the
  version is 2025-03-26. Corrected at the translation stage: the scout's note that an undecodable
  header falls back to 2025-03-26 does not hold, as TR14 refuses a non-text or unknown header first
  (an unknown one unless the request has a `_meta` version, which then decides). From a test
  (`ph_legacy_classification`).
- **O14** In stateless mode PH11, PH02 and PH04 run after `get_service` (lines 2401–2409): a service
  is built for a request that is then refused. With `legacy_session_mode`, TR14 and PH02 run twice:
  in PH08 (line 2179) and again on the session path for a legacy request (lines 2211–2212 with a
  session id, 2262–2269 for a discover request without one), or on the stateless path (lines
  2383–2409) for a request that is not legacy. From reading.
- **O15** The JSON-RPC error body has no `id` member when the id is `None` (`model.rs` lines
  599–600). From a test (`ph_responses`).
- **O16** (new at the translation stage) A request whose `_meta` holds both required keys is not
  legacy even when its `_meta` version is `2025-06-18`: the discover lifecycle wins over the version
  (lines 562–570, `uses_legacy_lifecycle` of `service.rs` line 205). From a test
  (`ph_legacy_classification`).
- **O17** (new at the translation fix round 2) The order of PH02 and PH11 depends on the mode. In
  legacy session mode PH08 runs PH02 (line 2179, through line 547) before every PH11 (lines 2214,
  2266, 2284, and 2405 on the stateless path); in stateless mode PH11 (line 2405) runs before PH02
  (line 2408). So a request without `_meta`, with the header `2026-07-28` and without `Mcp-Method`
  gets PH02's -32602 (the missing keys) in legacy session mode and PH11's -32020 ("missing required
  Mcp-Method header") in stateless mode. From reading.
- **O18** (new at the translation fix round 3) A notification whose `method` is `tools/call` gets
  the checks of the tail of PH11 like a request of that method: the tail reads only the serialized
  `method` (lines 1047–1054; so do `validate_request_headers` and `extract_name`, `mcp_headers.rs`
  lines 323–390 and 34–46), so PH11 looks up the tool schema by its `params.name` and runs the
  `Mcp-Name` and `Mcp-Param-*` checks; a refusal is -32020 without `id` (a notification has none,
  line 1039). From a test (`ph_standard_headers`: the schema closure called with the name, accepted
  with `Mcp-Name`, refused without it with -32020 and no `id`; the `Mcp-Param-*` check of the found
  schema, refused without the header with -32020 and no `id`, accepted with it); from reading, that
  such a body is a `CustomNotification` (`ClientNotification` is an untagged union whose last
  variant it is, `model.rs` lines 4959–4966) and reaches PH11 at lines 2214 and 2284 (session paths;
  PH08 has then found it legacy, which for a notification needs a header version before 2026-07-28
  or none, so the gate of PH11 is closed) and at line 2405 (stateless path), the only place where
  the tail runs for it.
- **O19** (new at the follow-up review after round 3) A `tools/call` request whose `params.name` is
  not text deserializes as a `CustomRequest`: `ClientRequest` is an untagged union (`model.rs` lines
  4875–4876) whose last variant is `CustomRequest` (lines 4904–4927), and the `name` of
  `CallToolRequestParams` is text (line 4418). PH11 looks up no schema for it (the `as_str` of line
  1053), and `validate_request_headers` requires no `Mcp-Name` (`extract_name` returns `None`,
  `mcp_headers.rs` line 45; lines 343–356) and runs no `Mcp-Param-*` check without a schema (lines
  358–359), so once the gate of PH11 is open the request passes PH11 with `Mcp-Method` alone. From a
  test for the lookup (`ph_standard_headers`: no call of the schema closure for a `CustomRequest`
  with the method `tools/call` and the name `5`); from reading for the rest.
- **O20** (raised at spec reviews 1 and 2; recorded by PHD23) A request with the handshake method
  `initialize` whose `params` are absent, `null` or an object that does not deserialize as
  `InitializeRequestParams` and whose `_meta` member, if any, is an object or `null`, deserializes
  as a `CustomRequest`, by the same untagged union as O19 (`model.rs` lines 4875–4876, 4904–4927).
  Other `params` fail `CustomRequest` too, which reads them as an object whose `_meta`, if present
  and not `null`, is an object (`serde_impl.rs` lines 51–56, 431–450; the handshake request reads
  `_meta` the same way, lines 195–211, so a `_meta` of another kind fails both), and the message is
  refused before these checks (`expect_json`, `transport/common/server_side_http.rs` lines
  256–266). It is then not the handshake request for the checks: PH08 runs no PH01 on it (line 539)
  and its rule that a handshake request is legacy (lines 554–560) does not apply, so PH08
  classifies it by its `_meta` and header like any other request (lines 562–587); PH02, PH03 and
  PH04 (lines 678, 740, 773) treat it as an ordinary request, and PH11 sends it to the tail instead
  of the handshake branch (line 1005). What the handlers then do with it is outside the translated
  code. The same holds for a request with the discover method `server/discover` (`model.rs` line
  1441) whose `params` do not deserialize as `DiscoverRequestParams` but do as a `CustomRequest`:
  PH02 then does not apply its rule for the discover request (lines 681, 687–689) and PH04 does not
  exempt it (line 773) (widened by PHD25). From reading.
- **O21** (raised at spec review 2; recorded by PHD23) Once the gate of PH11 is open, a client
  response or error passes PH11 with no check (line 1040, `_ => return Ok(())`); the spec states
  this as case 3 of PH11 (the `.Response` and `.Error` arms of `standardHeadersAnswer`). From
  reading.
- **O22** (raised at spec review 2; recorded by PHD27) PH11 returns `Ok(())`, without calling the
  schema closure and without the header checks, when `serde_json::to_value(message)` fails (lines
  1043–1045); the statements cover it as the `none` outcome of `ExtModel.toolsCallName` and
  `ExtModel.standardHeadersOutcome`, whose docstrings say so. Probably unreachable for a message
  parsed from JSON (not measured). From reading.


## Enterprise-managed checks (translation patch 28, targets EM01–EM04)

Measured and drafted at the translation stage (2026-12-21, with Aeneas `nightly-2026.12.08-0a8562f`,
Charon `0.1.338`, Rust `nightly-2026-11-25`) under the human decisions EMD1–EMD4 of 2026-12-21
(EMD1 the scope; EMD2 the feature `auth-enterprise-managed` in the translated feature set; EMD3
translation patch 28, hunks E1 and S1 with the module `prim`, to translation review; EMD4 the two
`opaque` constants and the models, to translation review) and EMD5 of 2026-12-22 (E1 writes the
scheme test `!url.scheme().eq("https")`, as patch 27 hunk G, with no `allow` attribute; the
records of E1 below were re-measured for that form on 2026-12-22), and EMD6–EMD9 of 2026-12-22
(translation review round 1: EMD6 the agreement of `ExtModel.isScopeToken` with EM02 proved as a
model law; EMD7 and EMD8 the review rules of the opaque `url` values and of the set of scopes;
EMD9 the observations), and EMD10 and EMD11 of 2026-12-22 (follow-up review of the round-2 fixes:
EMD10 the `em_*` tests in the test-only patch 02; EMD11 O5 unchanged). **The hunks, their tests and
the models of this section were signed off by the spec owner on 2026-12-22 (EMD12); the statements
of EM01–EM04 and EMC1–EMC6 on 2026-12-23 (EMD16).** Targets, in
`crates/rmcp/src/transport/auth/enterprise.rs` (upstream lines at `7caec76`, blob `a212e6a`): EM01 `validate_endpoint` (562–580), EM02 `is_scope_token` (738–743),
EM03 `parse_scope` (732–736) and EM04 `Resource::is_exact` (590–595). EM01 and EM03 translate
through `28-enterprise.patch` (linkage `patch-28`); EM02 and EM04 translate from the unmodified
source (linkage `ORIGINAL`, certified by `scripts/check-original-linkage.sh`, locally and on GitHub
CI; runs below). Not covered (EMD1): `EmaClientAuthentication::validate` (a trait object in the
variant `JwtAssertion`, not translatable), `IdJagResponse::validate`,
`ResourceTokenResponse::validate`, `unix_time`, `Resource::deserialize_present`,
`EmaSubjectToken::{secret, token_type}`, the builders and accessors, the `Debug` impls, the derived
`Clone` impls (`EmaClientAuthentication`, `EmaAuthorizationServer`, `EmaAccessToken`,
`EmaExchangeStage` with its `Copy`), the derived `Deserialize`, `PartialEq` and `Eq` impls, the
`Display` and `std::error::Error` impls of `EmaError` (`thiserror`) and all async code.

Feature set (EMD2): the module is behind `#[cfg(feature = "auth-enterprise-managed")]`
(`transport/auth.rs` lines 32–33), a feature of `crates/rmcp/Cargo.toml` (`auth-enterprise-managed
= ["auth", "base64"]`). The feature adds no crate: in the patched copy, `cargo tree --locked -e
normal --target x86_64-unknown-linux-gnu --no-default-features --features <set> --prefix none`,
with the ` (*)` marks removed and the lines sorted and made unique, lists the same 138 packages
for the translated feature set with and without `auth-enterprise-managed` (2026-12-22,
`RUSTUP_TOOLCHAIN=nightly-2026-11-25`; the two lists are byte-identical); `base64` is already
enabled by `request-state` and `auth` is in the set.
Against the committed translation of `26d3145`, `Funs.lean` and `Types.lean` only gain lines (239
and 50; no line removed or changed): the bodies of EM01–EM04, the types `EmaError`,
`EmaExchangeStage` and `Resource` with two closure units, and the instance
`PartialEq<&str> for String` that EM04 reaches; `translation.json` renumbers `def_id`s and adds the
new entries. So the translation of every earlier target is unchanged (measured with the feature,
the four targets and patch 28 together; the feature alone was not translated separately).

Models, in `formal/trusted/Rmcp/FunsExternal.lean` (section "Synchronous checks of
`transport/auth/enterprise.rs`"), with their sources (`rust-src` of `nightly-2026-11-25`,
`url-2.5.9`, `hashbrown-0.17.1`, `rmcp` at `7caec76` and the patched copy; each cited range was read
for this table) and the tests that back them (patch 02, mod `enterprise_boundary_tests`):

| Model | Source | Exact? | Backed by |
|---|---|---|---|
| `url::Url::username` = `ok (ExtModel.urlUsername self)` (opaque, EMD4) | `url-2.5.9/src/lib.rs` lines 1053–1060 | exact relative to the opaque value; no panic | `em_endpoint_userinfo_and_fragment` |
| `url::Url::password` = `ok (ExtModel.urlPassword self)` (opaque, EMD4) | `url-2.5.9/src/lib.rs` lines 1086–1098 (the `debug_assert!` of line 1093 holds for every parsed URL; `src/parser.rs` lines 904–930, no `:` for an empty password, lines 908–914) | exact relative to the opaque value; no panic | `em_endpoint_userinfo_and_fragment` |
| `PartialEq<[U; N]> for &[T]` = the impl for `[T]` | `core/src/array/equality.rs` lines 81–88 (`**self == *other`); the `[T]` impl, lines 43–53 | exact | `em_resource_is_exact` |
| `Vec::as_slice` = the same elements | `alloc/src/vec/mod.rs` lines 1773–1792 | exact | `em_resource_is_exact` |
| `HashSet::len` = the number of elements | `std/src/collections/hash/set.rs` lines 406–408 | exact for a set without equal elements (every set the models build); `fail undef` above `Usize.max` (size convention) | `em_parse_scope` |
| `prim::split_space_set` (hunk S1) = the parts between spaces (`splitBytes`), each once, at its first position, hash builder `randomState` | the original `scope.split(' ').collect()` (line 733); `FromIterator for HashSet`, `set.rs` lines 1182–1193; `Extend`, lines 1232–1241; hashbrown `src/set.rs` lines 1291–1293, `src/map.rs` lines 4867–4882 | exact up to the table order of the elements; stated exceptions of `HashSet::new` (random keys, the random source's panic; review rule of `ExtModel.randomState`) | `em_parse_scope` (also 1001 distinct parts and slices of the input) |
| `prim::all_scope_tokens` (hunk S1) = every element `ExtModel.isScopeToken` | the original `scopes.iter().all(\|s\| is_scope_token(s))` (line 734) | exact: the restated predicate `ExtModel.isScopeToken` agrees with the translated `is_scope_token` (model law `is_scope_token_eq_isScopeToken`, EMD6, below); independent of the order | `em_parse_scope`, `em_scope_token_bytes` |
| `prim::split_space_count` (hunk S1) = the number of parts between spaces | the original `scope.split(' ').count()` (line 734); `str::split` as `splitBytes` | exact; `fail undef` above `Usize.max` parts (size convention) | `em_parse_scope` |

The other externals the targets reach are earlier models, unchanged: `Url::parse` over the opaque
`ExtModel.urlParse` (patch 05), `Url::host` over `ExtModel.urlHost` (patch 05), `Url::scheme` and
`Url::fragment` over `urlScheme` and `urlFragment` (patch 06, AD4), `str::eq_ignore_ascii_case`
(patch 06), the loopback tests of `Ipv4Addr` and `Ipv6Addr` (Phase 2, transcribed from
`core/src/net/ip_addr.rs`), `str::is_empty`, `str::bytes` with `Iterator::all` of `Bytes`, the
equality of `String` and `&str`, `Option::is_some`, `Result::map_err`, `bool::then_some`. Two new
`opaque` constants (`urlUsername`, `urlPassword`; 62 in all), no axiom; one new Charon `opaque`
entry (`rmcp::transport::auth::enterprise::prim`).

Model law (human decision EMD6, 2026-12-22, translation review round 1, finding T1-1): the
restated predicate `ExtModel.isScopeToken` of the model of `prim::all_scope_tokens` agrees with
the translated `is_scope_token` (EM02) on every input:
`Proofs.External.Enterprise.is_scope_token_eq_isScopeToken`
(`formal/proofs/Proofs/External/Enterprise.lean`; `∀ s : Str, transport.auth.enterprise.is_scope_token s = ok (ExtModel.isScopeToken s.val)`, no
premise), restated as `Theorems.External.Enterprise.is_scope_token_eq_isScopeToken` in
`formal/proofs/Proofs/Internal/External.lean`, whose `#print axioms` check lists `propext`,
`Classical.choice` and `Quot.sound` only. So the model of `all_scope_tokens` is exact with no
condition, and the restatement adds no trust. Signed off with the translation stage (EMD12).

Need of each hunk: the patch header, "Why each hunk is needed", and
[`../issues/aeneas-enterprise.md`](../issues/aeneas-enterprise.md). In a scratch copy of the work
tree with patches 01–28 and the translated features, each target was translated with its own start
point alone and with each hunk or part reverted alone (2026-12-21, 12 runs; for the EMD5 form of
E1 and the `all` part of S1 again on 2026-12-22, 7 runs): without E1, and with only its `.eq` part,
Aeneas stops on the nested patterns (internal error, `sorry`); with E1 the body translates and is
the same as with the earlier form `!(url.scheme() == "https")` (both call the `eq` of `str`); with
the nested `match` and `!=` kept, the full translation gains 20 `ne` fields, and 16 `PartialEq`
instance records change from `def` to `impl_def` (among them
`transport.auth.metadata_resolver.AddressClass.Insts.CoreCmpPartialEqAddressClass`; recounted on
2026-12-22 in the full translations of the two forms; not run through the linkage check); without
either `split` move, the `Pattern` gap (exit 2);
without the `all` move, an internal error (`sorry`); two other forms of `all` (a `while let` loop,
`.copied().all(fn item)`) fail too. EM02 and EM04 translate unmodified.

Translation (2026-12-21, `scripts/aeneas-translate.sh`, twice, exit 0 both): 2132 translated
items, 631 `start_from` patterns, 463 `Type::method` patterns, 47 `_` globs; "all 693 targets
defined in Funs.lean; no sorry"; the bodies of `validate_endpoint`, `is_scope_token`,
`parse_scope` and `Resource::is_exact` are in `Funs.lean`; the five outputs (`Funs.lean`,
`Types.lean`, `translation.json` and the two templates) byte-identical between the runs
(`Funs.lean` sha256 `a70fdda8…`, the pin of that run, since superseded). The pinned lines of
`translation-pins.txt` move to 10835, 15877 and 20402 (the same texts). Again for the EMD5 form of E1 (2026-12-22, twice, exit 0
both, the same counts and messages, the five outputs byte-identical between the runs): against the
translation of the earlier form, only `Source:` comments of `enterprise.rs` move (by 4 lines, the
`allow` attribute removed; 10 lines of `Funs.lean`, 3 of `Types.lean`, and the spans in
`translation.json`, where also 184 `def_id`s decrease by 1; every entry is otherwise the same);
the body of `validate_endpoint` is unchanged. `Funs.lean` sha256
`84171ec5…`, the new pin; the pinned lines and texts are unchanged.

Linkage (2026-12-21, the committed tree `9c38221` in a scratch clone, after a translation there that
reproduced the committed files): `scripts/check-original-linkage.sh` exit 0 ("OK"; `Funs.lean` 722
blocks from the unmodified source, 714 identical and 8 std trait instances equal up to
committed-only fields; `Types.lean` 252 of 252; the templates 126 and 30 of theirs); the
unmodified-source translation defines EM02 `is_scope_token` and EM04 `Resource::is_exact` and
neither EM01 nor EM03. `python3 -I scripts/linkage/controls.py`: 106 of 106 cases have their
expected outcome (exit 0), among them the new case of group D, a `prim::split_space_set` block in
the functions template of the unmodified source, refused with a message naming `enterprise.rs`.
The test module `enterprise_boundary_tests` changes no generated file: the translation of the same
tree without it (patch 02 without its hunk of `enterprise.rs`) is byte-identical (`Funs.lean`,
`Types.lean`, `translation.json`, the two templates; exit 0). Again for the EMD5 form of E1
(2026-12-22, the committed tree `b78506b` in a scratch clone, after a translation there that
reproduced the committed files): `scripts/check-original-linkage.sh` exit 0 with the same counts
(`Funs.lean` 722 blocks, 714 identical and 8 std trait instances equal up to committed-only fields;
`Types.lean` 252; the templates 126 and 30), EM02 and EM04 defined and EM01 and EM03 not defined by
the unmodified-source translation; `controls.py` 106 of 106 (exit 0). Again after translation
review round 1 (2026-12-22, the committed tree `1e65952` in a scratch clone, after a translation
there that reproduced the committed files; the control block of group D now cites lines
829:4–831:5 of the committed functions template, finding T1-10): `check-original-linkage.sh` exit 0
with the same counts, EM02 and EM04 defined and EM01 and EM03 not; `controls.py` 106 of 106 (exit
0), among them the `prim::split_space_set` case refused with a message naming `enterprise.rs`. Again
after translation review round 2 (2026-12-22, the committed tree `3d13d00` in a scratch clone, after
a translation there that reproduced the committed files; the round-2 test cases change no generated
file, the translation of `3d13d00` in the working clone is byte-identical to the committed one):
`check-original-linkage.sh` exit 0 with the same counts (`Funs.lean` 722 blocks, 714 identical and 8
std trait instances equal up to committed-only fields; `Types.lean` 252; the templates 126 and 30);
`controls.py` 106 of 106 (exit 0).

Tests (7 `em_*` tests, listed in the patch 02 header; AI-drafted at the translation stage; the
expected values from the upstream source, RFC 6749 section 3.3 and the behaviour of the url 2.5.9
parser, not from a Lean model): the 7 tests pass on the copy with patches 01–27 and on the copy with
patches 01–28; the cargo test line of `formal/CONTRIBUTING.md` (with `auth-enterprise-managed`,
EMD2; `RUSTUP_TOOLCHAIN=nightly-2026-11-25`) reports 1151 passed, 0 failed on both copies (exit 0;
2026-12-21, and again on 2026-12-22 with the EMD5 form of E1, `enterprise.rs` blob `cced803`).
After translation review round 1 (finding T1-4), `em_parse_scope` gained long parts (a 200-byte
token alone gives a one-element set; 200 token bytes followed by `"`, `\` or 0x7F give `None`);
again 1151 passed, 0 failed on both copies (2026-12-22; `enterprise.rs` blobs `87884f9` with
patches 01–27 and `e945433` with patches 01–28), and `rustfmt` of `nightly-2026-09-17` with the
repository `rustfmt.toml` reports no change in `enterprise.rs` on either copy. After translation
review round 2 (findings T2-1, T2-2), `em_endpoint_schemes` refuses also `xhttp://localhost/` and
`xhttps://idp.example/` (schemes that end in `http` or `https`; both parse), `em_parse_scope` has a
no-break space after and before a token among its non-tokens and 1001 distinct parts instead of
1000, and `em_resource_is_exact` a space at either end of the stored value of `Single` and of a
one-element `Multiple`; again 1151 passed, 0 failed on both copies (2026-12-22; `enterprise.rs`
blobs `68f38ed` with patches 01–27 and `a7b6c46` with patches 01–28), and `rustfmt` reports no
change on either copy. After the follow-up review of the round-2 fixes (finding T3-f1),
`em_parse_scope` has also a tab between two equal letters and before a token, a newline after and
before a token and a no-break space between two equal letters among its non-tokens (`"a\ta"`,
`"\ta"`, `"a\n"`, `"\na"`, `"a\u{a0}a"`), and `em_resource_is_exact` an expected text with a
trailing space (`"https://mcp.example "`) among the texts that a `Single` does not match; again
1151 passed, 0 failed on both copies (2026-12-22; `enterprise.rs` blobs `9ccb770` with patches
01–27 and `f7c3176` with patches 01–28), and `rustfmt` of `nightly-2026-09-17` reports no change on
either copy.

Mutation check (2026-12-21; each mutant alone, non-test code of the copy with patches 01–28, the 7
tests): [`em-mutants/`](em-mutants/README.md) holds every mutant as its exact replacement (file, old
text, new text, expected outcome) and the runner, which applies each replacement outside the test
modules and runs the cargo test line filtered to `enterprise_boundary_tests`. 70 mutants: 59 of the
translation stage (18 of hunk E1, 5 of hunk S1, 10 of the `prim` functions and 26 of lines no hunk
changes: EM02, EM04 and the rest of EM01), `S1-16` of translation review round 1 (finding T1-4:
`prim::all_scope_tokens` does not check a part longer than 100 bytes; it survived the tests before
the long parts of `em_parse_scope`, run alone on the earlier copy on 2026-12-22, and is killed by
them), six of translation review round 2 (findings T2-1, T2-2): `E1-28` and `E1-29` (hunk E1: a
scheme that ends in `https` accepted to any host, one that ends in `http` to a loopback host),
`S1-17` and `S1-18` (`prim::split_space_set`: a no-break space removed at both ends of each part;
only the first 1000 parts kept) and `R-7` and `R-8` (EM04: the stored value of `Single`, or of a
one-element `Multiple`, compared after `trim`; all six survived the tests of round 1, run alone on
that test module, `enterprise.rs` blob `e945433`, on 2026-12-22, and are killed by the cases added
for them) and four of the follow-up review of the round-2 fixes (finding T3-f1): `S1-19`, `S1-20`
and `S1-21` (`prim::split_space_set`: parts split at any white space; newlines removed at both ends
of each part; tabs removed at its start) and `R-9` (EM04: `Single` compared with the expected text
without white space at its end); all four survived the tests of round 2, run alone on that test
module, `enterprise.rs` blob `a7b6c46`, on 2026-12-22, and are killed by the cases added for them
(`em_parse_scope` the three of `prim::split_space_set`, `em_resource_is_exact` `R-9`); for the EMD5
form of E1 the four mutants of the scheme test (`E1-12`, `E1-13`, `E1-14`, `E1-18`) replace the
`.eq` form, with the same meaning. Result of the run on the final copy (`python3 -I -B
formal/trusted/evidence/em-mutants/run.py`, `--jobs 4`, exit 0; 2026-12-21, again on 2026-12-22 on
the copy with the EMD5 form, again on 2026-12-22 with the long parts, again on 2026-12-22 with the
round-2 cases and again on 2026-12-22 with the T3-f1 cases): 64 killed (53 before `S1-16`, 54 before
round 2, 60 before the T3-f1 cases), 6 survive, all equivalent, no unexpected outcome: `E1-6` and
`E1-14` (`localhost` compared case-sensitively, the scheme compared case-insensitively: the `url`
parser lowercases the domain and the scheme of `http` and `https`), `E1-11` (a URL without a host
treated as loopback: an `http` URL always has a host), `E1-21` (an empty password accepted: the
parser writes no `:` for an empty password, `src/parser.rs` lines 908–914), `S1-7` (empty parts
dropped from the set) and `S1-15` (the count split at any white space): an empty part, or a part
with other white space, is not a token, so the result is `None` either way. In a first run two other
mutants survived: `E1-21`, then expected to be killed and recorded as equivalent after reading the
parser, and `R-2` (`Resource::Single` ignoring a trailing slash), killed since two vectors were
added to `em_resource_is_exact`.

Clippy (2026-12-21, nightly-2026-11-25, the translated features and `macros`): the same warnings
(28 for `--lib`; 65 for `--lib --tests`, whose two integration tests that need `transport-io` do
not build on any copy, exit 101) on the copies with patches 01–28, 01–27 and of `26d3145`, none in
`enterprise.rs`. For the EMD5 form of E1 (2026-12-22, the `--tests` run with `--keep-going` on both
copies so that they check the same targets): the same 28 and 65 warnings on the copy with patches
01–28 and on that of `26d3145`, none in `enterprise.rs`; the patch has no `allow` attribute. With
the long parts of `em_parse_scope` (2026-12-22, `--lib --tests --keep-going` on the copy with
patches 01–28): the same 65 warnings (compared by message and file), none in `enterprise.rs`.

### Observations for the owner (patch 28)

Classified by the spec owner on 2026-12-23 (EMD17;
[`../../docs/FINDINGS.md`](../../docs/FINDINGS.md)): O1–O5, O8–O15 and O25, about the covered
targets, are recorded behaviours, with no bug number; O16–O24 stay neutral facts outside the covered
targets, as O6, O7, O17, O20 and O21 were kept by human decision EMD9 of 2026-12-22, which added
O25; O5 was kept as it is by EMD11. The item texts below are those of the translation stage, each
re-checked at the translation stage, "from a test" when an `em_*` test shows it on the patched and
the unmodified copy, "from reading" otherwise. Upstream lines of `enterprise.rs` at `7caec76`.

- **O1** EM01 checks the URL after parsing, so the scheme is compared after the parser lowercased
  it: `HTTPS://IDP.EXAMPLE/token` and `HTTP://LOCALHOST/` are accepted (line 570). From a test
  (`em_endpoint_schemes`).
- **O2** The only loopback domain is `localhost`, in any letter case (the parser lowercases it) and
  also written in fullwidth letters, which the parser maps to `localhost`; `localhost.` (a trailing
  dot, also percent-encoded as `localhost%2e`), subdomains such as `a.localhost` and other names are
  not loopback, so `http` to them is refused (line 565). From a test
  (`em_endpoint_loopback_hosts`).
- **O3** Every IPv4 address of 127.0.0.0/8 is loopback (line 566, `Ipv4Addr::is_loopback`), also
  in the parser's other notations (`0x7f.1`, `2130706433`, `127.1`); `0.0.0.0` is not. From a test
  (`em_endpoint_loopback_hosts`).
- **O4** The only loopback IPv6 address is `::1` (line 567, `Ipv6Addr::is_loopback`); the
  IPv4-mapped `::ffff:127.0.0.1` and the IPv4-compatible `::127.0.0.1` forms are not, so `http` to
  them is refused. From a test (`em_endpoint_loopback_hosts`).
- **O5** Among the parser's repairs, these are accepted: `https:idp.example`, `https:/idp.example`,
  `https:///idp.example`, a value with leading and trailing spaces, `http:localhost`; a value led by
  a no-break space (U+00A0) is a parse error (line 563). From a test (`em_endpoint_parse_failure`,
  `em_endpoint_schemes`).
- **O6** `exchange_id_jag` requires the IdP issuer and the resource authorization server's issuer
  to differ by comparing the two `String`s as text (line 259, `self.idp.issuer ==
  self.resource_as.issuer`), not as parsed URLs, after both passed `validate_endpoint` (lines
  250–258). From reading.
- **O7** The issuer, audience and resource claims of an ID-JAG are compared with the configured
  values as text: `claims.iss != request.idp.issuer` (line 684), `claims.aud.is_exact(..issuer)`
  (line 685), `resource.is_exact(request.resource)` (line 704), and in the resource token response
  `r.is_exact(resource)` (line 793); `Resource::is_exact` (EM04) compares bytes. From reading (the
  call sites); EM04's byte comparison from a test (`em_resource_is_exact`).
- **O8** Any username, any password (also with an empty username, `https://:p@..`) and any fragment
  (also the empty one, a bare `#`) are refused, with `https` and with `http` to a loopback host
  (lines 571–573); an empty userinfo (`https://@..`, `https://:@..`) is dropped by the parser and
  accepted. From a test (`em_endpoint_userinfo_and_fragment`).
- **O9** A query and any port, also port 0, are accepted (line 570 checks neither). From a test
  (`em_endpoint_schemes`).
- **O10** `is_scope_token` accepts exactly the non-empty strings of the bytes 0x21, 0x23–0x5B and
  0x5D–0x7E, the `NQCHAR` of RFC 6749 section 3.3: no space, `"`, `\`, control or non-ASCII byte
  (lines 738–743). From a test (`em_scope_token_bytes`).
- **O11** `parse_scope` returns `None` for the empty string and for leading, trailing or doubled
  spaces (an empty part is not a token, line 734), so an empty `scope` value is malformed rather
  than an empty set; at its call sites (lines 710–712, 720, 799–800) that gives the error "malformed
  or duplicate scopes". From a test for `parse_scope` (`em_parse_scope`); from reading for the call
  sites.
- **O12** `parse_scope` returns `None` when a part repeats (`scopes.len() == scope.split('
  ').count()`, line 734). From a test (`em_parse_scope`).
- **O13** A scope text with a tab, a newline or a no-break space between two token characters, at
  its start or at its end gives `None`; for the tab and the no-break space also between two equal
  letters (`"a\ta"`, `"a\u{a0}a"`; lines 733–734). From a test (`em_parse_scope`). From reading:
  only the space (0x20) separates parts (`split(' ')`, also for the count), so such a character
  stays in its part, which then is not a token.
- **O14** `Resource::is_exact` of `Multiple` holds only for a list of exactly one element equal to
  the expected text (line 593): an empty list, a list with the value twice, or the value with
  another before or after it, are not exact. From a test (`em_resource_is_exact`).
- **O15** `Resource::is_exact` of `Single` finds two texts different when they differ in letter
  case, by a trailing slash on either side or by a space at either end of either side; of a
  one-element `Multiple`, when the stored value has a trailing slash or a space at either end
  (lines 592–593). From a test (`em_resource_is_exact`). From reading: both arms compare the bytes
  (`String == str`, `[String] == [&str; 1]`) and nothing is trimmed or case-folded.
- **O16** Outside the covered targets (EMD1): `IdJagResponse::validate` refuses `exp <= now` and
  `iat > now.saturating_add(60)` (line 695, a 60-second allowance for the issue time, with the
  addition saturating at `u64::MAX`); `ResourceTokenResponse::validate` refuses `expires_in ==
  Some(0)` (line 783); `exchange_id_jag` passes the resource and the four configured URLs through
  `validate_endpoint` before any request (lines 250–258), and `EmaIdJag::exchange` (line 367) does
  not call it again. From reading.
- **O17** Outside the covered targets (EMD1): `IdJagResponse::validate` (lines 641–729) returns at
  the first failing check, in this order: the token types and no refresh token (lines 650–655);
  exactly three `.`-separated segments (656–661), none empty (662–664); the signature segment
  base64url-decoded only (line 670; the type `EmaIdJag` is documented as checked "not its
  signature", line 327); the header and the claims decoded and deserialized (671–674); a non-empty
  `authorization_details` in the response or in the claims (675–680); `alg` blank or `none`, `typ`,
  `iss`, `aud`, `client_id`, a blank `sub` or `jti` (the `if` of lines 681–693); the time (694–697);
  the resource of the claims and of the response (699–708); the scope (from line 709 to 727). From
  reading.
- **O18** `typ` must be present and equal to `oauth-id-jag+jwt` byte for byte (line 683,
  `header.typ.as_deref() != Some("oauth-id-jag+jwt")`), so another letter case is refused. From
  reading.
- **O19** `aud` is a `Resource` (`#[serde(untagged)]`, one string or an array of strings, lines
  583–587 and 616) and passes only as one string equal to the resource authorization server's
  issuer or as an array of exactly that one string (line 685, EM04; O14, O15). From reading for the
  call site; EM04 from a test (`em_resource_is_exact`).
- **O20** The time check refuses only `exp <= now` and `iat > now.saturating_add(60)` (line 695):
  `IdJagClaims` has no `nbf` field (lines 612–627), `exp` is not compared with `iat`, and no maximum
  lifetime is checked. From reading.
- **O21** The scope of an ID-JAG: when no scope was requested, a missing `scope` claim gives the
  empty set (line 713) and the subset check `!requested.is_empty() && !granted.is_subset(requested)`
  (line 716) is skipped; when scopes were requested, the claim is required (line 714) and must be a
  subset of them (line 716). A `scope` in the response must parse and equal the granted set (lines
  719–722); without it, the granted set must equal the requested set when scopes were requested
  (lines 723–725). From reading.
- **O22** `ResourceTokenResponse::validate` (lines 764–813) returns at the first failing check, in
  this order: a non-empty `authorization_details` (lines 773–778); the token type `bearer` in any
  ASCII letter case, a non-blank access token, no refresh token and `expires_in` not `Some(0)`
  (780–788); the `resource`, when present, exact (790–796); the `scope`, when present, parsed and
  each element in the granted set (798–804), otherwise the granted set is kept (805–807). From
  reading.
- **O23** `EmaClientAuthentication::validate` (lines 91–98) refuses only a `ClientSecretBasic` or
  `ClientSecretPost` secret that is blank after `trim` (line 93); `None` and `JwtAssertion` pass
  unchecked. From reading.
- **O24** `exchange_id_jag` builds the `EmaIdJag` only after `IdJagResponse::validate` succeeded
  (lines 304–311), with the granted scopes and `expires_at` = the `exp` claim (line 728). From
  reading.
- **O25** EM01 does not restrict the host of an `https` URL: any domain or address is accepted
  (lines 563–577; with the scheme `https` the first operand of the condition at line 570 is false
  whatever `loopback` is, and the other three operands do not read the host). From reading; a test
  shows it for a domain, `localhost`, `127.0.0.1`, `[::1]` and `203.0.113.9`
  (`em_endpoint_schemes`).

## Skill-catalog helpers (translation patch 29, targets SC01–SC08)

Measured and drafted at the translation stage (2026-12-24, with Aeneas `nightly-2026.12.08-0a8562f`,
Charon `0.1.338`, Rust `nightly-2026-11-25`) under the human decisions SCD1–SCD4 of 2026-12-23
(SCD1 the scope; SCD2 the feature `skills-fs` in the translated feature set; SCD3 the `jq` depth
workaround of `scripts/aeneas-translate.sh`; SCD4 translation patch 29, hunks P1, U1, T1, M1, I1, C1
and D1 with the module `prim`, the Charon `opaque` entry of that module and the models, to
translation review) and SCD5–SCD7 of 2026-12-24 after translation review round 1 (SCD5 hunk D1 as
the closure `map(|m| m.into())`, without a `prim` function; SCD6 the form of U1 and the nine `prim`
functions confirmed; SCD7 the wording of O9 and O15) and SCD8 of 2026-12-24 after translation review
round 2 (the root clause of O15). **The hunks, their tests and the models of this section were
signed off by the spec owner on 2026-12-24 (SCD9); the statements of SC01–SC08 and SCC1–SCC5 on
2026-12-25 (SCD14).** Targets, in `crates/rmcp/src/handler/server/skill_catalog.rs` (upstream lines
at `7caec76`, blob `914026a`): SC01 `parent` (710–712), SC02 `file_name` (714–716), SC03 `uri_of`
(718–728), SC04 `is_textual` (731–742), SC05 `mime_type_of` (745–774), SC06 `is_manifest` (706–708),
SC07 `check_walked` (420–439) and SC08 `directory_child` (404–417). All eight translate through
`29-skill-catalog.patch` (linkage `patch-29`); none translates from the unmodified source. Not
covered (SCD1): every method of `SkillCatalog`, `Snapshot::{load, from_walk}`, `walk` and `visit`,
`read_within_limit`, `read_regular_file`, `entry_changed`, `build_skill`, `parse_frontmatter` and
the file system; nor the derived impls of the file (`Debug` of `SkillCatalog`, `SkillCatalogError`,
`Snapshot`, `CatalogFile`, `Kind`, `Entry` and `SkillRead`; `Default` of `Snapshot` and `FileCache`;
`Clone`, `Copy` and `Eq` of `Kind`; `PartialEq` and `Eq` of `SkillRead`) and the `Display` and
`std::error::Error` impls of `SkillCatalogError` (`thiserror`). The derived `PartialEq` of `Kind`
is translated, as a callee of SC06, and is not a target.

Feature set (SCD2): the module is behind `#[cfg(feature = "skills-fs")]` (`handler/server.rs`
lines 18–19), a feature of `crates/rmcp/Cargo.toml` (`skills-fs = ["server", "base64",
"dep:cap-std", "dep:cap-fs-ext", "dep:yaml_serde", "dep:windows-sys"]`, line 1196). `cargo tree
--locked -e normal --target x86_64-unknown-linux-gnu --no-default-features --features <set> --prefix
none` (the ` (*)` marks removed, the lines sorted and made unique) lists 138 packages for the
translated feature set without `skills-fs` and 154 with it (2026-12-24, the patched copy): the 16
added are `ambient-authority`, `cap-fs-ext`, `cap-primitives`, `cap-std`, `fs-set-times`,
`io-extras`, `io-lifetimes` 2.0.4 and 3.0.2, `libyaml-rs`, `linux-raw-sys`, `maybe-owned`,
`once_cell`, `rustix`, `rustix-linux-procfs`, `ryu` and `yaml_serde`. None of them is translated:
no item of these crates is in `translation.json`, `Funs.lean`, `Types.lean` or the two templates,
and the Charon settings need no `opaque` or `exclude` entry for them. Feature unification turns on
one more feature of a crate that was already in the build: `std` of `bitflags` 2.13.2 (through
`rustix`; `cargo tree -e features,normal -i bitflags`, same options; no other feature of an earlier
package changes), and no item of `bitflags` is translated. Against the committed translation of
`edbb2ed`, `Funs.lean` gains 18 blocks (the eight targets, the closures of `mime_type_of` and
`directory_child` with their `FnOnce` instances, the loop of `uri_of`, the constants and the
`PartialEq` of `Kind` they reach) and loses none; every earlier block is byte-identical, and five of
them move before their new callers (`model.resource.Resource.{new, with_mime_type, with_size}`,
`model.skill.DIRECTORY_MIME_TYPE`, `model.skill.SKILL_MD`; +506/−55 lines, the 55 removed lines
reappear at the new positions); `Types.lean` gains 5 blocks (`CatalogFile`, `Kind`, `Entry` and the
closures of `mime_type_of` and `directory_child`; 31 lines, none removed); `translation.json` renumbers `def_id`s and adds
the new entries. So the translation of every earlier target is unchanged (measured with the feature,
the eight targets and patch 29 together).

Translation script (SCD3): with `mime_type_of` in the translation the LLBC nests 182 levels (its
26-arm `match` on string literals), above the parsing limit of `jq` 1.7.1 as shipped with macOS
(256, an object counting twice), so `jq` refused the LLBC and the script stopped. Since SCD3 the
script reads the four top-level fields it checks (`has_errors`, `translated.preset`,
`translated.runtime_checks`, `translated.target_information`) once with `python3 -I` and runs `jq`
on that small document only ([`../../docs/TOOLCHAIN.md`, "Translated
configuration"](../../docs/TOOLCHAIN.md#translated-configuration)).

Models, in `formal/trusted/Rmcp/FunsExternal.lean` (section "Synchronous helpers of
`handler/server/skill_catalog.rs`"), with their sources (`rust-src` of `nightly-2026-11-25`, `rmcp`
at `7caec76` and the patched copy with patches 01–29; each cited range was read for this table) and
the tests that back them (patch 02, mod `skill_catalog_boundary_tests`). Each `prim` function holds
an original expression of the file (patched lines 786–839):

| Model | Source | Exact? | Backed by |
|---|---|---|---|
| `prim::rsplit_once_slash` (P1) = `ExtModel.rsplitOnceByte` at `/`: the bytes before and after the last `/`, `none` without one | the original `path.rsplit_once('/')` (lines 711, 715); `core/src/str/mod.rs` lines 2024–2031; `Pattern for char`, `core/src/str/pattern.rs` lines 609–629; `CharSearcher::next_match_back`, lines 548–595 (for an ASCII char the last byte of its encoding is the char) | exact | `sc_parent_and_file_name` |
| `prim::rsplit_once_dot` (M1) = `ExtModel.rsplitOnceByte` at `.` | the original `file_name(path).rsplit_once('.')` (lines 746–747), the file name as the argument; same sources | exact | `sc_mime_type_of` |
| `prim::starts_with` (T1) = whether the bytes of the prefix are a prefix of the bytes of the value | the original `mime_type.starts_with("text/")` (line 732); `core/src/str/mod.rs` lines 1440–1442; `&str` pattern `is_prefix_of`, `core/src/str/pattern.rs` lines 1030–1032; `<[T]>::starts_with`, `core/src/slice/mod.rs` lines 2650–2656; as `router::tool::prim::starts_with` (patch 22) | exact | `sc_is_textual` |
| `prim::uri_scheme` (U1) = the `String` `skill://` | the original `String::from(URI_SCHEME)` (line 719; `URI_SCHEME`, line 118) | exact | `sc_uri_of_bytes` |
| `prim::percent_byte` (U1) = `%` and the two upper-case hexadecimal digits of the byte (`ExtModel.percentEncodeByte`) | the original `format!("%{byte:02X}")` (line 724); `UpperHex for u8`, `core/src/fmt/num.rs` lines 8–75; `Formatter::pad_integral`, `core/src/fmt/mod.rs` from line 1893 (zero padding to width 2) | exact | `sc_uri_of_bytes` (every ASCII byte, UTF-8 sequences up to U+10FFFF) |
| `prim::first_unsupported` (C1) = the first entry of kind `Unsupported` | the original `entries.iter().find(\|entry\| entry.kind == Kind::Unsupported)` (line 421) and `.copied()`; `slice::Iter::find`, `core/src/slice/iter/macros.rs` lines 338–349; derived `PartialEq` of `Kind` (line 271); `Option::copied`, `core/src/option.rs` lines 2135–2145 | exact | `sc_check_walked_unsupported` |
| `prim::file_count_and_bytes` (C1) = the number of `File` entries and the sum of their sizes; `fail integerOverflow` when the sum exceeds `u64::MAX` | the original filter, `count` and `sum::<u64>()` (lines 427–431); `Filter::count`, `core/src/iter/adapters/filter.rs` lines 135–148; `Sum for u64` under `#[rustc_inherit_overflow_checks]`, `core/src/iter/traits/accum.rs` lines 47–60 (checked in the translated configuration) | exact; `fail undef` above `Usize.max` entries (size convention) | `sc_check_walked_limits`, `sc_check_walked_byte_sum_overflow` |
| `prim::unsupported_message` (C1) = the path followed by ` is unavailable, is a symlink or special file, or has a non-UTF-8 name` | the first `format!` of `check_walked` (lines 422–425) | exact; `fail undef` off UTF-8 (the `Str` convention); the capacity panic above `isize::MAX` bytes (`ExtModel.growString`) | `sc_check_walked_unsupported` |
| `prim::over_limit_message` (C1) = the text with both counts and both limits (512, 16777216) in decimal | the second `format!` of `check_walked` (lines 433–436; the limits, lines 113 and 116); `Display` of `usize` and `u64`, `core/src/fmt/num.rs` lines 121–170 | exact | `sc_check_walked_limits` |

The other externals the targets reach are unchanged. Earlier project models: `HashMap::get` with
a `String` key (the `Hash` and `Eq` of `String`) and its `RandomState` hasher, `Arc::deref`,
`Deref for String`, `Option::as_deref` (in `mime_type_of`), the `Try` of `Option` (`branch` and
`from_residual`, the `?` of `directory_child`), `str::to_ascii_lowercase`, `str::as_bytes`,
`u8::is_ascii_alphanumeric`, `char::from(u8)`, `String::push`, `String::push_str`, the
`From<&str> for String` model through which `Into` goes (D1, SCD5; `Resource::new`) and the `str`
equality. From the Aeneas library: the slice iterator of `for &byte in path.as_bytes()`
(`into_iter`, `next`), `Option::map` (in `mime_type_of` and with the closure `|m| m.into()` of D1),
`Into` through `From`, `From<String> for String` (`core.convert.FromSame`, for the `String` URI that
`directory_child` passes to `Resource::new`, lines 408 and 411), the `Borrow` blanket of
`HashMap::get`, `[T]::len` and the `as u64` cast of line 411 (`UScalar.cast`); `Resource::new`,
`with_mime_type` and `with_size` (`model/resource.rs`) are translated, not modelled (decision UD1).
No new `opaque` constant (62 in all), no axiom; one new Charon `opaque` entry
(`rmcp::handler::server::skill_catalog::prim`).

Need of each hunk: the patch header, "Why each hunk is needed", and
[`../issues/aeneas-skill-catalog.md`](../issues/aeneas-skill-catalog.md). In scratch copies of the
work tree with patches 01–28, the translated features and the full `start_from` list, each hunk or
part was reverted alone or replaced by another form (2026-12-24, 20 runs; the four variants of U1
below and the one of I1 run again in translation review round 1 on the adopted form, U1 as
`for &byte in path.as_bytes()` and D1 as the closure, with the same results): without P1, T1 or M1, the
`Pattern` gap B2 (exit 2); P1 with `map_or` and the closures kept, non-endable closure abstractions
(`skill-catalog-1`); without U1, or with only `String::from(URI_SCHEME)` kept, "Joining region
abstractions" (`skill-catalog-2`); with only `byte as char` kept, "Unreachable" (`skill-catalog-3`);
with only `for byte in path.bytes()` kept, exit 0 but one new external, `Bytes::next`, without a
model;
without C1, or with only its `find` kept, a lifetime-constraint error (`skill-catalog-4`); with only
its `filter`, `count`, `map`, `sum` kept, exit 0 but the library gap `subscriptions-2` and eleven
new externals; with a `format!` kept (U1 or C1), exit 0 but `alloc.fmt.format` over the `Unit`
`core.fmt.Arguments`, with no exact model (in U1 four new externals: `alloc::fmt::format`,
`UpperHex::fmt` for `u8`, `Argument::new_upper_hex`, `core::hint::must_use`); without D1, the
function item `Into::into` ("Unimplemented"; `map(String::from)` fails too), while the adopted
closure `map(|m| m.into())` translates with no new external (SCD5); without I1, exit 0 but 21 `ne`
fields in 17 `PartialEq` instance records, which would break the `ORIGINAL` linkage of earlier
targets, and five new externals without a model (the `ne` of `PartialEq` for `Arc<T>`, for `String`
with `str` and with `&str`, for `bool` and for `char`). One smaller form translates and was not
adopted: the literal `String::from("skill://")` (it copies the constant's value into the patch).

Translation (2026-12-24, after translation review rounds 1 and 2, `scripts/aeneas-translate.sh`,
twice after each round, exit 0 every time; after round 2 the outputs are byte-identical to those
of round 1, as only test code and text changed): 2164 translated items,
639 `start_from` patterns, 463 `Type::method` patterns, 47 `_` globs; "all 701 targets defined in
Funs.lean; no sorry"; the bodies of `parent`, `file_name`, `uri_of`, `is_textual`, `mime_type_of`,
`is_manifest`, `check_walked` and `directory_child` are in `Funs.lean`; the five outputs
(`Funs.lean`, `Types.lean`, `translation.json` and the two templates) byte-identical between the
runs (`Funs.lean` sha256 `47a632a6…`, the new pin). The pinned lines of `translation-pins.txt` move
to 11286, 16328 and 20853 (the same texts). Without the module `skill_catalog_boundary_tests` of
patch 02 (a scratch clone of `04c93a2` with patches 01–29, the two vectors of round 1 included in
the module removed, exit 0) `formal/translation/` and the two templates are byte-identical.

Linkage (2026-12-24, after translation review rounds 1 and 2: the committed trees `04c93a2` and
`4207e42`, each in a scratch clone, after a translation there that reproduced the committed files,
with the same results): `scripts/check-original-linkage.sh` exit 0 ("OK"; `Funs.lean` 722
blocks from the unmodified source, 714 identical and 8 std trait instances equal up to
committed-only fields; `Types.lean` 252 of 252; the templates 126 and 30 of theirs); the
unmodified-source translation defines none of SC01–SC08 (no `skill_catalog` item). `python3 -I
scripts/linkage/controls.py`: 107 of 107 cases have their expected outcome (exit 0), among them the
new case of group D, a `prim::percent_byte` block in the functions template of the unmodified
source, refused with a message naming `skill_catalog.rs`. The linkage check also passed on GitHub CI
(workflow "Aeneas translation") on BAIF `main` at the merge of BAIF PR #62 (`f11f4c8`, 2026-12-25).

Tests (9 `sc_*` tests, listed in the patch 02 header; AI-drafted at the translation stage, with
two vectors added in translation review round 1: the Kelvin sign inside `markdown` in
`sc_mime_type_of` (finding T1-2) and an `Unsupported` entry with sizes whose `u64` sum exceeds
`u64::MAX` in `sc_check_walked_unsupported` (finding T1-3), and one in translation review round 2: a
file whose stored MIME text is in mixed case in `sc_directory_child`, copied as it is (finding
T2-1); the expected values from the upstream
source and the documentation of the std functions called, not from a Lean model; no file system):
the 9 tests pass on the copy with patches 01–28 and on the copy with patches 01–29; the cargo test
line of `formal/CONTRIBUTING.md` (with `skills-fs`, SCD2; `RUSTUP_TOOLCHAIN=nightly-2026-11-25`)
reports 1166 passed, 0 failed on both copies (exit 0; 2026-12-24, re-run after rounds 1 and 2; 1151
before SCD2, plus the 6 upstream tests of the module and the 9 `sc_*` tests). The
upstream integration test `tests/test_skill_catalog.rs` (same features, `--test test_skill_catalog`)
passes on both copies: 30 passed, 0 failed (exit 0).

Mutation check (2026-12-24; each mutant alone, non-test code of the copy with patches 01–29, the 9
tests): [`sc-mutants/`](sc-mutants/README.md) holds every mutant as its exact replacement (file, old
text, new text, expected outcome) and the runner, which applies each replacement outside the test
modules and runs the cargo test line filtered to `skill_catalog_boundary_tests`. 53 mutants: 4 of
hunk P1, 8 of U1, 1 of T1, 2 of M1, 3 of I1, 5 of C1, 2 of D1, 16 of the `prim` functions and 12 of
code that no hunk rewrites (the literals of `is_textual`, the table of `mime_type_of` and its
closure, whose line hunk M1 only re-wraps, the comparison with `SKILL.md` of `is_manifest` and the
other arms of `directory_child`). Translation review round 1 added `M1-7` (`to_lowercase` in place
of `to_ascii_lowercase`) and `C1-13` (the count and the sum computed before the search for an
`Unsupported` entry), which survived the tests of the translation stage and are killed by the two
new vectors, and dropped `D1-2`, a mutant of the `prim` function that SCD5 removed. Translation
review round 2 added `D1-8` (the MIME text of a file lower-cased), which survived the earlier
tests and is killed by the mixed-case vector of `sc_directory_child`. Result of the
run on the final copy (`python3 -I -B formal/trusted/evidence/sc-mutants/run.py`, `--jobs 3`,
exit 0): 52 killed, 1 survives, equivalent: `M1-1` (the extension of the whole path instead of the
file name): the last `.` of the path lies in the file name when the file name has one; otherwise
the text after it contains `/`, which no extension of the table does, so the result is `None`
either way.

Clippy (2026-12-24, nightly-2026-11-25, the translated features with `skills-fs` and `macros`): the
same warnings (28 for `--lib`; 65 for `--lib --tests --keep-going`, whose two integration tests that
need `transport-io` do not build on any copy, exit 101) on the copies with patches 01–29, 01–28 and
of `edbb2ed`, compared by message and file, none in `skill_catalog.rs`. Formatting: the rustfmt of
`nightly-2026-09-17` with the repository `rustfmt.toml` (`--check`) reports no change in
`skill_catalog.rs` with patch 02, and with patches 02 and 29.

### Observations for the owner (patch 29)

Classified by the spec owner on 2026-12-25 (SCD15;
[`../../docs/FINDINGS.md`](../../docs/FINDINGS.md)): O1–O3, O5–O9 and O11, about the covered
targets, are recorded behaviours, with no bug number; O4, O10 and O12–O15 stay neutral facts outside
the covered targets; O9 and O15 keep the wording of human decisions SCD7 and SCD8. The item texts
below are those of the translation stage, each re-checked at the translation stage, "from a test"
when an `sc_*` test shows it on the patched and the unmodified copy, "from reading" otherwise.
Upstream lines of `skill_catalog.rs` at `7caec76`.

- **O1** `parent` and `file_name` split at the last `/` only: `a//b` has the parent `a/`, `a/` the
  file name `` (empty) and the parent `a`, `/` and `//` the file name `` (empty); a path without `/`
  has the parent `` (empty) and is its own file name; `\` and the fullwidth solidus U+FF0F do not
  separate (lines 710–716). From a test (`sc_parent_and_file_name`).
- **O2** `uri_of` keeps the ASCII letters and digits and `-`, `.`, `_`, `~`, `/` and writes every
  other byte as `%` and two upper-case hexadecimal digits, each byte of a multi-byte UTF-8 character
  separately; `%` itself becomes `%25`, so `a%20b` gives `skill://a%2520b`; `.`, `..` and repeated
  `/` are kept as they are (lines 718–728). From a test (`sc_uri_of_bytes`).
- **O3** `uri_of` is injective: a kept byte is never `%`, so the URI determines the path byte by
  byte; the keys of `files` and `directories` built from distinct walked paths are distinct (lines
  372 and 398). From reading (the byte mapping from a test, `sc_uri_of_bytes`).
- **O4** The walk orders the entries of a directory by file name (`sort_by_key(file_name)`, line
  643, the byte order of the names), while `skills`, `listed` (lines 384–385) and the files of a
  skill (line 595) are ordered by URI, the percent-encoded text; the two orders can differ (the
  names `a b`, `a-b`, `a~`, `aä` are in byte order, their URIs order `a%20b`, `a%C3%A4`, `a-b`,
  `a~`). A directory listing keeps the walk order (lines 387–398). From reading (the URIs from a
  test, `sc_uri_of_bytes`).
- **O5** `mime_type_of` uses only the text after the last `.` of the file name, lowered in ASCII
  only: `a.json.txt` is `text/plain`, `a.tar.gz` has no type, a name that starts with `.` such as
  `.md` is `text/markdown`, a `.` in a directory name is not used, and non-ASCII letters (fullwidth
  `ＭＤ`, the Kelvin sign, also inside `markdown`) are not folded (lines 745–774). From a test
  (`sc_mime_type_of`). The catalog calls it only on walked paths (line 375), and the walk skips
  every name that starts with `.` (lines 650–652), so a name such as `.md` does not reach it there;
  from reading.
- **O6** `is_textual` compares case-sensitively and without parameters: `Text/plain`,
  `application/JSON` and `application/json;charset=utf-8` are not textual; `text/` alone is (lines
  731–742). The catalog calls it only with the values of the `mime_type_of` table (line 221). From a
  test (`sc_is_textual`); the call site from reading.
- **O7** `is_manifest` holds for any entry that is not a directory, also an `Unsupported` one, whose
  file name is exactly `SKILL.md` (case-sensitive; `skill.md` is not a manifest) (lines 706–708);
  so an unsupported `SKILL.md` makes its directory a skill directory, which `check_walked` then
  refuses (line 421), and a `SKILL.md` at the root is skipped with a warning (lines 326–328). From a
  test (`sc_is_manifest`); the consequences from reading.
- **O8** Both limits of `check_walked` are inclusive: 512 files and 16777216 bytes are accepted,
  513 files or 16777217 bytes refused, with one message giving both values; directories are neither
  counted nor summed; an `Unsupported` entry is refused before the limits (lines 420–439). The sizes
  are those the walk recorded (`m.len()`, line 660). From a test (`sc_check_walked_limits`,
  `sc_check_walked_unsupported`).
- **O9** The byte total of `check_walked` is a `u64` sum (line 430); in the translated
  configuration (overflow checks on) sizes whose total exceeds `u64::MAX` make it panic ("attempt to
  add with overflow"); a single size of `u64::MAX` is refused with the limit message; an
  `Unsupported` entry is refused before the sum is computed. From a test
  (`sc_check_walked_byte_sum_overflow`, `sc_check_walked_limits`, `sc_check_walked_unsupported`;
  in memory). Stated as a fact by human decision SCD7.
- **O10** `read_within_limit` checks the byte limit again on the bytes read, with a budget of
  16777217 bytes per skill (line 462): a skill is `OverLimit` exactly when its files read more than
  16777216 bytes in all, the same bound as the walked sizes in `check_walked`; a file shared by
  nested skills is charged to each, and its bytes are kept for the later skills only when the read
  stopped below the budget of the skill that read it (line 485), otherwise it is read again
  (lines 455–497). From reading (the over-limit case
  also in the upstream test
  `read_within_limit_should_stop_at_the_budget_and_not_cache_the_truncated_file`).
- **O11** `directory_child` gives a file the size of the bytes held in the snapshot
  (`file.bytes.len()`, line 411), not the size the walk recorded; a directory has the MIME type
  `inode/directory` and no size; a file whose URI is not in `files` (for example of a skipped skill)
  and an `Unsupported` entry are left out (lines 404–417). From a test (`sc_directory_child`).
- **O12** `reload` returns `true` only when the list of skills changed (`current.skills !=
  snapshot.skills`, line 184); `listed`, `files` and `directories` are not compared, so a change
  that alters only a directory listing (for example an empty directory added inside a skill) gives
  `false`. A skill holds the URI, size and digest of each of its files, so a change of a file's
  content changes the skills. From reading.
- **O13** The walk gives an entry whose name is not UTF-8 the lossy UTF-8 form of the name and,
  when its metadata is read, the kind `Unsupported` (lines 646–662); a name whose lossy form starts
  with `.` is skipped like every such name (lines 650–652). Every skill that contains such an
  `Unsupported` entry is skipped by `check_walked`, whose message names the first `Unsupported`
  entry of the skill in walk order (line 421), which need not be this one. From reading.
- **O14** On Linux (the translated target) `entry_changed` counts `NotFound`, `NotADirectory`,
  `IsADirectory` and `ELOOP` (the error of a no-follow open of a symbolic link) as a changed entry
  (lines 501–521); the `EMLINK`, `EFTYPE` and Windows arms apply to other systems. From reading
  (upstream tests in the same file exercise it on Unix).
- **O15** `entry_changed` counts the `io::Error` kinds `NotFound`, `NotADirectory` and
  `IsADirectory` and, by OS error code, those of O14 as a change (lines 501–521): the walk then
  records the entry as `Unsupported` (lines 663 and 686–690) and a read reports the skill as changed
  (lines 473–476). Any other error of the walk (lines 664–669 and 691) or of a read (lines 477–482)
  is returned as `SkillCatalogError::Io` by `Snapshot::load`, so `from_dir` and `reload` return it
  (`?`, lines 162 and 179), and `reload` then keeps the snapshot it holds (the assignment at line
  185 is not reached). This split does not apply to the root directory itself: an error of
  opening it (lines 290–295) or of listing its entries (lines 638–642, returned through line 701)
  is returned whatever its kind. From reading. Worded as a neutral code fact by human decisions
  SCD7 and SCD8.

## `mcp_headers.rs` x-mcp-header annotation checks (translation patch 30, targets PA01–PA10)

Measured and drafted at the translation stage (2026-12-25, with Aeneas `nightly-2026.12.08-0a8562f`,
Charon `0.1.338`, Rust `nightly-2026-11-25`) under the human decisions PAD1–PAD3 of 2026-12-25 (PAD1
the scope; PAD2 translation patch 30, hunks N, G, P, C, H, V, A and O with the nine functions it
adds to the module `prim` of patch 07, whose Charon `opaque` entry covers them, the models and the
`pa_*` tests, to translation review; PAD3 the ten Lean `partial_fixpoint` definitions of the
recursions, the changes of the linkage check and the stated stack-depth exception); changed in
translation fix round 1 (2026-12-27) under PAD4–PAD7 of 2026-12-25 (PAD4 no premise on the number of
entries, annotations, path keys or scanned items in the statements, as HSD5a, with the exception of
premise (C), PAD13; PAD5 the model law of `prim::all_tchar`; PAD6 the `mutual`/`end` frame rule in
`Funs.lean` only; PAD7 the forms of hunks C, P and A, in the differential test the vector `a/b` in
place of one vector of the scout's draft (the worker's item 4; wording PAD9 of 2026-12-27) and the
blank context lines of patch 30), in translation fix round 2 (2026-12-27; findings T2-1 to T2-6, no
new decision), in translation fix round 3 (2026-12-27; findings T3-1 to T3-4 under PAD8 of
2026-12-27, the boundary tests of fix round 3 with their review mutants, and PAD9), after the
translation follow-up review (2026-12-27; findings TF-1 to TF-3, TF-1 under PAD10 of 2026-12-27, the
vectors `"aB"` of PA08 and PA09 with their review mutants) and after the second translation
follow-up review (2026-12-28; finding TG-1 under PAD11 of 2026-12-28, the vectors `"Ab"` of PA08 and
PA09, `" n "` of PA08 and `" a "` of PA09 with their review mutants). **The hunks, their tests and
the models of this section were signed off by the spec owner on 2026-12-28 (PAD12); the statements
of PA01–PA10 and PAC1–PAC5 on 2026-12-28 (PAD18).** Targets, in
`crates/rmcp/src/transport/common/mcp_headers.rs` (upstream lines at `7caec76`, blob `9882884`):
PA01 `validate_param_header_annotations` (163–200), PA02 `property_annotations` (112–116), PA03
`collect_property_annotations` (118–138), PA04 `param_header_annotations` (141–149), PA05
`has_off_chain_annotation` (207–218), PA06 `schema_map_has_off_chain_annotation` (222–227), PA07
`subschema_has_off_chain_annotation` (230–238), PA08 `extract_name` (34–46), PA09
`primitive_to_string` (49–56) and PA10 `value_at` (152–154). All ten translate through
`30-mcp-param-headers.patch` (linkage `patch-30`); none translates from the unmodified source
(PA02's body is unchanged, but its callee PA03 needs the patch). Not covered (PAD1):
`standard_request_headers`, `validate_request_headers` and `header_str` (the outcome of PH11 stays
the opaque `standardHeadersOutcome`, PHD1, PHD2), the callers in `streamable_http_client.rs` and
`tower.rs`, and the `http` types. PA01, PA05–PA07 are behind `#[cfg(feature = "client-side-sse")]`,
which the translated feature set has.

Models, in `formal/trusted/Rmcp/FunsExternal.lean` (section "`mcp_headers.rs` x-mcp-header
annotation checks") and `TypesExternal.lean` (section "Iterators of `serde_json::Map`"), with their
sources (`rust-src` of `nightly-2026-11-25`, `serde_json 1.0.158`, `rmcp` at `7caec76` and the
patched copy with patches 01–30; each cited range was read for this table) and the tests that back
them (patch 02, mod `param_header_boundary_tests`). Each `prim` function holds an original
expression of the file (the functions at patched lines 585–623):

| Model | Source | Exact? | Backed by |
|---|---|---|---|
| `Value::as_object`, `as_array`, `as_number`, `as_bool` = the payload of the one variant, `none` otherwise | `serde_json` `src/value/mod.rs` lines 393–398, 452–457, 560–565, 735–740 | exact | `pa_off_chain_flags`, `pa_off_chain_keyword_classes`, `pa_value_at`, `pa_extract_name`, `pa_primitive_to_string` |
| `Map::contains_key` = whether `ExtModel.HashMap.find` (the lookup of the `Map::get` model) finds the key | `src/map.rs` lines 96–102, `self.map.contains_key(key)` of the `BTreeMap`; for sorted entries with distinct keys and `Q = str` (byte order, byte equality) it finds the key exactly when an entry has it | exact | `pa_validate_root_annotation` |
| `Map::iter`, `Map::values` = the entries, or their values, in key order; types `map::Iter`, `map::Values` = the entries (values) not yet returned | `src/map.rs` lines 313–317 and 337–341; the structures `Iter` and `Values`, lines 1068–1070 and 1150–1152, wrapping `btree_map::Iter` and `btree_map::Values` (lines 1072–1073 and 1154–1155) | exact | `pa_property_annotations_paths`, `pa_validate_duplicates`, `pa_off_chain_keyword_classes` |
| `next` of `map::Iter` and `map::Values` = the first entry (value) and the rest; `none` and the same iterator at the end | `src/map.rs` lines 582–584 (`delegate_iterator!`, invoked at lines 1077 and 1159), `btree_map::Iter::next` and `Values::next` (ascending key order, fused) | exact | `pa_property_annotations_paths`, `pa_off_chain_keyword_classes` |
| `prim::bool_to_string` (P) = `"true"` or `"false"` | the original `b.to_string()` (line 52); `SpecToString for bool`, `alloc/src/string.rs` lines 3060–3065 | exact | `pa_primitive_to_string` |
| `prim::number_to_string` (P) = `ExtModel.jsonNumberText` (integers in decimal, a float through the opaque `ExtModel.f64JsonText`) | the original `n.to_string()` (line 53); `Display for Number` without `arbitrary_precision`, `src/number.rs` lines 356–364 (`itoa`, `zmij` `format_finite`); with it (rmcp's test builds) the stored text, the same for numbers built from `u64`, `i64` or a finite `f64` (`Number::from_f64`, lines 183–199; the integer `From` instances, lines 746–797) | exact for integers; a float's text is that opaque value | `pa_primitive_to_string` |
| `prim::join_dot` (A) = the parts joined with `.`; `ExtModel.growString` | the original `annotation.path.join(".")` (line 172); `Join<&str> for [S]`, `alloc/src/str.rs` lines 72–80, `join_generic_copy`, lines 148–219 | exact; `fail undef` off UTF-8 (the `Str` convention) | `pa_property_annotations_paths`, `pa_validate_annotation_values` |
| `prim::all_tchar` (A) = whether every byte is a `tchar` byte (`ExtModel.isHeaderTchar`) | the original `header.chars().all(is_tchar)` (line 179); `str::chars`, `core/src/str/mod.rs` lines 1099–1101; `Iterator::all`, `core/src/iter/traits/iterator.rs` lines 2848–2863; `is_tchar` (lines 81–100, G02) | exact on every `&str`: an ASCII character is one byte, a non-ASCII character has only bytes `≥ 0x80`, which neither accepts; proved as the model law `Proofs.External.Base64Std.all_tchar_eq_all_isTchar` (PAD5): on the UTF-8 bytes of any `String` `t` the model is `t.toList.all Defs.McpHeaders.isTchar`, the signed-off G02 definition | `pa_validate_annotation_values` |
| `prim::not_string_message`, `empty_message`, `not_token_message`, `duplicate_message` (A) = the four texts with the property path and the header inserted | the original `format!` of lines 174, 177, 180–182 and 185–187, the same format strings | exact; `fail undef` off UTF-8; `ExtModel.growString` | `pa_validate_annotation_values`, `pa_validate_duplicates` |
| `prim::type_message` (A) = the text with the `Debug` text of the `Option<&str>` (`ExtModel.optionStrDebug?`: `None`, or `Some(` + `ExtModel.strDebug` + `)`) | the original `format!` of lines 192–195; the derived `Debug` of `Option`, `core/src/option.rs` line 592 (`debug_tuple`) | exact up to the existing opaque predicate `ExtModel.nonAsciiDebugEscaped` of `strDebug`; `fail undef` off UTF-8 | `pa_validate_annotation_values`, `pa_validate_check_order` |

The other externals the targets reach are earlier models: `Map::get` and `Value::as_str` (patch 09),
`str::to_owned`, `str::is_empty`, the `str` equality, `str::to_ascii_lowercase`, `Deref for String`,
`String::as_str`, `Vec::pop`, the `Try` of `Option` (`branch` and `from_residual`, the `?` of PA08
and PA09), `HashSet::new` (patch 25; the `seen` set of PA01, with `ExtModel.randomState`) and
`HashSet::insert` (patch 04, with the `Hash` and `Eq` of `String`). From the Aeneas library:
`Vec::new`, `push`, `Deref`, `into_iter` and the `next` of `vec::IntoIter`, `[T]::iter` and the
`next` of `slice::Iter`, `[T]::to_vec` (the path copy of hunk C), `Option::map`, the `Try` of
`Result` (the `?` of hunk A) and `From<T> for T`. No new `opaque` constant (62 in all), no axiom, no
new Charon `opaque` entry (the nine `prim` functions are under the entry
`rmcp::transport::common::mcp_headers::prim` of patch 07).

Need of each hunk: the patch header, "Why each hunk is needed", and
[`../issues/aeneas-param-headers.md`](../issues/aeneas-param-headers.md). In scratch copies of the
work tree with patches 01–29, the translated features and the full `start_from` list, each hunk or
part was reverted alone or replaced by another form (2026-12-25, 30 runs, a variant that translated
then built with `lake build Rmcp RmcpExternal`): every `match` or `let .. else` on a variant of the
opaque `Value` (P, C, H, A, O) makes Charon flag the LLBC (`param-headers-1`); N's constants of type
`&[&str]` and the function item `str::to_owned` are "Unimplemented" (`param-headers-2`, `-3`), and
local array literals in their place translate and build but declare `Aeneas.Std.toStr.congr_simp`,
which the linkage check refuses; G (`Value::get` kept) translates but does not build (the sealed
trait `serde_json::value::Index` without models); P's two `to_string` calls inline do not build
(`ToString` through `Display`); C's loop that pushes borrowed values, in place or with the push in a
helper, is "unsupported nested borrows" (`param-headers-4`); H's closure is "non-endable"
(`param-headers-5`) and its loop form an internal error (the class of `transport-3`); V's `try_fold`
aborts Aeneas (`param-headers-6`) and its loop form is "Nested borrows" (`param-headers-7`); A's
loop body inline is "a loan and its corresponding borrow in the same region abstraction"
(`param-headers-8`), `.and_then(Value::as_str)` and its closure form are refused (`param-headers-9`,
`-10`), and `join`, `chars().all` and `format!` inline do not translate or build; O's `any` calls
make Aeneas group the three functions with their closures' instances and fail ("mixed mutually
recursive definitions", `param-headers-11`), and `for` loops in their place translate but Lean
cannot prove the group monotone. Three forms that translate were not adopted (the adopted forms:
human decision PAD7): `if let Err(e) =
check_annotation(..) { return Err(e); }` for A (the adopted `?` is smaller), a `&Vec<&str>`
parameter with `path.clone()` for the path copy of C (clippy's `ptr_arg` flags it), and P's last
arm as `else if let Some(n) = value.as_number() { .. } else { None }` (clippy's `manual_map` flags
it; the patch writes `let n = value.as_number()?;`).

Translation (2026-12-25, `scripts/aeneas-translate.sh` on the final tree, exit 0, two runs with
byte-identical output): 2211 translated items, 649 `start_from` patterns, 463 `Type::method`
patterns, 47 `_` globs; "all 711 targets defined in Funs.lean; no sorry"; the bodies of the ten
targets are in `Funs.lean`. Against the committed translation of `e2e2c82`, `Funs.lean` gains 28
blocks (24 declarations and the `mutual` and `end` blocks of the two mutual groups; the declarations
are the ten targets; `value_get`, `collect_property_entries`, `push_property_annotation`,
`push_param_header_annotations`, `value_at_keys`, `check_annotation`,
`entries_have_off_chain_annotation`, `schemas_have_off_chain_annotation` and
`items_have_off_chain_annotation`; the closure of `extract_name` as an `FnOnce` instance and its
`call_once`; the loop of `validate_param_header_annotations` and its body; the instance `Clone` for
`&T` of `core` (`core/src/clone.rs` line 780), which the `to_vec` of hunk C takes for the `&str`
elements) and loses none; the blocks of G01–G04 (`requires_base64`, `is_tchar`,
`encode_header_value`, `decode_header_value`) change only in their `Source` line numbers; 674 lines
added, 4 removed. `Types.lean` gains 2 blocks (`PropertyAnnotation` and the closure of
`extract_name`; 12 lines, none removed); `translation.json` renumbers `def_id`s and adds the new
entries. The recursions are emitted as ten `partial_fixpoint` definitions (PAD3): `value_at_keys`,
`push_param_header_annotations`, the mutual group of `collect_property_annotations` and
`collect_property_entries`, and the mutual group of the six functions of the off-chain scan; Lean
derives their unfolding equations (`eqnInfoExt`) and `recExt` entries. The pinned lines of
`translation-pins.txt` move from 11286, 16328 and 20853 to 11294, 16336 and 21523 (the same texts).
Translation fix rounds 1 to 3 and the fixes after the two translation follow-up reviews
(2026-12-27 and 2026-12-28) change no hunk of patch 30 and no translated file: two runs of
`scripts/aeneas-translate.sh` on the final tree of each give the committed files byte for byte.

Linkage (2026-12-25, rerun on 2026-12-27 after translation fix rounds 1 to 3 and after the fixes
of the translation follow-up review, and on 2026-12-28 after those of the second follow-up review,
with the same result; the committed tree in a scratch clone
with the two symlinks, after a translation there that reproduced the committed files byte for
byte):
`scripts/check-original-linkage.sh` exit 0 ("OK"; `Funs.lean` 722 blocks from the unmodified source,
714 identical and 8 std trait instances equal up to committed-only fields; `Types.lean` 252 of 252;
the templates 126 and 30 of theirs; step 5: 3354 constants and 152 externals of the
unmodified-source translation compared, no difference); the unmodified-source translation defines
none of PA01–PA10 (no `mcp_headers` item), so all ten have linkage `patch-30`. `python3 -I
scripts/linkage/controls.py`: 111 of 111 cases have their expected outcome (exit 0), among them the
four new cases of group A (a `mutual` group left open, a doubled `mutual`, an `end` with no
`mutual`, each refused as "cannot be scanned", PAD3; a closed `mutual`/`end` pair in `Types.lean`,
refused, as the frame rule holds in `Funs.lean` only, PAD6) and the two group B cases at the new
caps (a twelfth `partial_fixpoint`, a fourteenth `recExt` entry, each refused). The linkage check
also passed on GitHub CI (workflow "Aeneas translation") on BAIF `main` at the merge of BAIF PR #63
(`420b895`, 2026-12-29).

Tests (13 `pa_*` tests, listed in the patch 02 header; AI-drafted at the translation stage, with
`pa_extract_name_methods` and further vectors added in translation fix rounds 1 to 3 and after the
two translation follow-up reviews: every method constant of `model.rs` (36), the upper-case form
and the forms with a leading or a trailing space of each method of the three tables of PA08, paths
three and four levels deep, white space at the ends of annotations, strings, names and keys, the
name `" N "` and the string `" A "`, an upper-case letter with spaces at both ends (fix round 3,
PAD8), the name and the string `"aB"`, upper- and lower-case letters (after the follow-up review,
PAD10), the name and the string `"Ab"`, an upper-case first letter, and the name `" n "` and the
string `" a "`, a lower-case letter with spaces at both ends (after the second follow-up review,
PAD11; the vectors of fix rounds 2 and 1, findings T2-2 and T1-3, that fix round 3 had replaced),
the types `null` and `array`, six more off-chain keys; the expected values from the upstream
source, the `serde_json 1.0.157` source and the std documentation, not from a Lean model; numbers
built from Rust integers and floats): the 13 tests pass on the copy with patches 01–29 and on the
copy with patches 01–30 (2026-12-28; the cargo test line of
`formal/CONTRIBUTING.md`: 1179 passed, 0 failed on each, 1166 before; the 77 tests of the file: 59
upstream and 5 of patch 02 in `mod tests`, and the 13 `pa_*` tests). The upstream tests of the file
(`mod tests`, among them `validate_param_header_annotations::*` and `standard_request_headers` and
`validate_request_headers` cases) pass on both copies.

Mutation check (2026-12-28; each mutant alone, non-test code of the copy with patches 01–30, the 13
tests): [`pa-mutants/`](pa-mutants/README.md) holds every mutant as its exact replacement (file, old
text, new text, expected outcome) and the runner, which applies each replacement outside the test
modules and runs the cargo test line filtered to `param_header_boundary_tests`. 92 mutants, 63 of
the translation stage, 12 that the reviewers of translation review round 1, 3 that the reviewers
of round 2, 6 that the reviewers of round 3, 3 that the reviewer of the translation follow-up
review and 5 that the reviewer of the second translation follow-up review found surviving (merged
where two reviewers proposed the same edit; those of round 3 under PAD8, those of the follow-up
review under PAD10, those of the second follow-up review under PAD11): 22 of hunk N, 3 of G, 9 of
P, 8 of C, 6 of H, 5 of V, 13 of A, 15 of O, 9 of the `prim` functions and 2 of code that no hunk
rewrites (the root and off-chain checks at the head of PA01). The 3 of the follow-up review (N-18,
N-19 and P-9, finding TF-1: a name or a string lowered unless it has a space at an end, a
token-like name ASCII-lowered) were first run on the copy without the vectors `"aB"`
(`mcp_headers.rs` blob c88ab48, 2026-12-27): each survives the 13 tests (the runner reports the 3
as unexpected, exit 1) and the whole cargo test line (1179 passed); with the vectors,
`pa_extract_name` kills N-18 and N-19 and `pa_primitive_to_string` kills P-9. The 5 of the second
follow-up review (N-20 to N-22, P-10 and P-11, finding TG-1: the first character of a name or a
string lowered, a name that starts with an ASCII upper-case letter ASCII-lowered, a name or a
string with a space at an end upper-cased) were first run on the copy without the vectors `"Ab"`,
`" n "` and `" a "` (the copy of `fa77d18`, `mcp_headers.rs` blob bbdf5b7, 2026-12-28): each
survives the 13 tests (the runner kills the other 87 and reports the 5 as unexpected, exit 1) and
the whole cargo test line (1179 passed); with the vectors, `pa_extract_name` kills N-20 to N-22
and `pa_primitive_to_string` kills P-10 and P-11. Result of the run on the final copy (`python3 -I
-B formal/trusted/evidence/pa-mutants/run.py`, `--jobs 3`, exit 0): all 92 killed (no unexpected
outcome). What the mutation check does not show: other case mutants of PA08 and PA09 that single
out the shapes of the tested vectors (a change of letter case only for texts of a shape that no
vector has) remain an open class (PAD11); the 5 of TG-1 are also killed by the differential test
below, which is run by hand, not on CI (2026-12-28: each applied alone to the copy with patches
01–30 in its crate makes `extract_name_and_primitive_to_string_agree` and
`request_header_functions_agree` fail).

Differential test ([`pa-param-headers-diff/`](pa-param-headers-diff/README.md)): the upstream file,
the copy with patches 01–29 and the copy with patches 01–30 run side by side on 650 000 generated
schemas, values, requests and header maps (without `arbitrary_precision`, with the `serde_json`
features of the translated configuration); the results of PA01, PA02, PA04, PA05 and PA08–PA10
(PA03, PA06 and PA07 through their callers) and of `standard_request_headers` and
`validate_request_headers` are equal (borrowed results by address). A fifth test parses four number
texts with `serde_json::from_str` and compares the text that `primitive_to_string` writes on the
three copies (O9). Its 14 mutants of patch 30 are all detected. Recorded run (2026-12-28, after the
second translation follow-up review; blobs 9882884, 29b0e77 and 2aca670; the crate that `make.sh`
builds is byte for byte that of fix round 3, as the fixes after the two follow-up reviews change
only test code of patch 02, which `make.sh` cuts off): the five tests pass, the 14 mutants are
killed (exit 0); the counts, the same as in fix round 3, are in its README.

Clippy (`nightly-2026-11-25`, the translated features with `skills-fs` and `macros`, `--lib` and
`--lib --tests --keep-going`): the same warnings (28 and 65; the two integration tests that need the
feature `transport-io` fail to build on every copy) on the copies with patches 01–30 and 01–29
(2026-12-28) and on the copy of `e2e2c82` (2026-12-25), none in `mcp_headers.rs`; patch 30 has no
`allow` attribute. Formatting: the rustfmt of `nightly-2026-09-17` with the repository
`rustfmt.toml` (`--check`) reports no change in `mcp_headers.rs` with patch 02, and with patches 02
and 30.

### Observations (patch 30)

Classified by the spec owner on 2026-12-28 (PAD19;
[`../../docs/FINDINGS.md`](../../docs/FINDINGS.md)): O1–O9, O12 and O15, about the covered targets,
are recorded behaviours, with no bug number; O10, O11, O13 and O14 stay neutral facts outside the
covered targets; O4 gains one neutral sentence (PAD20). The item texts below are those of the
translation stage, each checked at the translation stage (O15 and the added clauses of O1, O3, O5,
O6, O8 and O9 in translation fix round 1, the method count and the untrimmed name of O8 in fix round
2, the letter case of O8 and O9 and the exact comparison of the methods of O8 in fix round 3, the
upper- and lower-case letters of O8 and O9 after the translation follow-up review, the upper-case
first letter and the lower-case letter with spaces at both ends of O8 and O9 after the second
follow-up review), "from a test" when a `pa_*` test shows it on the patched and the unmodified copy,
"from reading" otherwise. Upstream lines of `mcp_headers.rs` at `7caec76` unless another file is
named.

- **O1** The off-chain scan (PA05–PA07) treats the value of `$defs`, `definitions`, `dependencies`,
  `dependentSchemas` and `patternProperties`, when it is an object, as a map whose member values are
  subschemas off the chain (a member value that is an array is scanned item by item; the member
  names are not tested; a value that is not an object is not scanned); it skips the values of
  `default`, `const`, `enum`, `examples` and `dependentRequired`; and it scans the value of every
  other key, also of unknown keys and of keys that differ from `x-mcp-header` only in case, as a
  subschema off the chain (an object as a schema, an array item by item, nested arrays included, any
  other value as holding nothing); only `properties` keeps the chain (lines 207–238). `properties`
  is read like the five map keywords: a value of it that is not an object is not scanned, so an
  annotation inside it (an array of annotated schemas, for example) is neither refused by PA01 nor
  collected by PA02 (lines 123 and 210, 222–223). From a test (`pa_off_chain_keyword_classes`,
  `pa_off_chain_flags`, `pa_property_annotations_paths`).
- **O2** An annotation inside `$defs` or `definitions` is refused with the off-chain message whether
  or not a property refers to it; a `$ref` is a string and is not followed, so a property whose
  `$ref` names an annotated definition is not itself annotated (lines 167–169, 207–238). From a test
  (`pa_off_chain_keyword_classes`).
- **O3** PA02 and PA03 collect an annotation whatever its JSON value; PA01 refuses a value that is
  not a string ("must be a string") and the empty string ("must not be empty"); PA04 keeps only the
  annotations whose value is a nonempty string, without the token, duplicate and type checks of PA01
  (lines 141–149, 173–178). No value is trimmed: PA01 refuses a value with a space at either end, or
  a single space, as not a token, and PA04 keeps it (line 145). From a test
  (`pa_validate_annotation_values`, `pa_property_annotations_paths`,
  `pa_param_header_annotations`).
- **O4** The duplicate check compares the annotations after `to_ascii_lowercase` (line 184); it
  comes after the token check, which accepts only the 77 ASCII `tchar` characters, so every compared
  annotation is ASCII. The message names the later annotation as written, and the header name that
  `standard_request_headers` builds and `validate_request_headers` looks up is `Mcp-Param-` followed
  by the annotation as written (lines 312 and 364). From a test (`pa_validate_duplicates`) for the
  check; the header names from reading. The header name `Mcp-Param-` followed by the annotation is
  lower-cased by `http::HeaderName::from_bytes` in `standard_request_headers` (line 289; http 1.6.0,
  `src/header/name.rs` lines 1121–1155 and `parse_hdr`, lines 1073–1107, through the table
  `HEADER_CHARS`, lines 1009–1037), so header names compare case-insensitively (human decision
  PAD20; from reading).
- **O5** PA01 uses one `seen` set for the whole schema, filled in the order of PA02: each
  `properties` map in ascending byte order of its keys (in the translated configuration `Map` is a
  `BTreeMap`, `TRUSTED_BASE.md` bullet "`serde_json::Map`", so there the order of the JSON text does
  not matter), a property before the properties nested in it; so of two annotations equal up to
  ASCII case, the later one in that order is reported, with its full path (lines 170–198). The path
  in a message is the property names joined with `.` as written (line 172), so a name that holds
  `.` reads like two steps: a property `a.b` at the root and a property `b` under `a` are both
  shown as `a.b`. From a test (`pa_validate_duplicates`, also three levels deep) for the order and
  the joined path; the case of a name that holds `.` from reading.
- **O6** The type check reads the property schema's `type` with `as_str` and accepts exactly
  `string`, `integer` and `boolean` (case-sensitive); any other text (`number`, `String`, the empty
  string, `null`, `array`), a list of types such as `["string"]`, another JSON value and a missing
  `type` are
  refused, the message showing `Some("…")` with the `Debug` text of a string `type` and `None`
  otherwise (lines 189–197). Other keywords of the property schema (`enum`, `const`, `anyOf`, a
  `$ref`) are not consulted. From a test (`pa_validate_annotation_values`) for the values; the other
  keywords from reading.
- **O7** PA01 checks in this order: the root annotation, the off-chain scan, then each annotation in
  the order of PA02: string, nonempty, token, duplicate, type; it returns the first failure and
  checks no later annotation (lines 163–200). From a test (`pa_validate_check_order`,
  `pa_validate_root_annotation`, `pa_off_chain_keyword_classes`).
- **O8** PA08 reads `params.name` for `tools/call` and `prompts/get`, `params.uri` for
  `resources/read`, `resources/subscribe` and `resources/unsubscribe`, and `params.taskId` for
  `tasks/get`, `tasks/update` and `tasks/cancel` (lines 20–31); the method is compared exactly (case
  and spaces included); every other method, absent `params`, `params` that are not an object, a
  missing key and a value that is not a string give `None`; a string, also the empty string, one
  with upper- and lower-case letters or one with spaces at its ends, is returned as it is (its
  letter case and spaces kept; lines 34–46; `str::to_owned`, line 45). From a test:
  `pa_extract_name_methods` takes every method constant of `model.rs` at `7caec76` (the 36
  `const_string!` methods, 24 requests and 12 notifications) with `params` holding `name`, `uri`
  and `taskId` as strings, and finds a name for the 8 listed and `None` for the 28 others, so that
  on the copy with patch 30 the `matches!` patterns of hunk N name no further method constant of
  `model.rs` (on the unmodified copy the three constants are pinned by `pa_extract_name_tables` and
  compared with `contains`, lines 36–41); `pa_extract_name_tables` the three constants and, for
  each of their 8 elements, `None` for its ASCII upper-case form and for its forms with a leading
  or a trailing space; `pa_extract_name` methods outside them (another case, a space at the end,
  the empty method), the `params` cases, the empty string, the name `" N "` (an upper-case letter
  with spaces at both ends; PAD8), the name `"aB"` (upper- and lower-case letters; PAD10), the name
  `"Ab"` (an upper-case first letter; PAD11) and the name `" n "` (a lower-case letter with spaces
  at both ends; PAD11). That the patterns of hunk N name no other method text rests on reading the
  hunk.
- **O9** PA09 writes a string as it is (its letter case and the spaces at its ends kept), a boolean
  as `true` or `false` and a number by `Display` of `serde_json::Number`; `null`, arrays and objects
  give `None` (lines 49–56). Without `arbitrary_precision` (the translated configuration) a number
  holds a `u64`, an `i64` or an `f64` and is written from that value: integers in decimal, floats
  in the shortest text that reads back as the same `f64` (`1.5`, `-0.0`, `100.0`, `1e+300`), so a
  number parsed from the text `1.50`, `1E2`, `-0` or `18446744073709551616` is written `1.5`,
  `100.0`, `-0.0` or `1.8446744073709552e+19`; with `arbitrary_precision`, which rmcp's
  dev-dependencies enable for the test builds (`crates/rmcp/Cargo.toml` line 1301), `Display` writes
  the number's stored text. From a test: for the strings `" A "` (an upper-case letter with spaces
  at both ends; PAD8), `"aB"` (upper- and lower-case letters; PAD10), `"Ab"` (an upper-case first
  letter; PAD11) and `" a "` (a lower-case letter with spaces at both ends; PAD11) and for numbers
  built from Rust values `pa_primitive_to_string`; for the four parsed texts the differential test
  `parsed_numbers_agree` (`pa-param-headers-diff/`, `serde_json 1.0.157` with the features of the
  translated configuration, `alloc`, `default` and `std`), on the upstream file and on the copies
  with patches 01–29 and 01–30.
- **O10** Neither `standard_request_headers` nor `validate_request_headers` compares an argument
  with the `type` of its property: any string, boolean or number at the annotated path is written or
  expected by PA09 (for example a number for a property typed `string`), and an array or object
  there gives no header (lines 305–312, 362–367). PA01 checks only the `type` keyword of the schema.
  From reading.
- **O11** `standard_request_headers` adds a header only when `HeaderName::from_bytes` accepts its
  name and `HeaderValue::from_str` its value; otherwise the pair is left out without an error (lines
  287–294). From reading.
- **O12** PA01 bounds neither the number of annotations nor the length of an annotation, of a
  property name or of a path, and `standard_request_headers` adds one header per annotation whose
  argument is a string, boolean or number (lines 163–200, 305–312). From reading.
- **O13** The client checks tool schemas only for protocol versions from `STANDARD_HEADERS` on:
  `cache_tools_from_response` (`streamable_http_client.rs` lines 94–116) removes from a `tools/list`
  result every tool whose input schema PA01 refuses and caches, by name, the schema of every tool it
  accepts; `build_request_headers` (lines 45–71) builds the `Mcp-Param-*` headers of a `tools/call`
  from the cached schema of the named tool, and from none when no schema is cached. From reading.
- **O14** The server checks the headers of a `tools/call` against the input schema of its own tool
  (`tower.rs` lines 1046–1055, `tool_schema`, lines 1738–1743), on which PA01 is not run;
  `validate_request_headers` treats a `null` argument as an absent one (line 367). From reading.
- **O15** PA10 follows object members only, each step by its exact key (case and spaces at the ends
  included; the key is not trimmed): the empty path gives the arguments themselves, a missing key
  gives `None`, and a step into an array (a step that names an index included) or into a scalar
  gives `None` (lines 152–154; `Value::get` with a `str` key, `serde_json` `src/value/index.rs`
  lines 83–89). From a test (`pa_value_at`).

## Citation re-check of the Aeneas upgrade of 2026-11-29 (human decision AU2)

The Aeneas upgrade to `nightly-2026.11.28-b434e6e` (human decision AU1; Charon `0.1.329`) changes
the pinned Rust toolchain from `nightly-2026-09-17` to `nightly-2026-11-25` (`rustc
1.102.0-nightly (739adecd4 2026-11-24)`). Human decision AU2 asks for a full re-check of every
`rust-src` citation of the external models and of the modelled behaviour behind it. Done on
2026-11-29, in a scratch clone of the repository, against the `rust-src` components of both
toolchains (`~/.rustup/toolchains/nightly-2026-{09-17,11-25}-aarch64-apple-darwin/lib/rustlib/
src/rust/library/`); std's `hashbrown` is `0.17.1` in both `library/Cargo.lock`.

**Method.** Every line citation in the docstrings and comments of
`formal/trusted/Rmcp/{Types,Funs}External.lean` was extracted (652 numeric references: the 127
`Source:` fields of `rust-src` items and every "line N" / "lines N–M" / "`file` N–M" in the
prose) and attributed to its file: the nearest file named before it in the same docstring, or
the file named right after it (`lines … of `file``). The 391 references to `rust-src` (50 files)
were each listed with the text of their first cited line and read by hand; 261 references to
crates (`/cargo/registry/…`, pinned by `PINNED_DEPS`, unchanged) and to `crates/rmcp` (the
patched copy, unchanged) were left as they are. Seven attributions of the automatic rule were
wrong in docstrings that name several files and were corrected by hand (`array/equality.rs`
48–53, 10–12, 143–145, 152–158 after a mention of `slice/mod.rs`; `slice/ascii.rs` 145–152,
162–168, 158 after a mention of `num/mod.rs`; the `HashMap` documentation, lines 37–47 and
1018–1020, after a mention of hashbrown's `src/map.rs`; `ParseIntError::kind` in a field
docstring). Each cited range of `nightly-2026-09-17` was then located in `nightly-2026-11-25`
with a line diff of the two files (`difflib`; `alloc/src/sync.rs` against its successor
`alloc/src/rcs/arc.rs`, `alloc/src/rc.rs` against `alloc/src/rcs/rc.rs`): a range whose lines all
lie in an unchanged block of the diff was renumbered mechanically, and a range touched by the
diff was compared by hand.

**Result.** Of the 391 references, 360 cite text that is identical in `nightly-2026-11-25` (146
keep their numbers, 214 were renumbered); 31 cite text that changed, in 14 places, each read in
both versions:

- `alloc/src/raw_vec/mod.rs` `RawVec::try_allocate_in`: `ptr: Unique::from(ptr.cast())` is now
  `ptr: ptr.cast()` (the field is no longer a `Unique`); same allocation and errors.
- `core/src/slice/cmp.rs` `SlicePartialEq::equal_same_length`: the `for idx in 0..len` loop is a
  `while idx < len` loop again (as before 2026-11-24); same comparisons in the same order.
- `core/src/num/mod.rs` `from_ascii_bytes_radix_impl` (`i64` and `u8` models, `IntErrorKind`
  model): the loop for short inputs (`can_not_overflow`) computes with `wrapping_mul` and
  `wrapping_add` or `wrapping_sub` instead of plain `*`, `+`, `-`; `can_not_overflow` gained a
  comment with its proof. In that loop no value leaves the range of the type (the reason for
  `can_not_overflow`), so the results are the same; the checked loop is unchanged. The model
  docstrings now say "a loop without overflow checks" instead of "an unchecked loop".
- `alloc/src/str.rs` `ToOwned for str`: a comment only.
- `core/src/unicode/unicode_data.rs`: `UNICODE_VERSION` is `(18, 0, 0)` (was 17.0.0); the
  `white_space` table cited for `char::is_whitespace` (`ExtModel.whitespaceCodePoints`) is
  identical, so the 25 code points are unchanged. `char::is_whitespace` itself is unchanged
  (moved by two lines).
- `core/src/str/pattern.rs` `Pattern for F` (char predicates) and `alloc/src/string.rs` `Pattern
  for &String`: `impl` is now `unsafe impl` (`Pattern` became an unsafe trait); same methods.
- `core/src/str/traits.rs` `Ord` and `PartialOrd` for `str`: `const impl` (and an attribute);
  same bodies.
- `alloc/src/rcs/arc.rs` `struct Arc` (moved from `alloc/src/sync.rs`): a variance attribute, a
  comment and the `unstable` attribute of the allocator parameter; same fields.
- `std/src/collections/hash/map.rs` `HashMap`, `OccupiedEntry`, `VacantEntry`,
  `std/src/collections/hash/set.rs` `HashSet`, `alloc/src/collections/btree/map.rs` `BTreeMap`:
  only the `unstable` attribute of the allocator parameter; same lines.
- `core/src/num/error.rs` `IntErrorKind`: a comment removed; same variants.

Signature changes visible in the translation, not in behaviour: `From<Vec<T>> for Arc<[T]>`
bounds its allocator by the new trait `core::alloc::AllocatorNightly` instead of
`AllocatorClone` (model `alloc.rcs.arc.ArcSlice.Insts.CoreConvertFromVec.from`, which ignores the
instance), and the `Arc` items are named `alloc::rcs::arc::…` (models renamed, human decision
AU3). **No modelled behaviour changed**; no model body changed.

Every `Source:` field of a `rust-src` item (127) now equals the one in the generated
`*External_Template.lean`, `Types.lean` or `Funs.lean` of the new translation (compared by
item name). One citation was already wrong before this upgrade and is corrected:
`String`'s `Deref::deref` cited "`self.as_str()`, lines 2835–2837" (a doc comment in
`nightly-2026-09-17`; the body was at 2896–2898), now 2946–2948.

**Outside `trusted/`.** The docstrings of `formal/proofs/` and `formal/specs/` that cite
`rust-src` were re-checked the same way (34 references, 30 renumbered):
`Proofs/External/Std.lean` and `Proofs/Internal/External.lean` (`ops/range.rs`),
`Proofs/Defs/AuthMetadata.lean` (`char/methods.rs`, `str/mod.rs`, Unicode 18.0.0),
`specs/Defs/CodecState.lean` (`time.rs`, docstring of `durationMillis`; no statement text
changed). Seventeen `ip_addr.rs` references of
`Proofs/External/Net.lean` and one of `Proofs/Internal/External.lean` still had the numbers of
`nightly-2026-06-01` (not renumbered on 2026-11-24); they were mapped from `nightly-2026-06-01`
(all identical text) and now agree with the model docstrings. `specs/Defs/IntParse.lean` states
that its citations are those of `nightly-2026-06-01` (written from the documentation, as
history) and is left unchanged.

**Runs of the upgrade** (2026-11-29, scratch clone of the repository at `b939e14` with the upgrade
committed; Aeneas `nightly-2026.11.28-b434e6e`, Charon `0.1.329`, Rust `nightly-2026-11-25`):
`scripts/aeneas-install.sh` exit 0; `scripts/aeneas-translate.sh` exit 0 twice, byte-identical
output, all 222 targets defined, no `sorry`, `Funs.lean` matching its pin; `lake build --wfail
Defs Proofs Specs Rmcp RmcpExternal` exit 0; `lean-guard.sh` `sources`, `build-log`, `axioms` (0
trusted and 0 native-code axioms, kernel replay accepted) and `aeneas-archive` exit 0;
`scripts/check-original-linkage.sh` exit 0 (Funs.lean 162 blocks: 159 identical and 3 std trait
instances equal up to committed-only fields; Types.lean 81, the templates 47 and 12, identical;
1049 constants and 53 externals elaborated) and `scripts/linkage/controls.py` 59 of 59;
`scripts/aeneas-translate.sh --check-deps` exit 0; `cargo test --locked --no-default-features
--features <translated>,macros --lib` with overflow checks and debug assertions, 889 passed on the
patch-01..10 and on the patch-01..09 copy; the meta probe of `patched-tests.yml`, 6 passed.
Clippy: `nightly-2026-11-25` as installed by `scripts/aeneas-install.sh` has no `clippy`
component (the bundle's `rust-toolchain` does not list it), so clippy was run with
`nightly-2026-09-17` on the same two copies: exit 0, 30 lines starting with `warning` with `dev`
and 22 with `test` on both, the same locations, as recorded for patches 09 and 10.

**Clippy on `nightly-2026-11-25` and human decision AU4** (2026-11-29, the `clippy` component added
to `nightly-2026-11-25` by the lead). `cargo clippy --locked --no-default-features --features
<translated>,macros --lib`, `dev` and `test` profile, on the patch-01..10 copy and on the
unpatched upstream copy (`7caec76`, same `Cargo.lock`). Before AU4 the only lint of the patched
copy outside the upstream set was a `clippy::redundant_closure` from patch 05:
`.map(|host| normalize_host(host))` in `proxy_host`. The closure stays (with the fn item
`.map(normalize_host)` Aeneas `nightly-2026.11.28-b434e6e` reports "[Error] Unimplemented" on the
higher-ranked `FnOnce` impl of `normalize_host` and exits 1, re-measured 2026-11-29), so patch 05
puts `#[allow(clippy::redundant_closure)]` with a trailing comment on `proxy_host` (AU4; precedent
AD3, QD2), on the line of the former blank line before it: no line of the patched
`metadata_resolver.rs` moves (blob `13e415c`, was `9ddab19`), and `scripts/aeneas-translate.sh`
reproduces the committed translation byte for byte. After AU4, exit 0 on all four runs: `dev`
30 lines starting with `warning` patched, 29 unpatched, the one extra being patch 05's dead_code
on `with_lookup` (stated in its header); `test` 52 on both, the same set (lint, file, message).
Lints: `dead_code` (`with_lookup` (patch 05 only); upstream: `SseEventSizeLimiter::new`,
`bounded_sse_stream`, `JSON_RPC_BODY_PREVIEW_LEN`, `json_rpc_body_preview`,
`json_rpc_parse_error_message`, `legacy_discover_response`, `extract_scope_from_header`,
`validate_custom_header`), `clippy::result_large_err` (18: `service/client.rs` 9,
`service/server.rs` 4, `streamable_http_client.rs` 3, `auth.rs` 1, `server_side_http.rs` 1),
`clippy::question_mark` and `clippy::unnecessary_to_owned` (one each in `auth.rs`); none in a
file or line that patch 05 adds. `cargo test --lib` on the patch-01..10 copy with the new patch
05: 889 passed.

## Citation re-check of the Aeneas upgrade of 2026-12-11 (human decisions AU5–AU8)

The Aeneas upgrade to `nightly-2026.12.08-0a8562f` (commit `0a8562fa`, the first of its four
lightweight release tags, the one `git describe --tags --exact-match` gives; human decision AU5)
moves Charon from `0.1.329` to `0.1.338` (commit `3f69bd9f`) and keeps the Rust toolchain
`nightly-2026-11-25` (`rustc 1.102.0-nightly (739adecd4 2026-11-24)`), Lean `v4.36.0`, Mathlib
`fc4f59e5` and the eight packages Mathlib brings in. Done on 2026-12-11 in a scratch clone of the
repository before the upgrade.

**Method.** The bundle's `rust-toolchain` names the same channel as before, `rustc -vV` of the
selected toolchain is the pinned one, and the installed `rust-src` component is the one of the
channel manifest of 2026-11-25 (`rust-src-nightly.tar.gz`, sha256 `00b0a9a9…0fc45`), the same
`rust-src` as for the citations of 2026-11-29 (AU2, previous section) and later ones written against
it. The Aeneas Lean library changed only in `backends/lean/Aeneas/Std/Core/Core.lean` (new models of
`Clone` for `()` and tuples of up to six components, after the definition at its lines 115–116),
which no docstring of the project cites. The translation was compared with the translation before
the upgrade (Aeneas `nightly-2026.11.28-b434e6e`; the committed `Funs.lean`, `Types.lean` and
`translation.json` before the upgrade, which a second scratch clone regenerated byte for byte,
`Funs.lean` matching its pin, and the two git-ignored `*External_Template.lean` files of that
regeneration). A block is the text between blank lines (the file split on lines holding only white
space, empty blocks dropped); a named block is one that declares a `def`, `impl_def`, `structure`,
`inductive` or `axiom`; files were compared as multisets of blocks, byte for byte, `Source:` fields
included. `Funs.lean`: 1209 blocks on each side, 1203 named (1172 `def`, 31 `impl_def`), the
multisets equal, only the order changed. `Types.lean`: 330 blocks, 325 named (154 `structure`, 116
`def`, 55 `inductive`), the multisets equal, only the order changed. `FunsExternal_Template.lean`:
325 of the 326 blocks before (322 of its 323 named `axiom` blocks) equal, none new; the one missing
is `core.error.Error.source.default`. `TypesExternal_Template.lean`: 49 of 49 blocks (46 of 46
named) equal, in the same order. `translation.json`: the items of its five lists (`functions`,
`types`, `globals`, `trait_decls`, `trait_impls`) compared as a multiset after dropping the fields
`def_id` and `impl_trait_def_id` (Charon's numbering): 1897 items before, 1896 after, all 1896 equal
to one before (`source` fields included) and one removed, the function `core::error::Error::source`
(`functions` 1225 to 1224; the other four lists 353, 85, 18 and 216 on both sides); 1837 distinct
`rust_name`s before, 1836 after; the top-level fields differ only in `aeneas_version` and
`charon_version`.

**Result.** No `rust-src` citation changed and no modelled behaviour changed: the toolchain whose
`rust-src` the citations name is the same, the dependency pins are unchanged
(`scripts/aeneas-translate.sh` unchanged), and every `Source:` field Aeneas generates
is the same. Model change: none in any definition kept; the template no longer declares
`core::error::Error::source` (Charon `0.1.338` no longer emits it; no generated definition called
it), so the model `core.error.Error.source.default` (`ok none`) and its lemma
`core.error.Error.source.default_spec`, which nothing else referenced, were dropped with their
docstrings and the evidence row above (human decision AU6, 2026-12-11; patch 03 now counts 13
modelled functions). The new library models of `Clone` for tuples replace no model of
`trusted/Rmcp/` (no tuple `Clone` is modelled or reached).

**Checks** (2026-12-11, in a scratch clone of the repository before the upgrade). The Rust-side runs
used the tree after the re-translation (`crates/`, the patches and `scripts/aeneas-translate.sh` are
unchanged from there to the head): `scripts/aeneas-install.sh` exit 0 (bundle sha256 `e28fcc91…`,
the committed entry); `lake update aeneas` changes only the Aeneas entry of `lake-manifest.json`;
`scripts/aeneas-translate.sh` exit 0 twice, byte-identical output, every patch applying unchanged,
all 634 targets defined, no `sorry`, 1896 translated items, `Funs.lean` sha256 `8a096ee8…` (new pin;
the `initialize` line of `InitializeResultMethod`'s `VALUE` moved from 9713 to 9728, still in a
string literal); `scripts/aeneas-translate.sh --check-deps` exit 0; `cargo test --locked
--no-default-features --features <translated>,macros --lib` with overflow checks and debug
assertions on the patched copy (`RUSTUP_TOOLCHAIN=nightly-2026-11-25`), 1057 passed; the meta probe
as the `patched-tests.yml` step runs it, exit 0, 7 passed; `scripts/aeneas-issues.sh` exit 0, all 47
standalone reproducers STILL PRESENT, two issues SKIPPED (no standalone reproducer), no retirement
candidate among the 31 hunks of its per-hunk summary; patch 03 re-measured by re-translating without
it (both workarounds still needed). After the removal of AU6 (whose Lean sources and translation the
head keeps): `lake build --wfail Defs Proofs Specs Rmcp RmcpExternal` exit 0 (4013 jobs, no
`warning:` or `error:` line); `lean-guard.sh` `sources` (198 files, the two git-ignored templates
included; 196 tracked), `build-log`, `axioms` (21184 constants in 196 modules, 5 fewer than before
the removal, only `propext`, `Classical.choice`, `Quot.sound`; 0 trusted and 0 native-code axioms;
kernel replay of 21075 constants accepted, 5 more before) and `aeneas-archive` (2227 installed files
identical to the archive with the committed digest) exit 0; statement identity, checked mechanically
between the trees before the upgrade and after the removal (comments and docstrings stripped, white
space normalised; each `theorem`/`lemma` from its keyword to the first `:=` outside brackets,
compared per file as a multiset): 3896 statements of `formal/specs/` and `formal/proofs/` before,
3895 after, the only difference the removed `core.error.Error.source.default_spec` of
`proofs/Proofs/External/Std.lean`; the 1363 `#guard_msgs` expectations of `#print axioms` and the
1363 `#print axioms` commands identical; of the 194 Lean files of `formal/specs/`, `formal/proofs/`
and `formal/trusted/Rmcp/`, all but `Proofs/External/Std.lean` and `trusted/Rmcp/FunsExternal.lean`
identical up to comments and docstrings, and these two differ only by the removed lemma and model;
`scripts/check-original-linkage.sh` on the tree after the removal (committed, clean) exit 0
(Funs.lean 705 blocks from the unmodified source: 698 identical and 7 std trait instances equal up
to committed-only fields; Types.lean 248, the templates 113 and 28 identical; 3301 constants and 137
externals elaborated) and `scripts/linkage/controls.py` on that run, 97 of 97;
`scripts/aeneas-translate.sh` once more on that tree: exit 0, translation unchanged. (The linkage
run of the first round, before the removal, gave the same figures.) Clippy, on the tree after the
re-translation (`clippy 0.1.102 (739adecd44 2026-11-24)`, the same nightly as before, so unchanged
by this upgrade): `cargo clippy --locked --no-default-features --features <translated>,macros
--lib`, profiles `dev` and `test`, on the patched copy and on the unpatched upstream copy (same
`Cargo.lock`), exit 0 on all four runs; the lints of the patched copy outside the upstream set are
patch 05's `dead_code` on `with_lookup` (`dev`) and, under `test`, eleven lints in the test module
of patch 02 in `model.rs` (`clippy::field_reassign_with_default` twice, `clippy::clone_on_copy` on
`Option<CacheScope>` nine times; pre-existing, not recorded before); none in a line a non-test hunk
adds. The eleven lints are fixed (follow-up of human decision AU8; the human decided the scope only,
these eleven lints and the TRS4F-5 wording, human decision AU9, 2026-12-12; the method below, the
one clippy suggests, is the lead's): patch 02 regenerated with struct-update syntax and
`..Default::default()` for `CompleteResult` and `ListToolsResult` in `mh21_strippable`, and the
`Option<CacheScope>` copied instead of cloned in `mh21_cacheable` and
`mh21_fill_missing_cache_hints` (same values, so the tests check the same facts). Clippy on the
patched copy after the regeneration (same command, same nightly): `test` profile exit 0 with 50
warnings instead of 61, the eleven gone and no new one, none in a line patch 02 adds; `dev` profile
exit 0 with 28 warnings. The library tests of the patched copy (the command of
`../../CONTRIBUTING.md`, "Building and checking", with overflow checks and debug assertions): 1057
passed, 0 failed, as before. Formatting: the pinned `nightly-2026-11-25` has no `rustfmt` component
installed (`scripts/aeneas-install.sh` installs the nightly with `--profile minimal`), as for
patches 11–23; the regenerated files are clean under the `rustfmt` of `nightly-2026-09-17` with the
repository's `rustfmt.toml` (that `rustfmt` the lead's choice).

## Hunk-deletion trials of 2026-12-12 (AU7)

The hunk-deletion trials of step 8 of the upgrade procedure that the Aeneas upgrade of 2026-12-11
deferred (human decision AU7), run on 2026-12-12 with the toolchain of that upgrade (Aeneas
`nightly-2026.12.08-0a8562f`, Charon `0.1.338`, Rust `nightly-2026-11-25`) for the 61 hunks that no
standalone reproducer names: every hunk of patches 04–07, 08 E1–E5, 09 M3, 17 D1, D2, 18 R3, 19 H1,
22 S1, S3, V1, J1, R1 and 23 H2, U1, E1, S1, S2, Q1, V1, V3, A1–A3, O1–O3 (the list of the registry
of `trusted/patches/README.md`, which agrees with the patch headers), and the in-context check of
the `.copied()` reason of 07 M1. Record only (human decision AU10, 2026-12-12): no hunk is retired
here; a hunk found not needed is listed as a retirement candidate, each retirement a later PR.

**Method.** In scratch clones of the repository before this record (the translation and build of the
upgrade): baseline `scripts/aeneas-translate.sh` exit 0 (all 634 targets defined, no `sorry`, 1896
translated items, `Funs.lean` matching its pin) and `lake build --wfail Defs Proofs Specs Rmcp
RmcpExternal` exit 0 (4013 jobs). Each trial reverts one hunk, one part of it or a variant of it
(below) to the text before the patch (the patch body regenerated with `diff -u` against the file as
the earlier patches leave it, the header kept), with every other hunk and patch, the Charon settings
and the scripts unchanged; runs `scripts/aeneas-translate.sh`; compares the two
`*External_Template.lean` with the baseline's; on a translation exit 0 runs the full `lake build`
above; and restores the patch and `formal/translation/`. 79 trials: 59 deletions of a whole hunk and
20 trials of a part or variant of a hunk, named by a suffix in the table (06 H9 was run only as its
two parts H9a, H9b, and 05 H2 only as H2k and H2b). Where a hunk makes independent changes, each
part reverted alone (05 H2b, 06 H5a–H5c, 06 H9a, H9b, 07 M1copied, M1b). Where the plain deletion
removes a function that a Charon `start_from` entry names (05 H2: `with_base_url`, N04; 05 H4:
`proxy_host`; 05 H6: `allowed_addresses`; 06 H6: the two `check_*_issuer` helpers; 06 H10:
`check_resource_metadata_resource`), the hunk's other changes reverted with that function kept (05
H2k, 05 H4k, H4c, 05 H6k, H6f, 06 H6a, H6b, 06 H10a); the plain deletions of 05 H4, 05 H6, 06 H6 and
06 H10 were run and stop in Charon ("failed to resolve item path … does not correspond to any item",
"Code failed to compile", exit 101, before any translation), that of 05 H2 was not run. One smaller
form for 07 M2 (M2q, the quote literal), 07 M4 (M4s, `and_then` instead of the nested match), 08 E3
(E3loop: the upstream `for` loop with its early return restored, E3's three `.to_owned()` kept) and
06 H8 (H8b, the upstream closure form, with `prim::strip_suffix` and the helper `is_root_url`, now
unused, kept). Twelve whole-hunk trials revert the hunk's changed lines but leave the items it adds
in place (unused, unreached, or still called by another hunk): 17 D1, D2 and 22 J1 their functions
in the module `prim` of patch 15; 22 R1, S1, V1 and 23 H2, U1, E1 their modules `prim`; 22 S3 its
two helpers, with the comment and `#[allow(clippy::manual_map)]` on `newest_version_with_initialize`
(a reviewer's strict deletion gave the identical outcome); 23 S1 its helpers TR12a, TR12b, which
S2's helpers call; 23 S2 its helpers TR13a–TR13c. A module `prim` that a patch header lists as an
entry of its own (patches 04–09 and 19, and the `tower.rs` module of 23) was kept whole in every
trial, so wrappers only the reverted hunk called stay, unused and not translated (04 H1, H2, H3, H5,
H6; 05 H3, H4; 06 H5, H7, H10; 07 M1, M3, M4; 08 E1; 09 M3; 19 H1; 23 S1, S2, V1, V3, A1, O2; the
template of 08 E1, for example, loses `titles_mismatch_message`). Two whole-hunk trials needed an
adjustment of another hunk of the same patch so that the copy compiles: 05 H1 with H2, H3 and
`prim::system_lookup` switched from the newtype `Lookup` to `Arc<dyn Resolve>` (types only), and 05
H6 with `this.lookup.0` (H1's newtype) kept. Every trial applied all 23 patches with `patch -p1 -F
0`; no context line of a later hunk or patch needed adjusting. The exit codes in the table are those
of Aeneas or Charon as the script reports them (the script then exits 1); line numbers are those of
the trial copy; a build's error count excludes its final "build failed" line. The logs (trial patch,
translation log, template diffs, build log) are kept outside the repository.

| Hunk | Trial | Result | Error and location, or note |
|---|---|---|---|
| 04 H1 | plain | needed | Charon "GATs cannot work with the `--lift-associated-types` option" on hybrid-array 0.4.16 (`src/traits.rs` 22:1, `src/iter.rs` 65:1, 78:5), reached from `skill.rs` 121:9 and 124:17; the LLBC is flagged with errors and the script stops |
| 04 H2 | plain | needed | Aeneas exit 1, "Early returns inside of loops are not supported yet" on `Skill::validate` (`skill.rs` 279:4-321:5), its body ignored |
| 04 H3 | plain | needed | Aeneas exit 2, "Unimplemented" on `str::strip_suffix` (`core/src/str/mod.rs` 2506:4-2508:53), `str::rsplit` (1786:4-1788:53), `RSplit::next` (`str/iter.rs` 550:12-550:49) and the `Pattern` trait (`str/pattern.rs` 103:0-103:31), then CFailure |
| 04 H4 | plain | translates; kept (decision of 2026-11-25) | exit 0; the template gains `nfkc`, `Recompositions::next` and the type `Recompositions`; build exit 1, 10 errors (`Recompositions` unknown; `collect`, `all`, `any` not fields of `Iterator`) |
| 04 H5 | plain | needed | Aeneas exit 2, `Pattern`: "Unimplemented" on `str::strip_suffix` (2506:4-2508:53), `Split::next_back` (`str/iter.rs` 589:12-589:54), `pattern.rs` 103:0-103:31, CFailure |
| 04 H6 | plain | needed | Aeneas exit 2, `Pattern` (`pattern.rs` 103:0-103:31), CFailure |
| 04 H7 | plain | needed | Aeneas exit 2, `Pattern` (`pattern.rs` 103:0-103:31), CFailure |
| 04 H8 | plain | needed | Aeneas exit 1, "Unimplemented: found a loan and its corresponding borrow in the same region abstraction" on `validate_skills` (`skill.rs` 490:4-497:1) |
| 04 H9 | plain | translates; kept (decision of 2026-11-25) | exit 0; the template gains four `ne` (`bool`, `char`, `Arc<T>`, `String` against `str`); build exit 1, 5 errors (`ne` of the generated `PartialEq` instances undefined) |
| 05 H1 | adjusted (see Method) | needed | Aeneas exit 2, "Dynamic trait types are not supported yet" at `metadata_resolver.rs` 93:0-98:1 and reqwest 0.13.5 `src/dns/resolve.rs` 21:0-21:30, CFailure |
| 05 H2 | H2k: `with_base_url` kept, the match guard and `Arc::new([])` reverted | needed | Aeneas exit 1, "Internal error, please file an issue" at `metadata_resolver.rs` 116:27-124:27 (the match guard; the body of `with_base_url` is not translated) |
| 05 H2 | H2b: `Arc::new([])` only | needed | Aeneas exit 1, "Invalid inputs for unsized cast" at 132:30-132:42 |
| 05 H3 | plain | needed | Charon "Coroutine types are not supported yet" at `metadata_resolver.rs` 83:9 (the async block of `SystemResolver`); the LLBC is flagged with errors and the script stops |
| 05 H4 | plain | not translated | Charon exit 101: the `start_from` entry `proxy_host` names no item |
| 05 H4 | H4k: `proxy_host` kept | needed | Aeneas exit 2, "Unimplemented" on the fn item `normalize_host` (262:0-264:1) and "Internal error" at `core/src/iter/traits/iterator.rs` 42:0-42:24 (`chain`), CFailure |
| 05 H4 | H4c: the closure of AU4 only | needed | Aeneas exit 1, "Unimplemented" at 255:0-257:1 and 241:4-244:28 (the fn item as `FnOnce`), as the header states |
| 05 H5 | plain | needed | Aeneas exit 2, "Internal error" at `iterator.rs` 42:0-42:24 (`chain`), CFailure |
| 05 H6 | plain, adjusted (see Method) | not translated | Charon exit 101: the `start_from` entry `allowed_addresses` names no item |
| 05 H6 | H6k: `allowed_addresses` kept, the async shell reverted | translates; kept | exit 0, templates unchanged apart from `Source:` line numbers, build exit 0: the async shell is not translated with or without the hunk; rustc then warns "method `allowed_addresses` is never used", so the translated helper would no longer be the code the shell runs |
| 05 H6 | H6f: `filter`/`collect` in `allowed_addresses` | translates; kept | exit 0; the template gains `Iterator::filter`, `Filter::next` and the type `Filter`; build exit 1, 6 errors (`Filter` unknown; `filter`, `collect`, `all`, `any` not fields of `Iterator`; `Iterator.filter.default` unknown) |
| 05 H7 | plain | translates; kept | exit 0; build exit 1, 1 error: "Invalid field `Url`: The environment does not contain `ExtModel.UrlCarrier.Url`" (`Funs.lean` 15348:14) |
| 05 H8 | plain | needed | Aeneas exit 2, `Pattern`: `str::trim_end_matches` (`str/mod.rs` 2659:4-2661:53), `pattern.rs` 103:0-103:31, CFailure |
| 05 H9 | plain | needed | Aeneas exit 2, `Pattern`: `trim_end_matches` (2659:4-2661:53), `ends_with` (1465:4-1467:53), `pattern.rs` 103:0-103:31, CFailure |
| 06 H1 | plain | needed | Aeneas exit 1, "Unimplemented" at the use of the constant (`auth.rs` 1388:15-1388:35) |
| 06 H2 | plain | needed | Aeneas exit 2, `Pattern`: `trim_end_matches`, `ends_with`, `pattern.rs` 103:0-103:31, CFailure |
| 06 H3 | plain | translates; kept | exit 0; build exit 1, 8 errors "Invalid field `Url`: … `ExtModel.UrlCarrier.Url`" (first at `Funs.lean` 15578:14) |
| 06 H4 | plain | needed | Aeneas exit 1, "Unimplemented" on the fn item `is_loopback_metadata_host` (`auth.rs` 1399:4-1408:5) and "Internal error, please file an issue" on the let-else match (1423:20-1426:35); the template gains `From<Ipv4Addr>`, `From<Ipv6Addr>` for `IpAddr` and `Host::clone` |
| 06 H5 | plain | needed | Aeneas exit 2, mixed recursive groups on the `tracing` callsite statics, as H5c (314 "Internal error" lines) |
| 06 H5 | H5a: `trim` | translates; kept | exit 0; the template gains `str::trim`; build exit 1, 1 error "Unknown identifier `core.str.Str.trim`" (`Funs.lean` 15791:15) |
| 06 H5 | H5b: `or_else` | translates; kept | exit 0; the template gains `Result::or_else`; build exit 1, 1 error "Unknown constant `Aeneas.Std.core.result.Result.or_else`" (`Funs.lean` 15823:6) |
| 06 H5 | H5c: the `tracing` events | needed | Aeneas exit 2, "Detected groups of mixed mutually recursive definitions" on the callsite statics (tracing 0.1.44, the pin then, `src/macros.rs` 885:8-896:10 and others, from `auth.rs` 1458, 1467, 1477, 1483; that static is at 871:8-882:10 in 0.1.45, section "`tracing 0.1.45`"), then 312 "Internal error" lines |
| 06 H6 | plain | not translated | Charon exit 101: the `start_from` entries `check_authorization_metadata_issuer` and `check_authorization_response_issuer` name no item |
| 06 H6 | H6a: `IssuerError` back to `AuthError` (the enum and `into_auth_error` left, unused) | needed | Aeneas exit 2, "Dynamic trait types are not supported yet" on `AuthError` (`auth.rs` 602:0-706:1), then the fatal `Not_found` |
| 06 H6 | H6b: `.map(str::to_owned)` | needed | Aeneas exit 1, "Unimplemented" and "Internal error" on the fn item `str::to_owned` (`alloc/src/str.rs` 260:4-260:32) used at `auth.rs` 2835:30-2836:31 |
| 06 H7 | plain | needed | Aeneas exit 2, `Pattern`: `strip_suffix` (2506:4-2508:53), `pattern.rs` 103:0-103:31, CFailure |
| 06 H8 | plain | needed | Aeneas exit 2, `Pattern`: `strip_suffix` (2506:4-2508:53), `pattern.rs` 103:0-103:31, CFailure |
| 06 H8 | H8b: the closure form, `prim::strip_suffix` kept | translates; kept (targets) | Aeneas exit 0, templates unchanged apart from `Source:` line numbers (the closure and its caller translate with real bodies), but the script stops: "2 target(s) have no definition" (`trim_root_slash`, `is_root_url`, the helpers H8 adds); the build of that output copied by hand exit 1, 7 errors in `proofs/Proofs/Transport/AuthMetadata/Common.lean` (the two helpers unknown, one follow-on error) |
| 06 H9 | H9a: `.to_string()` | translates; kept | exit 0; the template gains the blanket `ToString::to_string` and `Display for str`; build exit 1, 8 errors (`alloc.string.ToString.Blanket.to_string` unknown) |
| 06 H9 | H9b: `!=` | translates; kept | exit 0; the template gains four `ne` (as 04 H9); build exit 1, 8 errors |
| 06 H10 | plain | not translated | Charon exit 101: the `start_from` entry `check_resource_metadata_resource` names no item |
| 06 H10 | H10a: `starts_with`, `ends_with` | needed | Aeneas exit 2, `Pattern`: `ends_with` (1465:4-1467:53), `pattern.rs` 103:0-103:31, CFailure |
| 07 M1 | plain | needed | Aeneas exit 2, `Pattern`: `ends_with` (1465:4-1467:53), `pattern.rs` 103:0-103:31, CFailure |
| 07 M1 | M1copied: `bytes.first()`, `bytes.last()` without `.copied()` | needed | Aeneas exit 1, "Internal error, please file an issue" at `mcp_headers.rs` 67:7-67:50 (`interp/Interp.ml` line 686); the body of `requires_base64` is not translated |
| 07 M1 | M1b: `chars().any` with the `c as u32` casts | needed | Aeneas exit 1, "Unreachable" at `mcp_headers.rs` 74:13-74:55 |
| 07 M2 | plain | needed | Aeneas exit 1, "Unsupported switch scrutinee" at `mcp_headers.rs` 82:11-99:1 |
| 07 M2 | M2q: `c == '\''` | translates; kept | exit 0; build exit 1, 1 error "unexpected token '''; expected term" (`Funs.lean` 16779:20): the char literal is still printed unescaped |
| 07 M3 | plain | translates; kept | exit 0; the template gains 16 functions (`alloc::fmt::format`, `Display` instances, the base64 `Engine`) and 6 base64 types; build exit 1, 3 errors (base64 types unknown) |
| 07 M4 | plain | needed | Aeneas exit 2, `Pattern`: `strip_suffix` (2506:4-2508:53), `pattern.rs` 103:0-103:31, CFailure |
| 07 M4 | M4s: `and_then` | needed | Aeneas exit 1, "Can't end abstraction 12 as it is set as non-endable" at `mcp_headers.rs` 252:18-252:73 |
| 08 E1 | plain | translates; kept (library gap) | exit 0; the template gains `alloc::fmt::format`, `core::hint::must_use`; build exit 1, 3 errors |
| 08 E2 | plain | translates; kept (library gap) | exit 0; blanket `ToString`, `Display for str`; build exit 1, 3 errors |
| 08 E3 | plain | needed | Aeneas exit 1, "Internal error, please file an issue" at `elicitation_schema.rs` 994:8-1017:5 |
| 08 E3 | E3loop: the upstream `for` loop with its early return restored, E3's three `.to_owned()` kept | needed | the same error at the same lines |
| 08 E4 | plain | translates; kept (library gap) | as E2; build exit 1, 5 errors |
| 08 E5 | plain | translates; kept (library gap) | as E2; build exit 1, 5 errors |
| 09 M3 | plain | translates; kept | exit 0; the template gains `Map::extend`, `IntoIter::next`, `Map::into_iter` and the type `serde_json::map::IntoIter`; build exit 1, 10 errors (`serde_json.map.IntoIter` unknown; `collect`, `all`, `any` not fields of `Iterator`) |
| 17 D1 | plain | needed | Aeneas exit 2, "Internal error", "Inconsistent projection", "Unimplemented" on the derived `Deserialize` visitors (`model.rs` 1701:27, 1652:27, 1632:27), then the fatal "Can't get the list of fields of this adt" |
| 17 D2 | plain | translates; kept | exit 0; the template gains the six externals of the header (`serde_json::to_value`, `Serialize` of `String`, `Option`, `Vec`, `SerializeStruct::skip_field`, `Debug` of `serde_json::Error`); build exit 1, 8 errors (`serde_core.ser.Serializer` and others unknown) |
| 18 R3 | plain | translates; kept | exit 0; four `ne` (as 04 H9); build exit 1, 5 errors |
| 19 H1 | plain | translates; kept (library gap) | exit 0; blanket `ToString` and `Display for serde_json::Value`; build exit 1, 4 errors |
| 22 J1 | plain | needed | Aeneas exit 2, the fatal "Can't get the list of fields of this adt" on `serde_json::value::Value` |
| 22 R1 | plain | needed | Aeneas exit 2, `Pattern` (`pattern.rs` 103:0-103:31), CFailure |
| 22 S1 | plain: the two inline `tracing` events restored; S1's module `prim`, now unused, kept | needed (library gap) | Aeneas exit 2, mixed recursive groups on the `tracing` callsite statics (from `service/server.rs` 488:8-491:9 and 499:4-503:5), then 378 "Internal error" lines |
| 22 S3 | plain: its two helpers kept, unreached | translates; kept (targets) | Charon and Aeneas exit 0; only the script's target check fails: "2 target(s) have no definition" (`newest_index_with_initialize`, `is_newer_with_initialize`, the two helpers, no longer reached; a reviewer's strict deletion, the helpers removed too, gave the identical outcome: the same log lines and template diff); no build run; the template gains `Iterator::filter`, `max_by`, `Filter::next`, `Option<&T>::cloned` and the type `Filter` |
| 22 V1 | plain | needed | Aeneas exit 2, mixed recursive groups on the `tracing` callsite statics (from `tool_name_validation.rs` 112–120) and `Pattern`, then 1067 "Internal error" lines |
| 23 H2 | plain | needed | Aeneas exit 2, `Pattern` (`pattern.rs` 103:0-103:31), CFailure |
| 23 U1 | plain | translates; kept (library gap) | exit 0; the template gains `Uuid::new_v4`, `Display for Uuid`, blanket `ToString` and the type `uuid::Uuid`; build exit 1, 6 errors |
| 23 E1 | plain | needed | Aeneas exit 2, `Pattern`, CFailure |
| 23 S1 | plain | needed | Aeneas exit 2, `Pattern`, CFailure |
| 23 S2 | plain | needed | Aeneas exit 2, `Pattern`, CFailure |
| 23 Q1 | plain | needed | Aeneas exit 2, `Pattern`, CFailure |
| 23 V1 | plain | translates; kept (library gap) | exit 0; the template gains `alloc::fmt::format`, `Display` instances, `Full::new`, `poll_frame`, `BodyExt::boxed`, the `Buf` methods of `Bytes` and the types `Context`, `Frame`, `Full`; build exit 1, 7 errors |
| 23 V3 | plain | translates; kept (library gap) | exit 0; the template gains `Full::new`, `poll_frame`, `BodyExt::boxed`, the `Buf` methods and `From<&'static str>` of `Bytes` and the types `Context`, `Frame`, `Full`; build exit 1, 7 errors |
| 23 A1 | plain | needed | Aeneas exit 2, `Pattern`: `str::trim_matches` (2397:4-2399:57), `pattern.rs` 103:0-103:31, CFailure |
| 23 A2 | plain | translates; kept | exit 0; the template gains `str::trim`; build exit 1, 1 error "Unknown identifier `core.str.Str.trim`" |
| 23 A3 | plain | translates; kept | exit 0; the template gains `Iterator::filter_map`, `FilterMap::next` and the type `FilterMap`; build exit 1, 6 errors |
| 23 O1 | plain | translates; kept | as A2; build exit 1, 1 error |
| 23 O2 | plain | needed | Aeneas exit 2, `Pattern`: `strip_suffix` (2506:4-2508:53), CFailure |
| 23 O3 | plain | translates; kept | as A3; build exit 1, 6 errors |

**07 M1, the `.copied()` in context.** With every other hunk of patch 07 applied and only the two
`matches!` of `requires_base64` back to the upstream `matches!(bytes.first(), Some(b' ' | b'\t'))`
and `matches!(bytes.last(), Some(b' ' | b'\t'))`, Aeneas reports "Internal error, please file an
issue" at `mcp_headers.rs` 67:7-67:50 (`interp/Interp.ml` line 686), does not translate the body of
`requires_base64` and exits 1. This confirms the reason in the header of patch 07 (the pattern
`Some(b' ' | b'\t')` is a switch on the byte behind the reference in the `Some`): the `.copied()` is
still needed.

**Result.** No retirement candidate under step 8; with this toolchain none of these hunks retires
without a new model or dropping proved targets. Every plain deletion and every part or variant
either stops the translation (an Aeneas or Charon error) or translates and is kept. The trials that
translate are kept: 04 H4 and H9 by the decision of 2026-11-25; 05 H7 and 06 H3 for the `Url` name
clash; 07 M2q because the `lake build` fails on Aeneas printing the char literal `'\''` unescaped,
M2's own reason (no model or name clash involved); 05 H6k because the helper would no longer be
called; 06 H8b and 22 S3 because Charon and Aeneas exit 0 but the script's target check fails, two
targets of the registry having no definition (06 H8b: `trim_root_slash`, `is_root_url`, which carry
proofs; 22 S3: `newest_index_with_initialize`, `is_newer_with_initialize` (HS04c, HS04d), which
carry proofs, and no models of the four iterator externals `Iterator::filter`, `max_by`,
`Filter::next`, `Option<&T>::cloned`); and the rest because the `lake build` fails on externals
without a model, some of them library gaps no model in `trusted/` can fill (for example 05 H6f, 09
M3, 23 A3 and O3 on the library's `Iterator` without `filter`, `filter_map`, `collect`, `all`, `any`
fields, Issue 2 of `../issues/aeneas-subscriptions.md` and, for 09 M3, Issue 6 of
`../issues/aeneas-meta.md`; 08 E1 on `format!`, as `core::fmt::Arguments` is `Unit` in the Aeneas
library, and 08 E2, E4, E5 on the blanket `ToString` over `Display for str`, as the library's
`Formatter` is opaque; and 19 H1, 23 U1, V1, V3, which the table marks as library gaps) (`ne`,
`str::trim`, `Result::or_else`, `Iterator::filter`, `filter_map`, the blanket `ToString`, `format!`,
base64, `serde_json::map::IntoIter`, the `Serialize` instances, `uuid`, `Full`/`Pin`). Differences
from the reasons in the patch headers, all measured above: 04 H9 (and 06 H9b, 18 R3) now adds four
`ne` externals, `bool` among them (the header of 04 names three); the `Url` error of 05 H7 and 06 H3
now names `ExtModel.UrlCarrier.Url` (the headers: `url.Url.Url`), the same name clash. The measured
reasons of 06 H4, H5 and H8 supersede those of the registry's row 06 and of the header of patch 06
(left unchanged by the lead under the record-only scope of AU10): H4's `Host<&str>::clone` now
translates (a new external; no "unsupported nested borrows"), and H4 stays for the fn-item error
(`is_loopback_metadata_host`) and the let-else internal error; H5's `or_else` meets no fn-item
limitation, and H5 stays for `str::trim` (which no longer fails on `Pattern` but translates to an
unmodelled external, as the registry already states for 23 A2, O1) and `Result::or_else`, which have
no models, and for the `tracing` events (H5c); H8's closure translates (H8b; its "nested borrows"
retire-when is met, and the plain deletion now fails first on `Pattern`), and H8 stays for `Pattern`
(`strip_suffix`) and for its two helper targets, which carry proofs. A later retirement of any of
these hunks is the human's call (human decision AU10). 05 H4c confirms the reason of AU4, 07 M2q the
unescaped literal of M2, and 05 H6k shows that the async shell part of H6 changes no translated
block apart from `Source:` line numbers (the shell is translated neither with nor without the hunk).

## Aeneas upgrade of 2026-12-29 (human decisions AU11–AU14)

The Aeneas upgrade to `nightly-2026.12.24-e70d34e` (commit `e70d34ee`, "fix(lean): invalid index
check in `Vec::insert` model (#1613)"; human decision of 2026-12-29 to upgrade to this commit with
Lean unchanged) moves Charon from `0.1.338` (commit `3f69bd9f`) to `0.1.343` (commit `bea3fcc2`) and
keeps the Rust toolchain `nightly-2026-11-25` (`rustc 1.102.0-nightly (739adecd4 2026-11-24)`, the
bundle's `rust-toolchain` identical to that of the previous bundle), Lean `v4.36.0`, Mathlib
`fc4f59e5` and the eight packages Mathlib brings in (`lake update aeneas` changes only the Aeneas
entry of `lake-manifest.json`). The commit carries two lightweight release tags,
`nightly-2026.12.24-e70d34e` and `nightly-2026.12.25-e70d34e`; with every tag fetched into the
package clone, `git describe --tags --exact-match` gives `nightly-2026.12.24-e70d34e`, which is
pinned (rule of AU1). Done on 2026-12-29 in a scratch clone of the repository, steps 1–11 of the
upgrade procedure (`../patches/README.md`, "On an Aeneas/Charon upgrade"); the deletion trials of
step 8 for the hunks no reproducer names (as AU7) are recorded in "Hunk-deletion trials of
2026-12-29 (step 8, Aeneas nightly-2026.12.24-e70d34e)" below. Human decisions of 2026-12-29
(`../../docs/DECISIONS.md`): AU11 (the pin), AU12 (no retirement candidate, record only), AU13a and
AU13b (the marker changes below) and AU14 (the procedure text).

**Translation (steps 5–7).** `scripts/aeneas-translate.sh` exit 0 twice, byte-identical output
(`Funs.lean`, `Types.lean`, both `*External_Template.lean`, `translation.json` and the LLBC), every
patch applying unchanged, all 711 targets defined, no `sorry`, 2211 translated items, 649
`start_from` patterns matched; `Funs.lean` sha256 `257f49e5…` (new pin, was `4d8936d9…`; the three
pinned lines 11294, 16336 and 21523 keep their numbers and texts, string literals). The translation
was compared with the one before the upgrade (the committed files, which the old bundle regenerated
byte for byte in the same clone, and the two git-ignored templates of that run), with the method of
the record of 2026-12-11 above (blocks as multisets, byte for byte, `Source:` fields included).
`Funs.lean`: 1399 blocks on each side, 1389 named (1357 `def`, 32 `impl_def`), the multisets equal,
only the order changed. `Types.lean`: 367 blocks, 362 named (162 `structure`, 141 `def`, 59
`inductive`), the multisets equal, only the order changed. `FunsExternal_Template.lean`: 408 blocks,
405 named `axiom` blocks, the multisets equal, only the order changed (no entry added or removed).
`TypesExternal_Template.lean`: byte-identical (58 blocks, 55 named). `translation.json`: the items
of its five lists compared as a multiset without the fields `def_id` and `impl_trait_def_id`: 2211
items on each side (1442 `functions`, 397 `types`, 98 `globals`, 20 `trait_decls`, 254
`trait_impls`), all equal (`source` fields included); 2139 distinct `rust_name`s on each side; the
top-level fields differ only in `aeneas_version` and `charon_version`. Classification (step 6):
`Source:` line numbers only 0, renames 0, body changes 0. The translation log has the same warnings
as before (rustc's dead-code warnings in another order; one Aeneas source line in a warning moved).
No model, proof or specification changes (step 7: no template entry added or removed).

**Library and citations (step 10).** `backends/lean` of the Aeneas package, `0a8562fa` to `e70d34ee`
(four commits: two Charon updates, #1626 and #1651; #1617; #1613), changes two files.
`Aeneas/Std/Alloc/Vec.lean`: the model `Vec.insert` now succeeds for an index equal to the length
(`i.val < v.length` became `i.val ≤ v.length`, Rust's own bound) and the premise `hbound` of
`Vec.insert_spec` is weakened the same way (lines 183 and 194); neither the translation (no
`Vec.insert` in `Funs.lean`), nor a model, nor a proof names `Vec.insert` or `Vec.insert_spec`, and
the lines of the file that docstrings cite (64, `Vec.eq_iff`; 166–173, `Vec.push`) are unchanged.
`Aeneas/Extract/Extract.lean`: `getLocalFileName` now stores the file name of an extracted
declaration relative to the package root when the file lies below it (#1617). It feeds the span that
each of the five extraction attributes stores in its environment extension (the `.olean` data):
`rust_type`, `rust_trait`, `rust_fun`, `rust_trait_impl` and `rust_const`, all built by
`mkAttribute` (lines 490, 601, 657, 705 and 748). The translation uses `rust_type` and `rust_trait`
(`Types.lean`) and `rust_trait_impl` (`Funs.lean`), the models `rust_fun`, `rust_type` and
`rust_const`; only the stored file names change. The linkage check (`scripts/linkage/Dump.lean`,
`compare_env.py`) compares the number of entries of these extensions per module, not their contents.
The change is cited by no docstring and changes no definition. No other file of the library changed.
The Rust channel is unchanged, and so are the installed `rust-src` (the component of the channel
manifest of 2026-11-25, sha256 `00b0a9a9…0fc45`, as for AU2 and AU5), the dependency pins
(`PINNED_DEPS`; `scripts/aeneas-translate.sh --check-deps` exit 0) and every generated `Source:`
field, so the library diff is the only re-check: no citation and no modelled behaviour changed.
Found by the review of this upgrade: two docstrings still cited `Aeneas/Std/Vec.lean`, which no
longer exists since the upgrade of 2026-11-24 (Aeneas `fb44cb4`): the docstring of the signed-off
`Defs.CodecState.resultBytes` (text only; the definition is unchanged), which also called
`alloc.vec.Vec` a subtype (`Subtype.ext`), and the module docstring of `Specs/Model.lean`. The first
now cites `Aeneas/Std/Alloc/Vec.lean` with `Aeneas/Std/SliceDef.lean` and `alloc.vec.Vec.ext`, the
second `Aeneas/Std/Alloc/Slice.lean` (`into_vec`) and `Aeneas/Std/Alloc/Vec.lean` (`Vec.len`,
`Vec.deref`).

**Build and audit (step 9).** `lake build --wfail Defs Proofs Specs Rmcp RmcpExternal` exit 0, 4063
jobs, no `warning:` or `error:` line, against the downloaded library archive of the pinned tag (no
Aeneas module built from source); `scripts/lean-guard.sh` `sources` (223 Lean files, the two
git-ignored templates included; manifest at Aeneas `e70d34ee`), `build-log`, `axioms` (24783
constants in 221 project modules, only `propext`, `Classical.choice`, `Quot.sound`; 0 trusted and 0
native-code axioms; kernel replay of 24636 constants accepted, 147 unsafe or partial skipped; the
same figures as before the upgrade with the old bundle, in the GitHub CI run of "Lean build" on BAIF
`main` at `420b895` (2026-12-29), whose Lean files are the base's) and `aeneas-archive` (the archive
`lean-build-aeneas-arm64-apple-darwin24.6.0.tar.gz` of the pinned tag matches its committed digest,
2227 installed files identical to it) exit 0. A local pitfall: after `lake update aeneas` the
package's build directory still held the old tag's library, and the first `lake build` compiled the
164 Aeneas modules from source instead of fetching the archive; `lake build aeneas:release` (exit 0)
fetched the archive of the pinned tag, and the clean rebuild above used it. Statements, checked
mechanically between the trees before and after the upgrade (comments and docstrings stripped, white
space normalised, each `theorem`/`lemma` from its keyword to the first `:=` outside brackets, per
file as a multiset): 4501 statements in the 219 Lean files of `formal/specs/`, `formal/proofs/` and
`formal/trusted/Rmcp/`, all identical; the 1491 `#print axioms` commands and their `#guard_msgs`
expectations identical; every one of the 219 files identical up to comments and docstrings.

**Workarounds (step 8).** `scripts/aeneas-issues.sh` with the new bundle, exit 1: of the 90
standalone reproducers 87 STILL PRESENT, `meta-1` FIXED, `prompt-router-3` and `tool-router-9` ERROR
(no pattern matched); Issue 6 of `../issues/aeneas-elicitation-schema.md` and of
`../issues/aeneas-meta.md` SKIPPED (no standalone reproducer). The same script with
`--tag nightly-2026.12.08-0a8562f` the same day: exit 0, all 90 STILL PRESENT. Every other
reproducer has the same verdict and the same Charon and Aeneas exit codes under both bundles. The
two manual checks were looked at by hand: `content-2` fails in Charon on the same pattern (exit 101)
and `elicit-1` generates byte-identical Lean with both bundles. The three changed results, looked at
by hand: `meta-1` (the closure of a generic `decode` calling `T::deserialize` with
`T: for<'de> Deserialize<'de>`): Charon and Aeneas exit 0, and the generated Lean calls
`deserialize` of the `Deserialize` instance with the deserializer instance of `&Value`; Charon
PR #1721 ("Fix incorrect binder handling") closed Charon issue #1717, the region error "could not
find region". `prompt-router-3` and `tool-router-9` (`patch=none`, an `async fn`): Charon 0.1.343
translates the coroutine (Charon PR #1602) but still flags the LLBC with errors (`has_errors` true,
as with the old bundle), exit 0: instead of the two recorded warnings ("Coroutine types are not
supported yet", "Coroutines are not supported") it gives three, "Coroutines are only supported with
`--mir elaborated|optimized`", "Unsupported coroutine drop" and "Item
`repro::get::{closure#0}::DestructImpl::BuiltinAssocItemImpl(…)` caused errors; ignoring."
(`repro::call::…` for `tool-router-9`; `…` stands for `core::marker::Destruct::DropGlueMethodDef`,
the drop glue of the `async` block), and "The extraction generated 3 warnings". Aeneas exits 1 as
before, now with "unreachable", "Encountered an error when analyzing the following type declarations
group" and five "Internal error: please file an issue" on the type of the `async` block ("Could not
translate type decl 'repro::get::{async}"; 7 errors, 3 unique) instead of "Found type error in the
output of charon" and one "Internal error: please file an issue" (2 errors). The limit behind the
`opaque` entries of `ToolRoute` and `PromptRoute` is unchanged in effect (an `async fn` does not
translate); the markers' `expect` patterns no longer matched (changed below, AU13a). Per hunk (65
hunks): keep 64; 09 M4 a retirement candidate, as `meta-1` is the only reproducer naming it.

**In-context trial of 09 M4.** In a scratch clone of the upgraded tree: patch 09 with only hunk M4
reverted (the generic `decode_value` and `insert_serialized` of upstream restored, and the six
getters and five setters calling them as upstream does; hunks M1–M3, M5, M6 and the module `prim`
kept, the header kept; the patch body regenerated with `diff -u` against the file as the earlier
patches leave it), every other patch, the Charon settings and the scripts unchanged. All patches
applied with `patch -p1 -F 0`. Result in the table; the trial patch and logs are kept outside the
repository.

| Hunk | Trial | Result | Error and location, or note |
|---|---|---|---|
| 09 M4 | plain (the `prim` decode/encode wrappers kept, then unused) | needed | Charon exit 0, but the LLBC is flagged: "reading the discriminant of an opaque enum" at `model.rs` 382:9 (the `match value` of the `Deserialize` of `NumberOrString`, now reached through `T::deserialize`; as `reqparams-1`), so `scripts/aeneas-translate.sh` stops (exit 1) before Aeneas: no translation, so no build and no linkage run. Aeneas run by hand on that LLBC: exit 2, 12 "Unimplemented", 9 "Inconsistent projection", 7 "Internal error", 2 "Improperly typed constant value" and 1 "Unexpected error"; the bodies of the derived `Deserialize` visitors (`visit_map`) of `Implementation`, `Icon`, `ClientCapabilities`, `RootsCapabilities`, `SamplingCapability`, `ElicitationCapability` and `FormElicitationCapability` ignored; then the fatal "Can't get the list of fields of this adt" on `serde_core::de::Unexpected` |

**Result of step 8.** Among the hunks a reproducer names, no retirement candidate is confirmed (the
deletion trials of the hunks no reproducer names, as AU7, found no retirement candidate either:
"Hunk-deletion trials of 2026-12-29 (step 8, Aeneas nightly-2026.12.24-e70d34e)" below). M4's
remaining reasons are those of the header of patch 09 other than the Charon region error, which is
fixed: the `Deserialize` impls reached through `T::deserialize` read the discriminant of the opaque
`serde_json::Value` (`reqparams-1`) and fail in Aeneas (as `initialization-4` shows for hunks D1 and
D2 of patch 17). Retiring M4 would also need (de)serializer models for `T::deserialize` on a
`&Value` and for `serde_json::to_value`, so that the targets Y12–Y14, Y16–Y21, Y25 and Y26 keep
exact models; the wrappers `prim::decode_*` and `prim::encode_*` and their models would then go. M4
stays while `serde_json` and `serde_core` are opaque. The marker of `meta-1` then still named hunk
M4, so the per-hunk summary named M4 a candidate; the marker changes below end that (AU13b).

**Marker changes (AU13a, AU13b) and re-run** (2026-12-29, after the steps above; the pattern of
AU13a and the options of `meta-7` as changed after review round 2). AU13a: the markers of
`prompt-router-3` and `tool-router-9` expect the symptom of the new bundle, one pattern from each
tool and both specific to the coroutine: "Unsupported coroutine drop" (Charon) and `Could not
translate type decl '[^'\s]*\{async\}` (Aeneas, the type of the `async` block; the class excludes
white space, so a match cannot run across words or lines), never the generic "Internal error" alone;
the old patterns ("Coroutine types are not supported yet", "Coroutines are not supported") are kept
as history in the "Result" paragraphs of the two issue files. A new pattern cannot make a reproducer
FIXED by itself: FIXED needs no pattern to match and both tools to exit 0. AU13b: `meta-1` is
`patch=none` (its note: fixed by Charon 0.1.343, Charon issue #1717 and PR #1721), and the new
reproducer `meta-7` (`../issues/aeneas-meta.md`, Issue 7: the generic `decode` of `meta-1` called as
`decode::<Id>` with the type and `Deserialize` impl of `reqparams-1`, which matches on the opaque
`Value`; the options of `meta-1` and `--start-from mini::decode_id`, so that the impl is reached
only through `decode::<Id>` and `T::deserialize`, as in upstream's path) names hunk M4 with the
pattern "reading the discriminant of an opaque enum". The trigger is the `match` on the opaque
`Value` in the impl reached through the generic decode (the warning at `src/lib.rs` 12:9), the same
trigger as `reqparams-1`, so the two change verdict together; that `T::deserialize` reaches such an
impl in rmcp is shown by the in-context trial. A control run with `--start-from mini::decode`
instead (the generic function alone; not committed) gives no warning and FIXED with the new bundle,
so the warning comes from the instantiation. `meta-7` covers the first failure of the in-context
trial only, not the later ones (the derived `Deserialize` visitors, `serde_core::de::Unexpected`),
so a future retirement of M4 still needs the in-context trial. Measured with both bundles, the
changed reproducers alone first and then in full runs: with `nightly-2026.12.24-e70d34e`, `meta-7`
STILL PRESENT (Charon exit 0, Aeneas exit 1), `prompt-router-3` and `tool-router-9` STILL PRESENT
(Charon exit 0, Aeneas exit 1; each pattern matching its tool's log), `meta-1` FIXED; with
`nightly-2026.12.08-0a8562f`, `meta-7` STILL PRESENT (the same exit codes, and the four region
warnings of `meta-1` as well), `meta-1` STILL PRESENT, `prompt-router-3` and `tool-router-9` ERROR
(no pattern matched; the old bundle gives the old symptom). Full runs (91 standalone reproducers):
exit 0, 90 STILL PRESENT (`meta-7`, `prompt-router-3` and `tool-router-9` among them) and `meta-1`
(`patch=none`) FIXED, no ERROR; per hunk keep for all 65 hunks (09 M4 by `meta-7`), no retirement
candidate. With `--tag nightly-2026.12.08-0a8562f`: exit 1, 89 STILL PRESENT (`meta-1` and `meta-7`
among them) and `prompt-router-3` and `tool-router-9` ERROR (no pattern matched), as expected of
markers that record the new bundle's symptom; per hunk keep for all 65 hunks. Every other reproducer
has the same verdict and the same Charon and Aeneas exit codes in both runs as in the two runs of
step 8 above, and both runs give the same verdicts and exit codes before and after the changes of
review round 2. The two manual checks and the two issues without a standalone reproducer as above.

**Changes that could touch a recorded workaround** (to guide the deletion trials of the section
"Hunk-deletion trials of 2026-12-29 (step 8, Aeneas nightly-2026.12.24-e70d34e)", below). Aeneas
`0a8562fa..e70d34ee`: the two Charon updates (#1626, #1651), the file names of #1617 and the
`Vec::insert` fix of #1613; none names a recorded Aeneas issue. Charon `3f69bd9f..bea3fcc2` (102
commits): #1602 translates coroutines (the async parts: 05 H3, the async shell of 05 H6, the async
methods behind 24 L1, L2 and the helper of G1, the `opaque` entries of `ToolRoute` and
`PromptRoute`, the coroutines named in patches 25 and 26; the reproducers show that Aeneas still
fails on them); #1708 resolves builtin impls in the front end (it could touch the workarounds for
function items used as closures or `FnOnce`: 05 H4c (AU4), 09 M1 (`meta-2`), 10 T1 (`task-2`), 13 P1
(`prompt-1`), 16 S3 (`subscriptions-5`), 17 D1 (`initialization-5`), 29 D1; their reproducers are
STILL PRESENT); #1711 and #1714 change `--lift-associated-types` (the GATs of 04 H1 and of the
service layer behind patches 24–26); #1721 fixes the binder handling (`meta-1`, above); #1704
(`rustc_bodysnatcher`) copies the MIR that rustc steals; #1713 catches recursive type
translation; #1715 matches closure methods with patterns that start with an impl block (the
`{impl …}` patterns of the `opaque` and `start_from` settings; every pattern still matches as
before, above); #1716 orders bodies more stably (the translation's block order changed, its blocks
did not); #1725 and #1726 change the item maps (the names of untranslated items); #1695 (an option
to extract foreign types without their functions) and #1718 (`--start-from-attribute`), not used
here.

**Checks** (2026-12-29). `scripts/aeneas-install.sh` exit 0 (bundle sha256 `3647b5d8…`, the new
committed entry; Charon `0.1.343` at `bea3fcc2`, the Rust nightly and the Lean toolchain as before);
`lake update aeneas` and `lake build aeneas:release` exit 0; `scripts/aeneas-translate.sh` exit 0
twice in the working clone and once more in a second scratch clone of the committed tree
(translation unchanged, working tree clean), figures above;
`scripts/aeneas-translate.sh --check-deps` exit 0 in that clone; the library tests of the patched
copy (`cargo test --locked --no-default-features --features <translated>,macros --lib` with overflow
checks and debug assertions, `RUSTUP_TOOLCHAIN=nightly-2026-11-25`) 1179 passed, 0 failed; the meta
probe as the `patched-tests.yml` step runs it, exit 0, 7 passed; `scripts/check-original-linkage.sh`
on that committed tree exit 0 (Funs.lean 722 blocks from the unmodified source: 714 identical and 8
std trait instances equal up to committed-only fields; Types.lean 252, the functions template 126
and the types template 30 identical, with the 3 allowed SDK blocks; 3354 constants and 152 externals
elaborated, 69 generated instances of committed-only types) and `scripts/linkage/controls.py` on
that run, 111 of 111. Clippy (`clippy 0.1.102 (739adecd44 2026-11-24)`, the same nightly as before,
so unchanged by this upgrade), profiles `dev` and `test`, on the patched copy and on the unpatched
upstream copy of the linkage run (same `Cargo.lock`), each run as
`cargo clippy --locked --no-default-features --features <translated>,macros --lib`: exit 0 on all
four runs, 28 and 50 warnings on the patched copy, 27 and 50 on the unpatched one; the only lint of
the patched copy outside the upstream set is patch 05's `dead_code` on `with_lookup` (`dev`), as
before. The patches, `crates/` and the scripts (but for comment lines) are the same in every commit
of the upgrade after the re-translation, so these runs hold for its head.

## Hunk-deletion trials of 2026-12-29 (step 8, Aeneas nightly-2026.12.24-e70d34e)

The hunk-deletion trials of step 8 of the upgrade procedure (`../patches/README.md`, "On an
Aeneas/Charon upgrade") for the Aeneas upgrade of 2026-12-29 (section above), run on 2026-12-29 with
its toolchain (Aeneas `nightly-2026.12.24-e70d34e`, Charon `0.1.343`, Rust `nightly-2026-11-25`), as
the trials of 2026-12-12 did for the toolchain before (section "Hunk-deletion trials of 2026-12-12
(AU7)"). Record only (human decision of 2026-12-29, as AU7 and AU10): the retirement candidates are
listed, no hunk is deleted from a committed patch, and each patch would be retired later in a PR of
its own.

**Scope.** 76 hunks, read from the patch headers and the `repro` markers of `../issues/*.md` (the
markers name 65 hunks, each by a reproducer STILL PRESENT with this toolchain; 09 M4, named by
`meta-7` since AU13b, is also trialled in context in the section above): every hunk of the five
patches without an issue file, 03 (hunks 1, 2), 04 (H1–H9), 05 (H1–H9), 06 (H1–H10) and 07 (M1–M4),
and the 42 hunks of the later patches that no marker names: 08 E1–E5, 09 M3, 17 D1, D2, 18 R3, 19
H1, 22 S1, S3, V1, J1, R1, 23 H2, U1, E1, S1, S2, Q1, V1, V3, A1–A3, O1–O3, 24 L1, L2, 27 B1, B2, F,
A, N, G, 29 T1, M1, I1, D1 and 30 G. Against the 61 hunks of the trials of 2026-12-12: the same 61,
and 15 more, the two hunks of patch 03 (re-measured on 2026-12-11 by re-translating without them,
outside those trials; registry, "Before 2026-12-29") and the 13 hunks that no marker names in the
patches added after 2026-12-12 (24 L1, L2; 27 B1, B2, F, A, N, G; 29 T1, M1, I1, D1; 30 G). Not in
scope: patch 01 (the reviewed `request_state_wire` refactor, rule D2, no workaround hunk) and patch
02 (tests only); the 65 hunks a marker names, which stay by rule while a reproducer naming them is
STILL PRESENT (so patches 10–16, 20, 21, 25, 26 and 28 have no hunk in scope); the parts of a named
hunk that no reproducer covers, which stay with their hunk (for example the helper of 24 G1, or the
`!=` of 28 E1, whose reason, the `ne` fields, 27 G and 29 I1 measure here); and the Charon settings.

**Method.** That of the trials of 2026-12-12 (their Method paragraph), in scratch clones of the
upgraded tree (commit `d58e86d`, before this record), up to six trials at a time, each in a clone of
its own: baseline `scripts/aeneas-translate.sh` exit 0 (all 711 targets defined, no `sorry`, 2211
translated items, 649 `start_from` patterns matched, `Funs.lean` matching its pin, the working tree
unchanged) and `lake build --wfail Defs Proofs Specs Rmcp RmcpExternal` exit 0 (4063 jobs, no
`warning:` or `error:` line). 96 trials: the 79 of 2026-12-12, rerun with their trial patches (74
byte for byte, the five of patch 22 with the current header of that patch, their bodies identical;
the bodies of patches 04–09, 17–19 and 23 are unchanged since 2026-12-12, that of 22 differs only in
its `index` line), and 17 new: 03 1, 2; 24 L1, L2 and the variants L1k, L2k; 27 B1, B2, F (its three
`format!` together), A, N, G (both `!=`); 29 T1, M1, I1, D1; 30 G (`value_get` removed and
`Value::get` restored at its five calls, in hunks N, C, V and A). A new trial patch is made as on
2026-12-12: the hunk reverted to the upstream text in the file as the earlier patches leave it, the
body regenerated with `diff -u`, the header kept. Every trial patch applies with `patch -p1 -F 0`,
and every later patch, 24–30 included, applies after it unchanged. As on 2026-12-12, a module `prim`
that a patch header lists as an entry of its own was kept whole, so wrappers only the reverted hunk
called stay, unused and not translated (the template of 19 H1, for example, loses
`prim::value_to_string`). The plain deletions of 24 L1 and L2 remove `list_tools_result` and
`list_prompts_result`, which Charon `start_from` entries name; L1k and L2k restore the upstream arm
in the async `handle_request` with the helper kept, then unused (as 05 H6k). Each trial:
`scripts/aeneas-translate.sh`; the two `*External_Template.lean` compared with the baseline's
(declared names); on exit 0 the full `lake build` above (where only the script's target check fails,
the build of that output copied by hand, as for 06 H8b on 2026-12-12); when the build passes,
`scripts/check-original-linkage.sh` on a scratch commit of the trial state (the patch and the
translation), in which the sha256 of `Funs.lean` in `trusted/translation-pins.txt` is set to the
trial's after a check that the three pinned lines keep their numbers and texts, as a retirement PR
would do (without it the run stops at its gate `scripts/lean-guard.sh sources`, as a first run of 24
L2k did after its text comparison passed); then the patch and `formal/translation/` restored. Exit
codes, line numbers and error counts as on 2026-12-12 (Aeneas or Charon as the script reports them;
lines of the trial copy; a build's count without its final "build failed" line). The logs (trial
patch, translation log, template names and diffs, build and linkage logs) are kept outside the
repository.

| Hunk | Trial | Stage reached | Result | First error and location, or note | 2026-12-12 |
|---|---|---|---|---|---|
| 03 1 | plain | Aeneas | needed | Aeneas exit 1, "Unreachable" at `request_state.rs` 534:21-536:21 (the `match options.ttl` of `seal_at`) | not in the trials; the same error on 2026-12-11 at 531:21-533:21, without either hunk (hunk 2, kept here, adds three lines above `seal_at`) |
| 03 2 | plain | Aeneas | needed | Aeneas exit 1, "Arrow types are not supported yet" and "Internal error: please file an issue" at `request_state.rs` 137:4-137:48 (the variant constructor `RequestStateError::Deserialization` as a function), then "Arrow types" on `open_json_with` (521:4-528:5), whose body is not translated (the template gains `open_json_with`) | not in the trials; the same error on 2026-12-11 |
| 04 H1 | plain | Charon | needed | Charon "GATs cannot work with the `--lift-associated-types` option" (24 warnings) on hybrid-array 0.4.16 (`src/traits.rs` 22:1, `src/iter.rs` 65:1, 78:5), reached from `skill.rs` 121:9, 124:17 and 586:12; the LLBC is flagged with errors and the script stops | same |
| 04 H2 | plain | Aeneas | needed | Aeneas exit 1, "Early returns inside of loops are not supported yet" on `Skill::validate` (`skill.rs` 279:4-321:5) | same |
| 04 H3 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`: `str::strip_suffix` (`str/mod.rs` 2506:4-2508:53), `str::rsplit` (1786:4-1788:53), `RSplit::next` (`str/iter.rs` 550:12-550:49), `pattern.rs` 103:0-103:31, CFailure | same |
| 04 H4 | plain | Lean build | translates; kept (decision of 2026-11-25) | exit 0; the template gains `nfkc`, `Recompositions::next` and the type `Recompositions`; build exit 1, 10 errors (`Recompositions` unknown; `collect`, `all`, `any` not fields of `Iterator`) | same |
| 04 H5 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`: `strip_suffix` (2506:4-2508:53), `Split::next_back` (`str/iter.rs` 589:12-589:54), `pattern.rs` 103:0-103:31, CFailure | same |
| 04 H6 | plain | Aeneas | needed | Aeneas exit 2, `Pattern` (`pattern.rs` 103:0-103:31), CFailure | same |
| 04 H7 | plain | Aeneas | needed | Aeneas exit 2, `Pattern` (`pattern.rs` 103:0-103:31), CFailure | same |
| 04 H8 | plain | Aeneas | needed | Aeneas exit 1, "Unimplemented: found a loan and its corresponding borrow in the same region abstraction" on `validate_skills` (`skill.rs` 490:4-497:1) | same |
| 04 H9 | plain | Lean build | translates; kept (decision of 2026-11-25) | exit 0; the template gains five `ne` (`bool`, `char`, `Arc<T>`, `String` against `str` and against `&str`); build exit 1, 7 errors ("fail to show termination" and "is not a definition" on the `PartialEq` instances of `char`, `str` and `&str`, `ne` unknown) | four `ne` (no `&str`), 5 errors |
| 05 H1 | adjusted (as on 2026-12-12) | Aeneas | needed | Aeneas exit 2, "Dynamic trait types are not supported yet" at `metadata_resolver.rs` 93:0-98:1 and reqwest 0.13.5 `src/dns/resolve.rs` 21:0-21:30, CFailure | same |
| 05 H2 | H2k: `with_base_url` kept, the match guard and `Arc::new([])` reverted | Aeneas | needed | Aeneas exit 1, "Internal error, please file an issue" at `metadata_resolver.rs` 116:27-124:27 | same |
| 05 H2 | H2b: `Arc::new([])` only | Aeneas | needed | Aeneas exit 1, "Invalid inputs for unsized cast" at 132:30-132:42 | same |
| 05 H3 | plain | Charon | needed | Charon warns "Coroutines are only supported with `--mir elaborated\|optimized`" at `metadata_resolver.rs` 83:18 (the `async move` block), its front end panics three times ("`…::resolve::{closure#0}` is not callable", Charon's `full_def.rs` 425:42), with "Unsupported coroutine drop" after the second; the LLBC is flagged with errors and the script stops | other messages: "Coroutine types are not supported yet" at 83:9; the same stage |
| 05 H4 | plain | Charon | not translated | Charon exit 101: the `start_from` entry `proxy_host` names no item | same |
| 05 H4 | H4k: `proxy_host` kept | Aeneas | needed | Aeneas exit 2, "Unimplemented" on the fn item `normalize_host` (262:0-264:1) and "Internal error" at `core/src/iter/traits/iterator.rs` 42:0-42:24 (`chain`), CFailure | same |
| 05 H4 | H4c: the closure of AU4 only | Aeneas | needed | Aeneas exit 1, "Unimplemented" at 255:0-257:1 and 241:4-244:28 (the fn item as `FnOnce`) | same |
| 05 H5 | plain | Aeneas | needed | Aeneas exit 2, "Internal error" at `iterator.rs` 42:0-42:24 (`chain`), CFailure | same |
| 05 H6 | plain, adjusted (as on 2026-12-12) | Charon | not translated | Charon exit 101: the `start_from` entry `allowed_addresses` names no item | same |
| 05 H6 | H6k: `allowed_addresses` kept, the async shell reverted | linkage | builds; kept | exit 0, the templates and the translation unchanged but for source line numbers (`Source:` lines, `translation.json` spans), build exit 0, linkage check exit 0 (as for the baseline); rustc warns "method `allowed_addresses` is never used" | translates and builds; linkage not run |
| 05 H6 | H6f: `filter`/`collect` in `allowed_addresses` | Lean build | translates; kept | exit 0; the template gains `Iterator::filter`, `Filter::next` and the type `Filter`; build exit 1, 6 errors (`Filter` unknown; `filter`, `collect`, `all`, `any` not fields of `Iterator`) | same |
| 05 H7 | plain | Lean build | translates; kept | exit 0; build exit 1, 1 error "Invalid field `Url`: The environment does not contain `ExtModel.UrlCarrier.Url`" (`Funs.lean` 17130:14) | same |
| 05 H8 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`: `str::trim_end_matches` (`str/mod.rs` 2659:4-2661:53), `pattern.rs` 103:0-103:31, CFailure | same |
| 05 H9 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`: `trim_end_matches` (2659:4-2661:53), `ends_with` (1465:4-1467:53), `pattern.rs` 103:0-103:31, CFailure | same |
| 06 H1 | plain | Aeneas | needed | Aeneas exit 1, "Unimplemented" at the use of the constant (`auth.rs` 1388:15-1388:35) | same |
| 06 H2 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`: `trim_end_matches`, `ends_with`, `pattern.rs` 103:0-103:31, CFailure | same |
| 06 H3 | plain | Lean build | translates; kept | exit 0; build exit 1, 8 errors "Invalid field `Url`: … `ExtModel.UrlCarrier.Url`" (first at `Funs.lean` 17360:14) | same |
| 06 H4 | plain | Aeneas | needed | Aeneas exit 1, "Unimplemented" on the fn item `is_loopback_metadata_host` (`auth.rs` 1399:4-1408:5) and "Internal error, please file an issue" on the let-else match (1423:20-1426:35); the template gains `From<Ipv4Addr>`, `From<Ipv6Addr>` for `IpAddr` and `Host::clone` | same |
| 06 H5 | plain | Aeneas | needed | Aeneas exit 2, mixed recursive groups on the `tracing` callsite statics, as H5c (514 "Internal error" lines) | same (314 lines) |
| 06 H5 | H5a: `trim` | Lean build | translates; kept | exit 0; the template gains `str::trim`; build exit 1, 1 error "Unknown identifier `core.str.Str.trim`" (`Funs.lean` 17573:15) | same |
| 06 H5 | H5b: `or_else` | Lean build | translates; kept | exit 0; the template gains `Result::or_else`; build exit 1, 1 error "Unknown constant `Aeneas.Std.core.result.Result.or_else`" (`Funs.lean` 17605:6) | same |
| 06 H5 | H5c: the `tracing` events | Aeneas | needed | Aeneas exit 2, "Detected groups of mixed mutually recursive definitions" on the callsite statics (tracing 0.1.45, `src/macros.rs` 871:8-882:10 and 2771:8-2780:10, from `auth.rs` 1458, 1467, 1477, 1483), then 512 "Internal error" lines | same groups (tracing 0.1.44), 312 lines |
| 06 H6 | plain | Charon | not translated | Charon exit 101: the `start_from` entries `check_authorization_metadata_issuer` and `check_authorization_response_issuer` name no item | same |
| 06 H6 | H6a: `IssuerError` back to `AuthError` | Aeneas | needed | Aeneas exit 2, "Dynamic trait types are not supported yet" on `AuthError` (`auth.rs` 602:0-706:1), then the fatal `Not_found` | same |
| 06 H6 | H6b: `.map(str::to_owned)` | Aeneas | needed | Aeneas exit 1, "Unimplemented" and "Internal error" on the fn item `str::to_owned` (`alloc/src/str.rs` 260:4-260:32) used at `auth.rs` 2835:30-2836:31 | same |
| 06 H7 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`: `strip_suffix` (2506:4-2508:53), `pattern.rs` 103:0-103:31, CFailure | same |
| 06 H8 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`: `strip_suffix` (2506:4-2508:53), `pattern.rs` 103:0-103:31, CFailure | same |
| 06 H8 | H8b: the closure form, `prim::strip_suffix` kept | target check | translates; kept (targets) | Aeneas exit 0, but the script stops: "2 target(s) have no definition" (`trim_root_slash`, `is_root_url`); the build of that output copied by hand exit 1, 7 errors in `proofs/Proofs/Transport/AuthMetadata/Common.lean` (the two helpers unknown, one follow-on error) | same |
| 06 H9 | H9a: `.to_string()` | Lean build | translates; kept | exit 0; the template gains the blanket `ToString::to_string` and `Display for str`; build exit 1, 8 errors | same |
| 06 H9 | H9b: `!=` | Lean build | translates; kept | exit 0; the template gains five `ne` (as 04 H9); build exit 1, 10 errors | four `ne`, 8 errors |
| 06 H10 | plain | Charon | not translated | Charon exit 101: the `start_from` entry `check_resource_metadata_resource` names no item | same |
| 06 H10 | H10a: `starts_with`, `ends_with` | Aeneas | needed | Aeneas exit 2, `Pattern`: `ends_with` (1465:4-1467:53), `pattern.rs` 103:0-103:31, CFailure | same |
| 07 M1 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`: `ends_with` (1465:4-1467:53), `pattern.rs` 103:0-103:31, CFailure | same |
| 07 M1 | M1copied: `bytes.first()`, `bytes.last()` without `.copied()` | Aeneas | needed | Aeneas exit 1, "Internal error, please file an issue" at `mcp_headers.rs` 88:7-88:50; the body of `requires_base64` is not translated | the same error at 67:7-67:50 |
| 07 M1 | M1b: `chars().any` with the `c as u32` casts | Aeneas | needed | Aeneas exit 1, "Unreachable" at `mcp_headers.rs` 95:13-95:55 | the same error at 74:13-74:55 |
| 07 M2 | plain | Aeneas | needed | Aeneas exit 1, "Unsupported switch scrutinee" at `mcp_headers.rs` 103:11-120:1 | the same error at 82:11-99:1 |
| 07 M2 | M2q: `c == '\''` | Lean build | translates; kept | exit 0; build exit 1, 1 error "unexpected token '''; expected term" (`Funs.lean` 18735:20): the char literal is still printed unescaped | same |
| 07 M3 | plain | Lean build | translates; kept | exit 0; the template gains 16 functions (`alloc::fmt::format`, `Display` instances, the base64 `Engine`) and 6 base64 types; build exit 1, 3 errors (base64 types unknown) | same |
| 07 M4 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`: `strip_suffix` (2506:4-2508:53), `pattern.rs` 103:0-103:31, CFailure | same |
| 07 M4 | M4s: `and_then` | Aeneas | needed | Aeneas exit 1, "Can't end abstraction 12 as it is set as non-endable" at `mcp_headers.rs` 384:18-384:73 | the same error at 252:18-252:73 |
| 08 E1 | plain | Lean build | translates; kept (library gap) | exit 0; the template gains `alloc::fmt::format`, `core::hint::must_use`; build exit 1, 3 errors | same |
| 08 E2 | plain | Lean build | translates; kept (library gap) | exit 0; blanket `ToString`, `Display for str`; build exit 1, 3 errors | same |
| 08 E3 | plain | Aeneas | needed | Aeneas exit 1, "Internal error, please file an issue" at `elicitation_schema.rs` 994:8-1017:5 | same |
| 08 E3 | E3loop: the upstream `for` loop with its early return, E3's three `.to_owned()` kept | Aeneas | needed | the same error at the same lines | same |
| 08 E4 | plain | Lean build | translates; kept (library gap) | as E2; build exit 1, 5 errors | same |
| 08 E5 | plain | Lean build | translates; kept (library gap) | as E2; build exit 1, 5 errors | same |
| 09 M3 | plain | Lean build | translates; kept | exit 0; the template gains `Map::extend`, `IntoIter::next`, `Map::into_iter` and the type `serde_json::map::IntoIter`; build exit 1, 10 errors (`serde_json.map.IntoIter` unknown; `collect`, `all`, `any` not fields of `Iterator`) | same |
| 17 D1 | plain | Aeneas | needed | Aeneas exit 2, "Internal error", "Inconsistent projection", "Unimplemented" on the derived `Deserialize` visitors (`model.rs` 1701:27, 1652:27, 1632:27), then the fatal "Can't get the list of fields of this adt" | same |
| 17 D2 | plain | Lean build | translates; kept | exit 0; the template gains the six externals of the header; build exit 1, 8 errors (`serde_core.ser.Serializer` and others unknown) | same |
| 18 R3 | plain | Lean build | translates; kept | exit 0; five `ne` (as 04 H9); build exit 1, 7 errors | four `ne`, 5 errors |
| 19 H1 | plain | Lean build | translates; kept (library gap) | exit 0; blanket `ToString` and `Display for serde_json::Value`; build exit 1, 4 errors | same |
| 22 J1 | plain | Aeneas | needed | Aeneas exit 2, the fatal "Can't get the list of fields of this adt" on `serde_json::value::Value` | same |
| 22 R1 | plain | Aeneas | needed | Aeneas exit 2, `Pattern` (`pattern.rs` 103:0-103:31), CFailure | same |
| 22 S1 | plain: the two inline `tracing` events restored, S1's module `prim` kept | Aeneas | needed (library gap) | Aeneas exit 2, mixed recursive groups on the `tracing` callsite statics (from `service/server.rs` 488:8-491:9 and 499:4-503:5), then 604 "Internal error" lines | same groups (tracing 0.1.44), 378 lines |
| 22 S3 | plain: its two helpers kept, unreached | target check | translates; kept (targets) | Charon and Aeneas exit 0, but the script stops: "2 target(s) have no definition" (`newest_index_with_initialize`, `is_newer_with_initialize`); the template gains `Iterator::filter`, `max_by`, `Filter::next`, `Option<&T>::cloned` and the type `Filter`; the build of that output copied by hand exit 1, 10 errors (`Filter` unknown; `filter`, `collect`, `all`, `any`, `max_by` not fields of `Iterator`; the two defaults and `cloned` unknown) | same; no build run then |
| 22 V1 | plain | Aeneas | needed | Aeneas exit 2, mixed recursive groups on the `tracing` callsite statics (from `tool_name_validation.rs` 112–120) and `Pattern` (`ends_with`, `pattern.rs` 103:0-103:31), then 1247 "Internal error" lines | same (tracing 0.1.44), 1067 lines |
| 23 H2 | plain | Aeneas | needed | Aeneas exit 2, `Pattern` (`pattern.rs` 103:0-103:31), CFailure | same |
| 23 U1 | plain | Lean build | translates; kept (library gap) | exit 0; the template gains `Uuid::new_v4`, `Display for Uuid`, blanket `ToString` and the type `uuid::Uuid`; build exit 1, 6 errors | same |
| 23 E1 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`, CFailure | same |
| 23 S1 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`, CFailure | same |
| 23 S2 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`, CFailure | same |
| 23 Q1 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`, CFailure | same |
| 23 V1 | plain | Lean build | translates; kept (library gap) | exit 0; the template gains `alloc::fmt::format`, `Display` instances, `Full::new`, `poll_frame`, `BodyExt::boxed`, the `Buf` methods of `Bytes` and the types `Context`, `Frame`, `Full`; build exit 1, 7 errors | same |
| 23 V3 | plain | Lean build | translates; kept (library gap) | exit 0; the template gains `Full::new`, `poll_frame`, `BodyExt::boxed`, the `Buf` methods and `From<&'static str>` of `Bytes` and the types `Context`, `Frame`, `Full`; build exit 1, 7 errors | same |
| 23 A1 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`: `str::trim_matches` (2397:4-2399:57), `pattern.rs` 103:0-103:31, CFailure | same |
| 23 A2 | plain | Lean build | translates; kept | exit 0; the template gains `str::trim`; build exit 1, 1 error "Unknown identifier `core.str.Str.trim`" | same |
| 23 A3 | plain | Lean build | translates; kept | exit 0; the template gains `Iterator::filter_map`, `FilterMap::next` and the type `FilterMap`; build exit 1, 6 errors | same |
| 23 O1 | plain | Lean build | translates; kept | as A2; build exit 1, 1 error | same |
| 23 O2 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`: `strip_suffix` (2506:4-2508:53), CFailure | same |
| 23 O3 | plain | Lean build | translates; kept | as A3; build exit 1, 6 errors | same |
| 24 L1 | plain: the arm restored, `list_tools_result` removed | Charon | not translated | Charon exit 101: the `start_from` entry `list_tools_result` names no item | not trialled (patch added after 2026-12-12) |
| 24 L1 | L1k: the arm restored, `list_tools_result` kept | linkage | builds; kept | exit 0, the templates and the translation unchanged but for source line numbers (`Source:` lines, `translation.json` spans), build exit 0, linkage check exit 0 (as for the baseline); rustc warns "function `list_tools_result` is never used" | not trialled |
| 24 L2 | plain: the arm restored, `list_prompts_result` removed | Charon | not translated | Charon exit 101: the `start_from` entry `list_prompts_result` names no item | not trialled |
| 24 L2 | L2k: the arm restored, `list_prompts_result` kept | linkage | builds; kept | exit 0, the templates and the translation unchanged but for source line numbers (`Source:` lines, `translation.json` spans), build exit 0, linkage check exit 0 (as for the baseline); rustc warns "function `list_prompts_result` is never used" | not trialled |
| 27 B1 | plain | Lean build | translates; kept | exit 0; the template gains the nine functions of the header (`Full::from(String)`, `BodyExt::boxed`, `Full::poll_frame`, three `Buf` methods and `From<String>` of `Bytes`, the blanket `ToString`, `Display for str`) and the types `Context`, `Frame`, `Full`; build exit 1, 7 errors (`Context`, `Frame`, `Full` unknown) | not trialled (patch added after 2026-12-12) |
| 27 B2 | plain | Lean build | translates; kept | exit 0; the template gains the seven functions of the header and the same three types; build exit 1, 7 errors | not trialled |
| 27 F | plain: its three `format!` | Lean build | translates; kept | exit 0; the template gains `alloc::fmt::format`, `Display` of `str`, `String`, `Cow<str>` and `&T`, `Borrow` of `&T`, the `Join` of `[&str]` and `core::hint::must_use`; build exit 1, 24 errors (`borrow`, `fmt` not fields, "fail to show termination", …) | not trialled |
| 27 A | plain: in `validate_initialize_method_header` (hunk K), the upstream `get_all`, `next`, `!=` and `format!` | Lean build | translates; kept | exit 0; the template gains `get_all`, `GetAll::iter`, `ValueIter::next`, `HeaderValue::from_static`, `as_bytes`, the `PartialEq` of `&HeaderValue`, five `ne`, `format!`, `Display` of `str`, `String`, `Cow<str>`, `must_use`, three methods of the sealed `AsHeaderName` for `&str` and the types `Entry`, `GetAll`, `ValueIter`, `TryEntryError`; build exit 1, 4 errors (`Entry`, `TryEntryError` unknown) | not trialled |
| 27 N | plain | Lean build | translates; kept | exit 0; the template gains `Full::new`, `BodyExt::boxed`, `poll_frame`, three `Buf` methods and `From<&'static str>` of `Bytes` and the types `Context`, `Frame`, `Full`; build exit 1, 7 errors | not trialled |
| 27 G | plain: both `!=` | Lean build | translates; kept | exit 0; five `ne` (as 04 H9); build exit 1, 7 errors | not trialled |
| 29 T1 | plain | Aeneas | needed | Aeneas exit 2, `Pattern` (`pattern.rs` 103:0-103:31), CFailure | not trialled (patch added after 2026-12-12) |
| 29 M1 | plain | Aeneas | needed | Aeneas exit 2, `Pattern`: `str::rsplit_once` (`str/mod.rs` 2024:4-2026:53, used at `skill_catalog.rs` 749:20-750:25), `pattern.rs` 103:0-103:31, CFailure | not trialled |
| 29 I1 | plain | Lean build | translates; kept | exit 0; five `ne` (as 04 H9); build exit 1, 7 errors | not trialled |
| 29 D1 | plain | Aeneas | needed | Aeneas exit 1, "Unimplemented" at `skill_catalog.rs` 412:33-412:63 (`map(Into::into)`); the body of `directory_child` is not translated | not trialled |
| 30 G | plain | Lean build | translates; kept | exit 0; the template gains `Value::get` and the methods `index_into`, `index_into_mut`, `index_or_insert` of the sealed `serde_json::value::Index` for `str` and `&T`; build exit 1, 11 errors (five "Unknown constant `serde_json.value.Value.get`", three "Invalid field" on `index_into`, `index_into_mut`, `index_or_insert`, "fail to show termination", "`Serde_jsonValueIndexIndex` is not a definition", "unused `partial_fixpoint`") | not trialled (patch added after 2026-12-12) |

**Result.** No retirement candidate: no hunk passes the translation, the build and the linkage check
without it. Needed (the translation stops without the hunk, or without each part or variant tried):
03 1, 2; 04 H1 (Charon), H2, H3, H5–H8; 05 H1–H5, H8, H9; 06 H1, H2, H4–H8, H10; 07 M1, M2, M4; 08
E3; 17 D1; 22 J1, R1, S1, V1; 23 H2, E1, S1, S2, Q1, A1, O2; 29 T1, M1, D1 (most of them the
`Pattern` trait). The translation succeeds without the hunk (or the part), but the hunk is kept, as
the `lake build` then fails on externals without a model or on a name clash: 04 H4, H9 (decision of
2026-11-25); 05 H7, 06 H3 (`Url`); 06 H9 (`ToString`, `ne`); 07 M3; 08 E1, E2, E4, E5; 09 M3; 17
D2; 18 R3; 19 H1; 23 U1, V1, V3, A2, A3, O1, O3; 27 B1, B2, F, A, N (the body types, `format!`, the
`HeaderMap` iterators, and for A also the five `ne`: the reasons in the header of patch 27); 27 G
and 29 I1 (the five `ne`; their headers' reason, the `ne` field in every `PartialEq` instance
record, which the ORIGINAL linkage check would see, is not reached, as the build fails first); 30 G
(the sealed trait `Index`, as its header states); and the parts 05 H6f, 06 H5a, H5b; 07 M2q fails
on the unescaped literal `'\''`, M2's own reason. Charon and Aeneas exit 0, but the script's target
check fails: 06 H8b and 22 S3 (their two helper targets carry proofs). Plain deletions that stop in
Charon because a `start_from` entry names a removed function: 05 H4, H6, 06 H6, H10 and 24 L1, L2.
The three trials that pass the build, 05 H6k, 24 L1k and L2k, keep the function the hunk adds, which
nothing calls then (rustc warns "never used"): the async code they restore is translated neither
with nor without the hunk, and their translations differ from the baseline's only in source line
numbers (the `Source:` lines and the spans of `translation.json`). Their linkage checks exit 0 with
the baseline's figures (`Funs.lean` 722 blocks from the unmodified source, 714 identical and 8 std
trait instances equal up to committed-only fields; 3354 constants and 152 externals elaborated).
They are not candidates: deleting the hunk itself also deletes that function, so the plain deletion
stops in Charon until its `start_from` entry goes, and the target with it (N09 `allowed_addresses`,
RT01 `list_tools_result`, RT02 `list_prompts_result`, each proved); keeping the function unused
would leave a target that is no longer the code the SDK runs. 24 L1 and L2 stay while the async
`handle_request` is not a target (`../issues/aeneas-router.md`); whether Charon `0.1.343` and this
Aeneas translate it as a start point was not measured here (it needs a change of the Charon
settings, outside this method); the reproducers `prompt-router-3` and `tool-router-9` show Aeneas
still failing on an `async` block.

**Changes since 2026-12-12.** Every rerun trial reaches the same stage with the same result as on
2026-12-12, with the same errors at the same places but for the following. 05 H3 stops in Charon
with other messages (Charon PR #1602, which translates coroutines): the warning "Coroutines are only
supported with `--mir elaborated|optimized`" at `metadata_resolver.rs` 83:18, then three front-end
panics ("`…::resolve::{closure#0}` is not callable"), with "Unsupported coroutine drop" after the
second, in place of "Coroutine types are not supported yet" at 83:9. 04 H9, 06 H9b and 18 R3 add
five `ne` externals instead of four: the fifth, that of `PartialEq<&str> for String`, comes from an
instance that the translation has defined since the EM translation stage of 2026-12-21 (patch 28),
and the builds fail with two more errors each (7, 10 and 7; were 5, 8 and 5), on that instance. 22
S3: the build of the output copied by hand, not run on 2026-12-12, fails with 10 errors. The four
`tracing` trials (06 H5, H5c, 22 S1, V1) report the same groups from the same call sites, now in
tracing 0.1.45 (pinned since 2026-12-15; 0.1.44 on 2026-12-12), with more follow-on "Internal error"
lines (514, 512, 604, 1247; were 314, 312, 378, 1067), as the translation has grown from 1896 to
2211 items. The errors of 07 M1copied, M1b, M2 and M4s are the same, at lines that patch 30 moves
(it adds lines before them in `mcp_headers.rs`: 88, 95, 103–120 and 384; were 67, 74, 82–99 and
252). 03 1 is "Unreachable" at `request_state.rs` 534:21-536:21, the same `match options.ttl` as at
531:21-533:21 in the header of patch 03 and on 2026-12-11; the shift is not a toolchain change: the
trial keeps hunk 2, which turns one line of `open_json_with`, above `seal_at`, into four (three
lines more), while the measurement of the header and that of 2026-12-11 had neither hunk. The lines
in `Funs.lean` of the build errors are higher, as the translation has grown. Of the Charon changes
that the section above lists as possibly touching these workarounds, #1708 (builtin impls) leaves 05
H4c "Unimplemented" at the same places and 29 D1 at the place its header states; #1711 and #1714
(`--lift-associated-types`) leave the 24 GAT warnings of 04 H1 as they were; #1602 (coroutines)
changes only the messages of 05 H3, and 05 H6k builds as before. The header reasons of the new
trials hold: 27 B1, B2, F and N gain the externals their header lists, 27 G and 29 I1 the five `ne`,
30 G the sealed `Index`, and 29 T1, M1 (the call at 749:20-750:25 of the trial copy; 754:20-755:25
in the header) and D1 (412:33-412:63; 413:33-413:63 in the header, the trial copy without the hunk's
comment line) stop in Aeneas as their headers state. 27 A gains the externals its header lists and,
from its `!=` (`first != HeaderValue::from_static("initialize")`), also the five `ne`, which the
header of patch 27 names only under G: A's comparison has G's reason too.
