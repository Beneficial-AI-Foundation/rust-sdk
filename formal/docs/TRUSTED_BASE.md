# Trusted base

An auditor reads all of `trusted/` (including `axioms.lock` and `native-axioms.lock`), `specs/`
(the public promises) and, for the guarantees about private functions, `proofs/Proofs/Internal/`
and `proofs/Proofs/Defs/`, the Charon settings in `crates/rmcp/Cargo.toml` and the configuration
in `scripts/aeneas-translate.sh`. While `Specs` imports `Proofs`, that is not sufficient: the
auditor also reads `proofs/` for instances, notation, coercions and attributes that change what a
spec statement means (see [`TOOLCHAIN.md`, "What CI checks"](TOOLCHAIN.md#what-ci-checks)).

Summary: Charon, Aeneas and Lean (see "Tools"); the translated configuration; the translation
patches; the external models; the codec-state premises; the statements in `specs/` and
`proofs/Proofs/Internal/`; the exclusions. **0 trusted axioms, 0 native-code axioms, 31 `opaque`
constants.**

**Patches** (`trusted/patches/`, applied by `scripts/apply-patches.sh` with `patch -p1 -F 0` in
file-name order to the copy in `.llbc/work/` only; the repository's SDK `*.rs` files stay
upstream):

- `01-request-state-wire.patch` (rule D2): the `request_state_wire` refactor of
  `RequestStateCodec` and its byte-identity regression tests (non-test lines equal those of the
  original refactor commit `f8fb6a7`).
- `02-phase2-tests.patch` (test only, **H3**): 88 `#[cfg(test)]` boundary tests (34 for Phase 2
  boundary cases no upstream test covers, 12 for R09–R12 and R15, 13 for the paths of patch 06, 5
  for patch 07, 7 for patch 08, 10 for patch 09 and 7 for patch 10). It changes no translated item
  (the re-translation is byte-identical); 889 library tests pass on the patched copy.
- `03-request-state-public.patch` (+6/−2 lines of `request_state.rs`): `let ttl = options.ttl;`
  before the `match` in `seal_at` (matching on a field read through a shared reference stops
  Aeneas with "Unreachable"; the value is `Copy`), and an explicit `match` in place of
  `.map_err(RequestStateError::Deserialization)` in `open_json_with` (Aeneas: "Arrow types are not
  supported yet"). With it, and with `serde_core` moved from `exclude` to `opaque`, `seal`,
  `seal_with`, `seal_at`, `with_rs1_signing`, `with_rs1_fallback`, `open_json`, `open_json_with`
  and `new_with_keyring` translate with real bodies.
- `04-skill-public.patch` (hunks H1–H9 on `model/skill.rs`): the private module `prim` of twelve
  one-line wrappers of the original expressions (SHA-256, `str` patterns, percent-encoding, NFKC;
  opaque), and nine functions rewritten to use them or loops without an early return. Two
  patch-induced premises, unreachable in practice: H2/H4 collect the NFKC form into a
  `Vec<char>` (K13: `NfkcFits`, the length bound of `nfkc_spec`); `prim::split_slash`/
  `split_percent` (H5, H6) collect into a `Vec<String>`, panicking at `24 * parts > isize::MAX`
  (K13, K16: premise `hlen`; impossible on x86_64, where a `&str` has fewer than 2^57 bytes).
- `05-metadata-resolver.patch` (hunks H1–H9 on `transport/auth/metadata_resolver.rs` and
  `transport/auth.rs`): the module `prim` (`trim_end_dots`, `ends_with`, `contains`,
  `system_lookup`, `proxy_env_values`) and the newtype `Lookup(Arc<dyn Resolve>)`, both opaque;
  private helpers `with_base_url`, `proxy_host`, `allowed_addresses` split out of `with_lookup`,
  `with_proxy_hosts` and `resolve`; rewrites of `new`, `allowing_private_addresses`,
  `normalize_host`, `is_loopback_metadata_host`, and parameter renames in
  `literal_ip`/`allows_url`. The Charon `opaque` entry `url` is narrowed to `url::Url`.
- `06-auth-metadata.patch` (hunks prim, H1–H10 on `transport/auth.rs`): the opaque module
  `auth::prim` (string helpers, `str::trim`, the issuer-URL rewrite, and the four tracing events
  of `resolve_resource_metadata_url`, with their original `target`); the constant
  `CLOUD_METADATA_HOSTS` inlined; parameter renames (`url` shadows the crate in Lean); private
  helpers `is_allowed_disallowed_host`, `trim_root_slash`, `is_root_url`; and the checks of
  A08–A10 moved into helpers `check_authorization_response_issuer`,
  `check_authorization_metadata_issuer`, `check_resource_metadata_resource`. A08/A09 return a
  private `IssuerError` with the three `AuthError` variants they produce, because `AuthError`
  (a `Box<dyn Error>` field) cannot be translated; the one-line `validate_*` wrappers that map
  back to `AuthError`, or read `&self`, are not verified. `a != b` is written `!(a == b)` (with
  `#[allow(clippy::nonminimal_bool)]`), so that Aeneas does not regenerate every `PartialEq`
  instance.
- `07-mcp-headers.patch` (hunks prim, M1–M4 on `transport/common/mcp_headers.rs`): the opaque
  module `mcp_headers::prim` (the control/non-ASCII test, `str` prefix/suffix helpers, the
  `format!` of the Base64 sentinel, `BASE64_STANDARD` encode/decode, each the original expression)
  and rewrites of `requires_base64` (G01), `is_tchar` (G02, the quote written
  `c == char::from(b'\'')` to avoid an Aeneas printing defect), `encode_header_value` (G03) and
  `decode_header_value` (G04).
- `08-elicitation-schema.patch` (hunks prim, E1–E8 on `model/elicitation_schema.rs`, decision XD1):
  the opaque module `elicitation_schema::prim` (`titles_mismatch_message`, the original `format!`;
  `sorted_keys`, the original `keys().cloned().collect()`), error literals built with `.to_owned()`
  instead of `.to_string()`, the `for` loops with an early return rewritten with `iter().all`, and
  the `zip`/`map`/`collect` chain of the enum `build`s replaced by a translated helper
  `const_titles`. It changes X29, X32, X33, X35–X38, X40, X74 and X75; the other 65 elicitation
  targets are `ORIGINAL`. Not observable in returned values: `ElicitationSchemaBuilder::build`
  computes the key list before its check (one more allocation on the error path; in the model the
  list is `collectVec`, so the error path too needs `24 * len ≤ isize::MAX`, true of every Rust
  map), and the `one_of`/`any_of` vectors may get another capacity (visible only through
  `Vec::capacity`; capacity is not modelled).
- `09-meta.patch` (hunks prim, M1–M6 on `model/meta.rs`, decision YD2): the opaque module
  `meta::prim` (13 one-line wrappers, each the original expression: the `Value::String` constructor,
  `Map::extend`, the serde decoders and encoders of `ProgressToken`, `ProtocolVersion`,
  `Implementation`, `ClientCapabilities`, `LoggingLevel` and `RequestId`, with the `expect` messages
  unchanged); `get_str` written as a `match`; `to_string` written `to_owned`; `decode_value` and
  `insert_serialized` taking the decoder closure and the encoded value; and the key constants of
  `missing_required_keys` bound to locals. It changes all targets but Y01, Y09 and Y24.
- `10-task.patch` (hunk T1 on `model/task.rs`, decision QD2): the three error literals of
  `TryFrom<DetailedTaskWire> for DetailedTask` (Q09) come from an opaque module `task::prim`, each
  the original literal `.to_owned()` built only on `None` as before (Aeneas prints a `"` inside a
  string literal unescaped into Lean; draft issue in `trusted/issues/aeneas-task.md`), with
  `#[allow(clippy::redundant_closure)]` (function items in place of the closures hit an Aeneas
  name clash). It changes only Q09.

Each patch header explains every hunk: the error it avoids and why the computed values are
unchanged. Patches 03–10 add and change no test; patch 02 holds the boundary tests of patches 06,
07, 08, 09 and 10.

**Charon settings** (`[package.metadata.charon]` of `crates/rmcp/Cargo.toml`). Opaque (signature
kept, contract given by a model): `rmcp::model::request_state_wire::prim` (HMAC and base64 `Engine`
types), `rmcp::model::skill::prim`, `rmcp::model::elicitation_schema::prim`,
`rmcp::model::meta::prim`, `rmcp::model::task::prim`,
`rmcp::transport::auth::metadata_resolver::{prim, Lookup}`, `rmcp::model::request_state::_::now_ms`
(system clock), the type `rmcp::transport::auth::AuthorizationManager` (H4; it appears in no
generated file), the type `rmcp::model::mrtr::InputRequest` (decision QD1; it carries `Extensions`,
boxed trait objects), and the external crates `zeroize`, `base64`, `hmac`, `sha2`, `thiserror`,
`chrono`, `serde_json`, `serde_core` (signatures and trait declarations), `http`, `tokio`,
`tokio_util`, `tracing`, `tracing_core`, `futures`, `futures_util`, `futures_core`, `bytes`,
`sse_stream`, `hyper`, `tower_service`, `uuid`, `schemars`, `pin_project_lite`, `tokio_stream`,
`http_body`, `http_body_util`, `rand`, `async_trait`, `pastey`, `oauth2`, `reqwest` and the type
`url::Url`. Excluded: crate `serde` and the functions under [`../README.md`, "Not
covered"](../README.md#not-covered).

**Translation pin.** `trusted/translation-pins.txt` records the sha256 of
`translation/Rmcp/Funs.lean` and the one line where `lean-guard.sh sources` excuses a
metaprogramming word (see [`TOOLCHAIN.md`, "Commands"](TOOLCHAIN.md#commands)). The guard cannot see
lexical context, so a pin updated together with an edited `Funs.lean` excuses whatever stands at the
pinned line; a legitimate re-translation updates it in a reviewed PR.

**Codec-state premises.** `specs/Defs/CodecState.lean` defines `CodecValid` (keyring clauses;
single-key codecs unconstrained; pairwise distinct key ids), `CodecFallbacksKnown` (every rs1
fallback id is a key id) and `FallbacksKnown`. They are premises, not axioms: E09, E11 and the rs1
round trips assume `CodecFallbacksKnown`, E09a `FallbacksKnown`, E10 and rs2 nothing.

**External models** (`trusted/Rmcp/FunsExternal.lean`, `TypesExternal.lean`; sources and tests
per model in [`trusted/evidence/README.md`](../trusted/evidence/README.md)). Each external type is a
`structure` (or an abstract type over an `opaque` carrier), each external function a definition
with the generated name and signature (keeping the template's `@[rust_type]`/`@[rust_fun]`
attribute where it has one). They declare **no axiom** (human decision 2026-11-23). What a model
cannot compute is one of 31 `opaque` constants, which add no axiom:

| Area | Models | `opaque` constants |
|---|---|---|
| Request state (Phase 1) | HMAC-SHA256 (`prim.hmac_sha256`, `_verify`, always succeed), Base64url without padding (`ExtModel.b64`, `b64Decode`, strict), standard library (`Option`, `Result`, `str`, `String`, `Clone`, `Hash`, `RandomState`, `DefaultHasher`, `HashMap` as an association list, `Duration`, `FromUtf8Error`), `zeroize`, the clock `now_ms`, `serde_json::Error` | `hmacSha256`, `sipHash13`, `nowMs`, `SerdeJsonErrorImplCarrier : NonemptyType` (`SerdeJsonErrorImpl` is an abstract `def` over it) |
| Phase 2 | strings, `Arc`, `Option`, `Result`, slices, ranges, `MaybeUninit`; `i64::from_str`, `ParseIntError` (all six `IntErrorKind`s); `Ipv4Addr` (4 octets), `Ipv6Addr` (8 segments) | none (the former carrier `SerdeJsonValue` is replaced by the `Value` mirror of patch 09) |
| Patch 03 | 14 functions (`Duration::as_millis`, `str::to_owned`, `HashMap::{contains_key, is_empty, new, entry}`, `VacantEntry::insert`, `Hash for str`, `Borrow<str>`/`PartialEq<str>` for `String`, `slice::Iter::any`, `Iterator::any`, `serde_json::from_slice`, `Error::source`); types `OccupiedEntry`, `VacantEntry` | `randomState`, `serdeJsonFromSlice` |
| Patch 04 | the 12 `skill::prim` wrappers; 28 `core`/`alloc`/`std`/`serde_json`/`unicode-general-category` functions; types `array::IntoIter`, `str::Bytes`, `HashSet` (element list), `serde_json::Map` (the `BTreeMap` entries ascending by key) | `sha256`, `nfkc`, `generalCategory` |
| Patch 05 | the 5 `metadata_resolver::prim` functions, `url::Url::{parse, host, host_str}`, 8 `core`/`alloc` functions; structures `SocketAddrV4`, `SocketAddrV6`; abstract `url::Url`, `Lookup` | `UrlCarrier`, `LookupCarrier : NonemptyType`, `urlParse`, `urlHost`, `urlHostStr`, `systemLookup`, `proxyEnvValues` |
| Patch 06 | the `auth::prim` functions (exact byte models; `trim` as Unicode `White_Space`; the log events `ok ()`), `url::Url::{scheme, path, fragment, join, port_or_known_default, clone, eq}`, `Option::zip`, `str::eq_ignore_ascii_case` | `urlScheme`, `urlPath`, `urlFragment`, `urlJoin`, `urlSerialization`, `urlPort`, `issuerUrl` |
| Patch 07 | the 8 `mcp_headers::prim` functions (the control test byte-level on every string; standard padded Base64 as the reviewed URL-safe `b64`/`b64Decode` with the alphabet renamed, decoder with Rust's buffer-size guard), `char::is_ascii_alphanumeric`, `slice::last`, `Option::copied` | none |
| Patch 08 | the 2 `elicitation_schema::prim` functions; `BTreeMap` (entries ascending by key, distinct keys), its `Default` and `insert` (linear walk with the caller's `Ord` in Rust's comparison orientation, the stored key kept on `Equal`); `Ord`/`PartialOrd` for `String` (byte order, `ExtModel.bytesCmp`); `Default` for `Vec`; `slice::Iter::all`; `<str as Debug>::fmt` (total, see below) | none |
| Floats (XD3) | root types `F64`, `F32`, which the translation names but no target creates or inspects | `F64Carrier`, `F32Carrier : NonemptyType` |
| Patch 09 | `serde_json::Value` as a mirror of its 6-constructor enum and `Number` as a mirror of its private representation (`posInt`, `negInt`, `float` over the `F64` carrier); `Map::get`, `Map` `Default`, `Value::as_str`, `Ord`/`PartialOrd` for `str`, `Option::and_then`; the 13 `meta::prim` functions: exact decode/encode of `NumberOrString` (progress token, request id), `LoggingLevel` and the decoding of `ProtocolVersion`; the `Implementation` and `ClientCapabilities` (de)serializers as opaque outcomes (decision YD1) | `f64IntegralToI64`, `decodeImplementation`, `decodeClientCapabilities`, `encodeImplementation`, `encodeClientCapabilities` |
| Patch 10 | the 3 `task::prim` messages (exact literals), `Option::ok_or_else` (exact, the closure called only on `None`), `Cow<str> == &str` (byte equality); abstract type `mrtr::InputRequest` (stored and moved only) | `InputRequestCarrier : NonemptyType` |

`Borrow::borrow` (blanket), `Option::ok_or`, `Result::map_err` and `Vec::is_empty` are defined in
the Aeneas library and belong to the Aeneas trust item (lead decision **N8**). The model citations
of `core`/`alloc` were re-checked against nightly-2026-09-17 (lead decision **N9**) and, in the
Aeneas upgrade of 2026-11-29, all of them against nightly-2026-11-25 (human decision **AU2**; no
behaviour change; record in `trusted/evidence/README.md`). The laws of
the models are proved in `proofs/Proofs/External/` and restated in
`proofs/Proofs/Internal/External.lean`. The placeholder values of `sha256`, `nfkc` and
`generalCategory` (32 zero bytes, the identity, `Unassigned`) are what compiled evaluation
returns, so evaluating or differentially testing anything that reaches them is meaningless. What
an auditor trusts is that each definition describes its Rust function, with the exceptions below
and in its docstring.

## Stated exceptions of the external models

The complete list of behaviours the external models do not capture. For these inputs a statement
may promise a result where Rust panics or behaves otherwise.

- **Size convention.** Inputs of `2^61` bytes or more are not modelled: SHA-256's `u64` bit-length
  counter (`sha2-0.11.2/src/block_api.rs` line 66) overflows for a message of at least
  `2^61 − 64` bytes or an HMAC key of at least `2^61` bytes (K05–K07 and the compositions that hash
  are not covered there), and a `Vec` above `isize::MAX` (the x86_64 address space is at most
  `2^57` bytes).
- **Allocation failure** is not modelled: `ok` from a `String`/`Vec` model means "returns, or
  aborts or panics for memory reasons". `HashSet::with_capacity` does not model hashbrown's
  capacity-overflow panic.
- **Clock.** `Utc::now` is opaque (`nowMs`); it panics if the clock is before 1970 or outside
  chrono's range, which is not modelled.
- **`Arc`**: the model's `PartialEq` has no pointer-equality fast path (the only instance used is
  `str`, where the result is the same).
- **`Ipv6Addr`** is stored as eight segments instead of sixteen octets.
- **`MaybeUninit`** partial initialisation is not modelled.
- **`Str`** may hold non-UTF-8 bytes in the model; `push_str` of such bytes is `fail undef`, and
  `to_ascii_lowercase` fails on them (`to_ascii_lowercase_eq_fail`); so does the `format!` model
  `mcp_headers::prim::wrap_sentinel` (patch 07).
- **`HashMap::get`, `contains_key`, `entry`** assume `Hash` and `Eq` agree and do not fail (only
  `String` keys with `str`/`String` queries occur).
- **`BTreeMap::insert`** (patch 08) assumes the entries are sorted by key with distinct keys and
  that `Ord` is total and does not fail (only `String` keys occur, for which
  `btreeInsert_stringOrd_eq_ok` shows it equals the reviewed `mapInsert`). The `BTreeMap` type
  itself does not carry the sortedness invariant; the statements assume none and state sortedness
  only as "sorted before, sorted after", plus that the empty map is sorted (decision XS1).
- **`<str as Debug>::fmt`** (patch 08) is total, not exact (it writes nothing); it is reached only
  through `Result::expect` in `build_unchecked`, whose Aeneas model never calls it.
- **`elicitation_schema::prim::sorted_keys`** is `collectVec`, which fails when
  `24 * len > isize::MAX`; no Rust map is that large.
- **`F64`, `F32`** (decision XD3) are opaque carrier types: no float value is modelled.
- **serde_json** (patch 09): the models are of serde_json 1.0.154 without the `arbitrary_precision`
  feature (the translated configuration; rmcp's dev-dependencies turn it on, so the Rust evidence is
  the probe `trusted/evidence/meta-probe/`, decision YD6); the recursive `Value` (de)serialization
  in `NumberOrString::deserialize` and in the `ClientCapabilities` decoder and encoder (its
  `experimental`, `extensions` and sampling `JsonObject` fields) may overflow the stack on deeply
  nested input, and so may dropping a deeply nested `Value` (a value replaced by `Map::insert` or
  `extend_map` in the setters and `extend`, or the copy consumed by `NumberOrString::deserialize`;
  likewise dropping any value one of the listed traversals has just visited, e.g. the decoded
  `ClientCapabilities` in `missing_required_keys` or the argument consumed by its encoder; since
  patch 10 also the wire fields that `TryFrom<DetailedTaskWire>` (Q09) drops when they do not match
  the status, the whole wire on its error path, and the previous `_meta` that
  `CreateTaskResult::with_meta` (Q11) replaces), which is not modelled; `Map::get` is a first-match
  lookup, equal to the `BTreeMap` search for entries sorted by key with distinct keys (the map
  invariant, as for `BTreeMap::insert`); `to_value` of `Implementation` and `ClientCapabilities` is
  assumed `Ok` (the derived serializers do not fail on these types); a number written as a float
  decodes through the opaque `f64IntegralToI64` (float rule).
- **`InputRequest` drops** (patch 10, decision QD1): dropping an `InputRequest` (in an
  `InputRequests` map that Q09 drops) runs the destructors of the values in its `Extensions` (boxed
  trait objects, possibly caller code), which the abstract type does not model.
- **`serde_json::from_slice`**: a `Deserialize` impl that panics, aborts or does not terminate, or
  that is non-deterministic or has side effects (global or thread-local state, a random number
  generator), is not modelled.
- **`<ParseIntError as Debug>::fmt`** is a total, not exact, model: `Ok(())` and the formatter
  unchanged (`core::fmt::Formatter` is opaque in the Aeneas library; its only caller is an
  `expect` whose panic path two checked hexadecimal digits never take).
- **Default `Iterator::all`** is the `next` loop; an iterator that overrides `try_fold` is not
  modelled (no generated definition calls one).
- **`HashSet`** stores `randomState`; its iteration order (and so the random source) is not
  modelled, and statements do not depend on element order (K13, K16).
- **`serde_json::Map`** is the `BTreeMap` without the `preserve_order` feature (K09 order clauses).
- **`url::Url::{parse, host, host_str}`** are assumed to return and not to panic; so are
  `Url::join` and the setters inside `auth::prim::issuer_url` (patch 06). Exception for the setters of
  `issuer_url`: for a discovery URL of more than `u32::MAX` bytes with no query and no fragment
  (which `Url::parse` accepts), they can panic (`to_u32(..).unwrap()`, url-2.5.9 `src/lib.rs`
  1768); A09 statements take a premise bounding the URL (decision AD7). Exception for
  `Url::join`: with debug assertions on (the translated configuration), it can panic at
  url-2.5.9 `src/parser.rs` 1304 for a `file:` base whose last path segment is a normalized
  Windows drive letter, joined with an input whose first segment is `..` or a percent-encoded
  double dot; A07 statements assume the base URL's scheme is `http` or `https` (decision AD8).
- **Tracing events** (`auth::prim` log functions, patch 06) are `ok ()`: the logging side effect
  is not modelled.
- **Caller code**: caller conversions or closures with side effects outside their state are not
  covered (K04, K05, K08–K10; key (I) of `specs/README.md` for R04–R06, R11, R12, R15).
- **Patch-induced premises** of K13/K16 (`NfkcFits`, `hlen`), under "Patches" above.

None of these changes a result of the translated targets within the premises of their statements.

## Review rules

These rules bound what a statement may say about the `opaque` constants. They are checked by
review; other files cite them by name.

- **The clock rule.** `nowMs` is one constant, so every reader of the clock is pure in the model.
  No statement mentions `rmcp.model.request_state.RequestStateCodec.now_ms`, `…open`,
  `…open_with`, `…open_json`, `…open_json_with`, `…seal` or `…seal_with` (a variable named
  `now_ms`, such as the time parameter of E01, is not covered); opening is specified through
  `open_at` and sealing through `seal_at` (or its `Defs` model `sealAt`), with an explicit time.
  Exceptions (human decisions 2026-11-24/25): only the spec theorems of `open`, `open_with`,
  `open_json`, `open_json_with`, `seal`, `seal_with`, their `Theorems.*` restatements and the
  corollaries `open_with_spec_of_length_le`, `seal_with_spec_of_length_le`,
  `seal_spec_of_length_le` (and restatements) may name these functions and `ExtModel.nowMs`, and
  only with these postconditions:
  - `open`/`open_with`: `resultBytes result = openAt … ExtModel.nowMs.val`;
  - `open_json`/`open_json_with`: if `openAt … ExtModel.nowMs.val` is an error, the result is that
    error unchanged; otherwise the `ExtModel.serdeJsonFromSlice` outcome for the opened payload,
    with `Ok value ↦ Ok value` and `Err error ↦ Err (Deserialization error)`;
  - `seal`/`seal_with`: `sealAt … ExtModel.nowMs.val = some (ExtModel.utf8 result)`, where
    `sealAt` (`Defs.CodecState`) models the private `seal_at`; no statement equates `seal_with`
    with the translated `seal_at`.

  Their docstrings state the one-reading caveat and the inherited exceptions. Besides these, only
  `model.request_state.RequestStateCodec.now_ms_spec` (`result = ExtModel.nowMs`) names `now_ms`
  and `nowMs`. No statement has a premise or conclusion about the value of `nowMs`, and none
  relates two clock readings. R10a and R10b use explicit times.
- **`randomState`.** No statement has a premise or conclusion about its value or about the
  `hash_builder` of a map built by `HashMap::new`, and none states or relies on the equality (or
  inequality) of maps, or codecs containing them, built by distinct `HashMap::new` calls (e.g. two
  results of `new_with_keyring`): in Rust their keys differ (`std/src/hash/random.rs` lines
  71–75), and the `hash_builder` is unobservable through the modelled API.
- **`serdeJsonFromSlice`.** A statement may only say that the result of
  `open_json`/`open_json_with` is this outcome for the opened payload, mapped as the Rust code
  maps it; no statement relates two calls of `open_json`/`open_json_with` or
  `serde_json::from_slice`.
- **`sha256`, `nfkc`, `generalCategory`** (human decision 2026-11-25: their laws are premises).
  They appear in conclusions only unopened. A fact about them enters a statement only as an
  explicit premise true of the real function on every input it quantifies over (source cited),
  never as an axiom; a premise false of the real function is a review defect. `sha256`: only
  (in)equalities of digests of the statement's specific inputs, no universal law, never
  injectivity. `nfkc`: the NFKC-length domain (`4 * (ExtModel.nfkc cs).length ≤ maxStringBytes`
  for the statement's `cs`) and UAX #15 facts about the specific input (ASCII input is its own
  NFKC form, idempotence); no premise equating the NFKC forms of two inputs unless the Rust code
  tests that. `generalCategory`: facts about specific or ASCII characters matching
  `UnicodeData.txt`, or a cited Unicode stability guarantee. Each premise is either a **law** in
  implication form (e.g. ASCII-only `cs` → `nfkc cs = cs`) or a **domain restriction** (an
  unconditional fact about the statement's own input), declared as such in the docstring and the
  "Assumptions" column of `specs/README.md`. A fact from UAX #15, FIPS 180-4 or `UnicodeData.txt`
  also cites evidence that the pinned crate conforms on those inputs (NormalizationTest
  conformance of `unicode-normalization 0.1.26`, or a Rust vector of the pinned crate).
- **`HashSet` order.** No statement depends on the order of the `elements` list; `serde_json::Map`
  entries are sorted by key, and statements may rely on that.
- **Rule T4: the clock rule extended to the environment** (`proxyEnvValues`, human decision
  2026-11-25). No statement has a premise or conclusion about the value of
  `ExtModel.proxyEnvValues` or relates two environment readings. A statement may name
  `ExtModel.proxyEnvValues`, `transport.auth.metadata_resolver.prim.proxy_env_values` or
  `transport.auth.metadata_resolver.MetadataAddressResolver.new` only to say that `new` passes the
  values read to `with_proxy_hosts` (so that it holds for every environment), besides the model's
  own spec `prim.proxy_env_values_spec`. It may also state a fact about `new` that does not depend
  on the proxy environment (e.g. `base_ip`, `base_classes`, `lookup` equal those of
  `with_base_url u` with the lookup `ExtModel.systemLookup`), proved for every environment.
  - **P1** (extension of T4): for `new u = ok r`, with no premise on `proxyEnvValues`, a statement
    may conclude (1) that `r.unfiltered_hosts` (as bytes) equals
    `ExtModel.proxyEnvValues.val.filterMap (fun p => Defs.MetadataResolver.proxyHost
    (Defs.utf8Bytes p))` (`proxyHost` is defined in `proofs/Proofs/Defs/MetadataResolver.lean`);
    (2) that every unfiltered host of `new`'s result is a normalized host; (3) production security
    theorems about resolvers built by `new` (e.g. a filtered host's returned addresses are Public
    for a non-localhost domain base).
  - **R1**: for `new u = ok r`, statements `host ∈ r.unfiltered_hosts ↔ Defs.utf8Bytes host ∈
    ExtModel.proxyEnvValues.val.filterMap (Defs.MetadataResolver.proxyHost ∘ Defs.utf8Bytes)` and
    premises `host ∉ r.unfiltered_hosts` in production theorems count as restatements of P1.
  - **T1**: premises `Defs.utf8Bytes host ∈ ExtModel.proxyEnvValues.val.filterMap
    (Defs.MetadataResolver.proxyHost ∘ Defs.utf8Bytes)` (the host is a configured proxy host; used
    by `MetadataAddressResolver.allowed_addresses_eq_ok_some_of_new_eq_ok_of_mem_proxyHosts`) also
    count as restatements of P1.
- **`urlParse`, `urlHost`, `urlHostStr`.** They appear in conclusions only unopened; a fact about
  them (such as the agreement of `host` and `host_str`, or the host of a given URL string) enters a
  statement only as an explicit premise true of `url 2.5.9` on the inputs it quantifies over.
- **UTF-8 premise.** A statement may assume that a `Str` is valid UTF-8 (the Rust `&str`
  invariant) (i) only as the premise `ExtModel.IsUtf8 s.val` (`ExtModel.IsUtf8 l := ∃ t : String,
  l = ExtModel.utf8 t`, a definition in `trusted/Rmcp/FunsExternal.lean`; nothing asserts it), and
  (ii) only for (a) a `&str` argument of the function the statement is about, or a `&str` carried
  by an argument (such as the domain `d` of `host : Host<&str>` of
  `AuthorizationManager::is_loopback_metadata_host`, `host = url.host.Host.Domain d`), and (b) the
  hosts the opaque `url` functions return (`ExtModel.IsUtf8 d.val` for `ExtModel.urlHost u = some
  (url.host.Host.Domain d)`, `ExtModel.IsUtf8 h.val` for `ExtModel.urlHostStr u = some h`). That a
  `Str` computed from such values is UTF-8 is proved (`isUtf8_dropTrailingDots`,
  `isUtf8_map_asciiLowercase` in `Proofs.External.MetadataResolver`).
  Approved exception (spec owner, 2026-11-27): G04 `decode_header_value` assumes the conditional
  form `Defs.McpHeaders.sentinelInner? value.val = none → ExtModel.IsUtf8 value.val` (UTF-8 only on
  the non-sentinel path, where it is needed), which is weaker than `ExtModel.IsUtf8 value.val` and
  shown exact by `Theorems.mcp_headers.decode_header_value_fail_undef`.
- `systemLookup` is only stored; no rule is needed.
- **The float rule** (decision XD3). No statement inspects, compares or constructs a value of `F64`
  or `F32` (the number fields of `NumberSchema` and `Annotations.priority`); they are opaque
  carriers, and the translated targets only move them. A statement may say that a value containing
  them is moved unchanged (an equality of the whole stored value, e.g. a `PrimitiveSchemaDefinition`
  kept in a property map; decision XS2), never what the float fields hold. The same holds for
  `serde_json::Number.float` and `ExtModel.f64IntegralToI64` (patch 09): a statement about a float
  progress token or request id concludes only `(ExtModel.f64IntegralToI64 f).map
  NumberOrString.Number`.
- **Serde outcomes** (decision YD1, patch 09). `ExtModel.decodeImplementation`,
  `ExtModel.decodeClientCapabilities`, `ExtModel.encodeImplementation` and
  `ExtModel.encodeClientCapabilities` appear in conclusions only unopened (e.g. `client_info`
  returns `ExtModel.decodeImplementation v` for the stored `v`). A fact about them enters a
  statement only as an explicit premise, never as an axiom, and each such premise is true of the
  derived serde impls of rmcp at 7caec76 with serde_json 1.0.154 in the translated configuration on
  every Lean value it quantifies over that represents a Rust value (the premises may also range over
  Lean values with no Rust counterpart, e.g. a map with unsorted or duplicate keys or `negInt i` with
  `0 ≤ i`, only when the reviewer checks that all premises of the statement are jointly satisfiable
  by one choice of the four serde outcomes (with `f64IntegralToI64` arbitrary), every other
  definition fixed, that agrees with Rust on the representable values: `Ok x` as `some x`, `Err` as
  `none`, values compared through the `Value` mirror), backed by a test of the
  translated-configuration probe `trusted/evidence/meta-probe/` (run by `patched-tests.yml`; the
  patch-02 tests run with `arbitrary_precision`), absent stack overflow (see the stated
  exceptions). Allowed: laws in implication or universal form (the round trips `decodeImplementation
  (encodeImplementation x) = some x`, `decodeClientCapabilities (encodeClientCapabilities c) = some
  c`, and that an encoding is an object), and domain facts about a statement's specific inputs
  backed by a Rust vector. Apart from the injectivity that these two round trips imply, no premise
  asserts injectivity of an encoder or relates decoders and encoders otherwise. Each premise is
  declared as a law or a domain fact in its docstring and in the Assumptions column of
  `specs/README.md`.

## Namespace rule for `trusted/`

Names in the namespace `rmcp` are banned in `trusted/`: the generated code works inside
`namespace rmcp` and names the root-level externals and the Aeneas library functions unqualified,
so a name `rmcp.<x>` from `trusted/` would silently take precedence. Two layers. (1)
`lean-guard.sh sources`, on every file under `trusted/`: after comments, string and character
literals are blanked, any identifier whose first component is `rmcp` (also after `_root_.`, and
quoted `«rmcp»`) fails, and so does the keyword `export`; the only exception is a line that is
exactly `open rmcp`, which `FunsExternal.lean` keeps from the Aeneas template because its
signatures name trait structures of `Rmcp.Types` and which declares nothing. This layer is a
best-effort lexer (it does not skip `«…»` identifiers; see [`../README.md`, "Open
items"](../README.md#open-items)). (2) `lean-guard.sh axioms`, on the build output (authoritative):
a constant of a root of `RmcpExternal` whose name (private prefix removed) starts with `rmcp`,
including auxiliary ones, or any alias added by such a module, fails. Not enforced: a shadowing
`rmcp.<x>` declared in another project module that a trusted root imports passes both layers
(`RmcpExternal` should import only `Aeneas` and `Rmcp.Types`, which its roots do today), and global
`notation`/`infix` or a high-priority `instance` in `trusted/` can redirect generated code without
any `rmcp` name. Reviewers of `trusted/` check imports, notation and instances by hand.

## Tools

- Charon, Aeneas and charon-driver: the binaries of the Aeneas release bundle for the pinned tag,
  checked by `scripts/aeneas-install.sh` against `trusted/aeneas-bundle.sha256`; not built from
  source.
- Aeneas Lean library: its oleans are **prebuilt**. Lake downloads the release archive
  `lean-build-aeneas-<platform>.tar.gz` (the Aeneas package sets `preferReleaseBuild`) and does
  not check a digest; `scripts/lean-guard.sh aeneas-archive` checks it against
  `trusted/aeneas-bundle.sha256` and checks that the installed oleans are those of the archive.
  The library's sources are pinned by the commit in `lake-manifest.json`, but the oleans are not
  rebuilt from them.
- Mathlib: its oleans are **prebuilt**, fetched by `lake exe cache get`, and not rebuilt from
  source.
- Lean (`lean-toolchain`) and the Rust nightly come from elan and rustup; CI installs a pinned
  elan binary checked by sha256 and the Lean toolchain by its name
  (`.github/workflows/lean-build.yml`).
- The macOS release bundle links `/nix/store` libraries; locally use
  `DYLD_FALLBACK_LIBRARY_PATH=/usr/lib` (not reported upstream).

## What must be trusted

A proved spec says something about the Rust code only if all of the following are right:

- **Tools:** Charon and Aeneas translate the Rust faithfully, and Lean's kernel checks proofs
  correctly.
- **Configuration:** the target and features chosen in the translate script. Other configurations
  are not covered.
- **Translation patches** (`formal/trusted/patches/`): each one preserves behaviour.
- **External models and axioms:** in `formal/trusted/Rmcp/FunsExternal.lean` and
  `TypesExternal.lean` (external and opaque items), and any axioms listed in the spec files.
- **Statements:** the definitions in `specs/Defs/` (and `proofs/Proofs/Defs/`) and the statements
  in `specs/Specs/` (and `proofs/Proofs/Internal/`) say what we mean.
- **Exclusions:** excluded items are not verified at all, and neither is anything outside the
  scope decided at the start.

The proofs themselves don't need to be read or trusted: Lean checks them. Record every trust item
(patch, model, `exclude`/`opaque` entry, accepted axiom) in this file (and its summary in
[`specs/README.md`](../specs/README.md), "What you must trust"), in the PR that adds or changes it.

## Native-code axioms and compiler-trusting tactics

`native_decide` and `bv_decide` (and `decide +native`) may be used while developing a proof, never
in a merged one: `lean-guard.sh sources` rejects the words, and the axioms they add fail the
`axioms` audit and the `#guard_msgs` checks. Remove them before sign-off.

The one exception is generated code: the Aeneas `toStr` side condition of a string literal declared
in `Rmcp.Types`/`Rmcp.Funs` (human decision). Each such axiom that a `Defs`/`Proofs`/`Specs`
constant depends on needs a reviewed entry in `formal/trusted/native-axioms.lock`, so a new string
literal in a target may need one. The pinned Aeneas declares none, and the lock is empty. The exact
audit rule is in [`TOOLCHAIN.md`, "Commands"](TOOLCHAIN.md#commands).

## Trust items by area

The list of trust items as the guarantee index summarises it (moved here from
[`../specs/README.md`](../specs/README.md), "What you must trust", which keeps a short
summary).

> - **Tools:** Charon `0.1.329`, Aeneas `nightly-2026.11.28-b434e6e` and the Lean `v4.36.0`
>   kernel (since the Aeneas upgrade of 2026-11-29, human decisions AU1–AU3; the upgrade of
>   2026-11-24 to `nightly-2026.11.24-fb44cb4` was reviewed and re-signed by the spec owner
>   2026-11-24);
>   the prebuilt Aeneas Lean library (archive digest checked) and Mathlib oleans (not
>   digest-checked).
> - **The translated configuration:** target `x86_64-unknown-linux-gnu`,
>   `--no-default-features --features request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth`,
>   `overflow-checks=true` and `debug-assertions=true` (overflow panics), Rust
>   `nightly-2026-11-25` (until 2026-11-29 `nightly-2026-09-17`), the Charon settings in
>   `crates/rmcp/Cargo.toml`. Other targets, features or release builds without overflow checks
>   are not covered.
> - **Translation patch 01** (Phase 1 and R01–R08): the `request_state_wire` refactor on
>   `7caec76`, reviewed and signed off; its equivalence with the unpatched code is tested
>   (regression tests, about 2.9M differential `open` calls), not proved. Phase 2 uses no patch;
>   this rests on `scripts/check-original-linkage.sh` (the committed translation, generated from
>   the patched copy, equals block for block the translation of unmodified `7caec76` for the
>   Phase 2 targets): passes locally, CI pending (S22).
> - **Translation patch 03** (R09–R15): +6/−2 lines on the patch-01 copy (`let ttl = options.ttl;`
>   in `seal_at`, an explicit `match` in place of `.map_err(RequestStateError::Deserialization)`
>   in `open_json_with`), reviewed and signed off 2026-11-24; same computation, covered by the
>   existing tests and the boundary tests of the test-only patch 02, not proved.
> - **Translation patch 04** (K05–K07, K13–K16 of `skill.rs`): a private module `prim` of twelve
>   one-line wrappers, each the original expression (SHA-256, the `str` pattern APIs,
>   percent-encoding, NFKC), and hunks H1–H9 that call them or use loops without early return,
>   keeping the computed values; reviewed in 3 rounds and signed off 2026-11-25; not proved
>   equivalent to the unpatched code. It adds one behavioural difference that the statements take
>   as a premise (NFKC fits, above). K01–K04, K08–K12 and K17–K20 do not depend on it (linkage
>   `ORIGINAL`, checked by `scripts/check-original-linkage.sh` locally, CI pending).
> - **Translation patch 05** (N03–N07, N09–N11 of `metadata_resolver.rs`): a private opaque module
>   `prim` and the opaque newtype `Lookup`; the pure parts of `with_lookup`, `with_proxy_hosts` and
>   `resolve` split into helpers (`with_base_url`, `proxy_host`, `allowed_addresses`), which are
>   what is verified; the async shells are not. Not proved equivalent to the unpatched code
>   (differential tests). N01 and N08 do not depend on it (linkage `ORIGINAL`).
> - **Translation patch 06** (A04–A10 of `auth.rs`): a private opaque module `prim` (string helpers,
>   `str::trim`, the issuer-URL rewrite, the four tracing events with their original target) and
>   rewrites that keep the computed values. `AuthError` cannot be translated (a `Box<dyn Error>`
>   field), so the targets of A08/A09 are `check_*` helpers returning a private `IssuerError` with
>   the same three variants and payloads, and that of A10 a `check_*` helper taking the base URL;
>   the one-line `validate_*` wrappers (the map to `AuthError`, the `&self` reads) are unverified
>   glue. The tracing events' callsite metadata (module path, line) differs. Not proved equivalent
>   to the unpatched code: backed by the patch-02 boundary tests (decision AD5) and the review
>   differentials. Every A04–A10 target is `patch-06` (none `ORIGINAL`).
> - **Translation patch 07** (G01–G04 of `transport/common/mcp_headers.rs`): a private opaque
>   module `prim` (string helpers, the `format!` of the Base64 sentinel, `BASE64_STANDARD`
>   encode/decode, each the original expression) and rewrites that keep the computed values; the
>   quote check of `is_tchar` is written `c == char::from(b'\'')` because Aeneas prints `'\''`
>   as invalid Lean. Not proved equivalent to the unpatched code: backed by the patch-02 boundary
>   tests (decision GD3). Every G target is `patch-07`.
> - **Translation patch 08** (the elicitation schema builders X01–X75 of
>   `model/elicitation_schema.rs`; no statement yet): a private opaque module `prim` (the `format!`
>   of the titles-mismatch message, the map's sorted key list), `.to_owned()` error literals,
>   `iter().all` rewrites of two loops with an early return, and a translated helper for the enum
>   titles; it keeps every returned value.
>   Backed by the patch-02 boundary tests (decision XD8). X29, X32, X33, X35–X38, X40, X74, X75 are
>   `patch-08`, the other 65 targets `ORIGINAL`.
> - **Translation patch 09** (the `_meta` helpers Y01–Y27 of `model/meta.rs`): a private opaque
>   module `prim` (13 wrappers: `Value::String` of a string, the map `extend`, the serde decoding of
>   the progress token, protocol version, `Implementation`, `ClientCapabilities`, logging level and
>   request id, and the encoding of all but the protocol version, each the original expression) and
>   rewrites M1–M6 that keep the evaluation order, the returned values and the `expect` message. Not
>   proved equivalent to the unpatched code: backed by the patch-02 boundary tests and the
>   translated-configuration probe `trusted/evidence/meta-probe/` (decisions YD2, YD6). Y01, Y09 and
>   Y24 are `ORIGINAL`, the other 24 targets `patch-09`.
> - **Translation patch 10** (the task model Q01–Q16 of `model/task.rs`): the
>   three error literals of `TryFrom<DetailedTaskWire> for DetailedTask` from a private opaque
>   module `prim` (each the original literal `.to_owned()`), with a clippy `allow`; behaviour
>   unchanged. Backed by the patch-02 boundary tests (decision QD2). Q09 is `patch-10`, the other 15
>   targets `ORIGINAL`. The SDK type `rmcp::model::mrtr::InputRequest` is opaque (decision QD1).
> - **The models in [`formal/trusted/`](../trusted/)** of the external functions (standard library,
>   `core::net`, integer parsing, HMAC-SHA256, Base64url, standard padded Base64 (an alphabet
>   renaming of the Base64url model, patch 07), `zeroize`, the `mcp_headers.rs` `prim` wrappers, and
>   for `skill.rs` the `prim` wrappers, `HashSet` and `serde_json::Map`, the latter as the
>   `BTreeMap` it is; for `elicitation_schema.rs` the `prim` wrappers, `BTreeMap` with an
>   `Ord`-driven `insert`, the byte order of `String` and a total `<str as Debug>::fmt`; the float
>   types `F64`, `F32` as opaque carriers that no statement inspects; for `meta.rs` the `prim`
>   wrappers, `serde_json::Value` and `Number` as mirrors of their Rust enums, and exact serde
>   models of `NumberOrString`, `LoggingLevel` and `ProtocolVersion`, with the `Implementation` and
>   `ClientCapabilities` (de)serializers as opaque outcomes whose round trips enter statements only
>   as premises; for `task.rs` the three `prim` messages, `Option::ok_or_else`, `Cow<str> == &str`
>   and the abstract `InputRequest`): definitions, structures and 31 `opaque` constants (patch 04
>   adds SHA-256, NFKC and the Unicode General_Category, whose laws enter statements only as
>   premises; patches 05 and 06 the abstract `url::Url` and its accessors, the DNS lookup, the proxy
>   settings and the issuer-URL rewrite; patch 10 the carrier `InputRequestCarrier`; list in
>   "External models" above), no trusted axiom (`axioms.lock` is empty). They
>   do not appear in `#print axioms`; their fidelity rests on review and their cited sources. Stated
>   exceptions (`formal/trusted/Rmcp/FunsExternal.lean`, module docstring, "Memory" and "Size
>   convention"): the models make no claim about inputs of `2^61` bytes or more, which cannot exist
>   on `x86_64` (address space at most `2^57` bytes); in particular HMAC's bit-length counter
>   overflow (a message of at least `2^61 − 64` bytes or a key of at least `2^61` bytes, equally
>   impossible) and a `Vec` above `isize::MAX` bytes are not modelled; allocation failure is not
>   modelled. For such inputs a statement may promise a result where Rust panics. The models also
>   state representation choices that change no result of the targets (`Arc` equality checks pointer
>   equality first; `Ipv6Addr` as eight segments; `MaybeUninit` partial initialisation; non-UTF-8
>   `Str` bytes; `HashMap::get` assumes `Hash`/`Eq` agree; the clock is opaque; for `serde_json`
>   (patch 09): stack overflow on deeply nested values, `to_value` of
>   `Implementation`/`ClientCapabilities` assumed `Ok`, `Map::get` a first-match lookup): complete
>   list in ["Stated exceptions of the external models"](#stated-exceptions-of-the-external-models).
> - **The clock** (human decisions 2026-11-24, extended 2026-11-25; ["Review rules"](#review-rules)
>   above): the clock is one opaque reading `ExtModel.nowMs`, which makes `open`,
>   `open_with`, `open_json`, `open_json_with`, `seal` and `seal_with` pure in the model. Only
>   their spec theorems (R07–R10, R13, R14), restatements and the corollaries of R08, R09 and R10
>   may name these functions and `ExtModel.nowMs`, and only with the postconditions
>   `resultBytes result = openAt … nowMs` (`open*`), the `openAt … nowMs` error unchanged or else
>   the `from_slice` outcome mapped `Err` → `Deserialization` (`open_json*`), and
>   `sealAt … nowMs = some (utf8 result)` (`seal*`; `sealAt` is the model of `seal_at`); no
>   statement constrains the value of the reading or relates two readings (R10a and R10b use
>   explicit times). The model of
>   `now_ms` always returns, while Rust's `Utc::now` panics for a clock before 1970 or outside
>   chrono's range (exception (K)).
> - **No native-code assumption** since the Aeneas upgrade of 2026-11-24:
>   [`formal/trusted/native-axioms.lock`](../trusted/native-axioms.lock) is empty, because the
>   `toStr` of `nightly-2026.11.24-fb44cb4` (and of the pinned `nightly-2026.11.28-b434e6e`)
>   checks the length of a string literal in the kernel.
>   Until then 35 were locked: the side conditions of the Aeneas `toStr` of string literals,
>   decided by compiled code (5 for Phase 1, one of which R07, R08 and the R08 corollary also
>   reached; 30 for the method names and `"http"`/`"https"` of T05–T08 and C05).
> - **The translation pin** [`formal/trusted/translation-pins.txt`](../trusted/translation-pins.txt)
>   (S21): the sha256 of the generated `Funs.lean` and the one line where `lean-guard.sh sources`
>   excuses a metaprogramming word (the T06 literal `"initialize"`); a trusted file.
> - **The statements themselves** (`../specs/`, `../proofs/Proofs/Internal/`) and the
>   definitions they use (`../specs/Defs/`, `../proofs/Proofs/Defs/`). `Specs` imports `Proofs`, so
>   a reviewer also checks `proofs/` for instances or notation that change a statement's meaning.
>
> Details: the sections above.
