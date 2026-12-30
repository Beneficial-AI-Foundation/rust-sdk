# Trusted base

An auditor reads all of `trusted/` (including `axioms.lock` and `native-axioms.lock`), `specs/`
(the public promises) and, for the guarantees about private functions, `proofs/Proofs/Internal/`
and `proofs/Proofs/Defs/`, the Charon settings in `crates/rmcp/Cargo.toml` and the configuration
in `scripts/aeneas-translate.sh`. While `Specs` imports `Proofs`, that is not sufficient: the
auditor also reads `proofs/` for instances, notation, coercions and attributes that change what a
spec statement means (see [`TOOLCHAIN.md`, "What CI checks"](TOOLCHAIN.md#what-ci-checks)).

Summary: Charon, Aeneas and Lean (see "Tools"); the translated configuration; the translation
patches; the external models; the codec-state premises; the statements in `specs/` and
`proofs/Proofs/Internal/`; the exclusions. **0 trusted axioms, 0 native-code axioms, 62 `opaque`
constants** (two of them, `ToolRouteCarrier` and `toolAttr`, from patch 25, signed off on
2026-12-14, TRRD9; two, `PromptRouteCarrier` and `promptAttr`, from patch 26, signed off on
2026-12-16, PRRD4, PRRD5; three, `CancellationTokenCarrier`, `SharedSessionStoreCarrier` and
`newCancellationToken`, from patch 27, signed off on 2026-12-17, HVD2, HVD6; four fewer since the
exact model of `http`'s `Authority`, HVD3, HVD6; four, `extensionsRequestMeta`, `jsonRpcErrorBody`,
`toolsCallName` and `standardHeadersOutcome`, from the PH hunks of patch 27, signed off on
2026-12-19, PHD2, PHD15; two, `urlUsername` and `urlPassword`, from patch 28, signed off on
2026-12-22, EMD4, EMD12; none from patch 29, SCD4, signed off on 2026-12-24, SCD9; none from patch
30, PAD2, signed off on 2026-12-28, PAD12).

**Patches** (`trusted/patches/`, applied by `scripts/apply-patches.sh` with `patch -p1 -F 0` in
file-name order to the copy in `.llbc/work/` only; the repository's SDK `*.rs` files stay
upstream). The canonical list, with each patch's files, targets and linkage, what each hunk works
around, its boundary tests, when it can be retired and what it changes, is the
[registry](../trusted/patches/README.md#registry) and its section ["What each patch
changes"](../trusted/patches/README.md#what-each-patch-changes). In short:

- `01-request-state-wire.patch` (rule D2): the `request_state_wire` refactor (Phase 1, R01–R08).
- `02-phase2-tests.patch` (test only, **H3**): 349 `#[cfg(test)]` boundary tests; no linkage effect,
  the re-translation is byte-identical.
- `03-request-state-public.patch` (R09–R15), `04-skill-public.patch` (K05–K07, K13–K16; two
  patch-induced premises, `NfkcFits` and `hlen`), `05-metadata-resolver.patch` (the resolver),
  `06-auth-metadata.patch` (A04–A10, the `check_*` helpers and the private `IssuerError`),
  `07-mcp-headers.patch` (G01–G04), `08-elicitation-schema.patch` (10 of X01–X75; decision XD1),
  `09-meta.patch` (24 of Y01–Y27; decision YD2), `10-task.patch` (Q09; decision QD2),
  `11-tool.patch` (L18; decision LD1), `12-content.patch` (B21; decision BD1), `13-prompt.patch`
  (P01, P02; decision PD1), `14-capabilities.patch` (J30, J44; decision JD1), `15-completion.patch`
  (F07–F09, F12 of the `model.rs` completion API; decision FD1), `16-subscriptions.patch` (Z03, Z04,
  Z09 of the `model.rs` subscription filter API, with the private patch-only helper `accepted_uris`;
  decision ZD1), `17-initialization.patch` (I04, I16–I19, I22 of the `model.rs` initialization and
  discovery API, with the patch-only helpers `count_known_up_to`, `known_at_most` and the serde
  wrappers `implementation_from_value`, `implementation_to_value` in the module `prim` of patch 15;
  decision ID1; since lead decision RPD4 its helpers are also reached by RP26, RP27
  `SubscriptionsListenResultMeta::{server_info, set_server_info}`, linkage `patch-17`),
  `18-sampling.patch` (O05, O34, O42–O45 of the `model.rs` sampling API, with the patch-only helpers
  `validate_messages`, `validate_message`, `collect_pending`, `push_tool_use_ids`,
  `take_tool_result_ids` and the two error texts `unmatched_tool_result_message`,
  `unbalanced_tool_use_message` in the module `prim` of patch 15; hunk R1 renames a field for Lean
  only with `#[aeneas::rename]`, so the patched copy needs `#![feature(register_tool)]` and builds
  only on nightly; decision OD1), `19-toolcall.patch` (D04, D05, D07 of the `model.rs` tool-call
  API, with the wrappers `value_to_string` (the `value.to_string()` of a `serde_json::Value`) and
  `null_value` (`Value::Null`) in the module `prim` of patch 15; hunk T1 rewrites the `match` of
  `into_typed` (D07) into two early returns and a final call, in the same order; decision DD1),
  `20-reqparams.patch` (RP23–RP25 and, through RP23, RP29 of the `model.rs` request/notification
  parameter builders: hunk S1 replaces the `subscription_id.into_json_value()` of
  `SubscriptionsListenResultMeta::{new, set_subscription_id}` by the wrapper `request_id_to_value`,
  hunk S2 the closure body `RequestId::deserialize(value).ok()` of `subscription_id` by the wrapper
  `request_id_from_value`, both in the module `prim` of patch 15; decision RPD1),
  `21-modelrest.patch` (MH36 `ServerResult::strip_result_type_for_legacy_peer` of the second half of
  `model.rs`: hunk T1 replaces `take_if(|t| t.is_complete())` by `as_ref().is_some_and(|t|
  t.is_complete())` followed by `take()`; no `prim` function; decision MHD1), `22-handler.patch`
  (HS01, HS02, HS04, HS05, HS15 of the synchronous `handler/server` code,
  `negotiate_protocol_version` and `ErrorData::unsupported_protocol_version`: three new modules
  `prim` and a wrapper in the module `prim` of patch 15; hunk S3 replaces an iterator chain by the
  early-return recursion `newest_index_with_initialize`, emitted with `partial_fixpoint`, whose
  stack depth is a stated exception; decisions HSD2, HSD5a), `23-transport.patch` (TR01–TR03, TR08,
  TR11–TR14, TR20–TR26 of the `transport/` helpers: four new modules `prim`; hunks S1 and S2 replace
  a `split` and an iterator chain by loops over byte ranges with five new helpers, A3 and O3 a
  `filter_map(..).any(..)` by one `any`; human decisions of 2026-12-08, scope M; two patch-induced
  premises from one bound, premise (F) of TR12 and clause (1) of `AcceptFits` of TR13, decision
  TRD12), `24-router.patch` (RT01–RT03 of `handler/server/router.rs`: three private synchronous
  helpers holding the value `Router` answers `tools/list` and `prompts/list` with and the `get_info`
  capability update, which Charon cannot translate in place: `handle_request` is async, and the
  synchronous `get_info` belongs to the `Service` impl of `Router<S>` with its async methods and
  calls the generic `ServerHandler`; G1 with a closure for the function item Aeneas rejects;
  decisions RTD1 and RTD4), `25-tool-router.patch` (TRR01–TRR17 and TRR07a of
  `handler/server/router/tool.rs`, the registration and visibility API of `ToolRouter<S>`: the
  notifier trait object behind the newtype `prim::Notifier` (N1, N2), the reads of the field `attr`
  of the opaque `ToolRoute` through `prim::tool_attr` (A), `list_all`'s iterator chain and `merge`'s
  `extend` moved unchanged into `prim` (L, M); human decisions TRRD1–TRRD8 of 2026-12-14; reviewed
  and signed off on 2026-12-14, TRRD9), `26-prompt-router.patch` (PRR03, PRR04, PRR07–PRR11 of
  `handler/server/router/prompt.rs`, the registration API of `PromptRouter<S>`: the reads of the
  field `attr` of the opaque `PromptRoute` through `prim::prompt_attr` (A) and `list_all`'s iterator
  chain moved unchanged into `prim::all_prompts` (L); PRR01, PRR02, PRR05, PRR06, PRR12 `ORIGINAL`;
  human decisions PRRD1–PRRD3 of 2026-12-15; reviewed and signed off on 2026-12-16, PRRD4),
  `27-http-checks.patch` (HV01–HV11 of `transport/streamable_http_server/tower.rs`, the `Host` and
  `Origin` checks, their two response builders, the `Default` and five setters of
  `StreamableHttpServerConfig`: the trait object of the public field `session_store` behind the
  newtype `prim::SharedSessionStore` (D), the boxed bodies (B1, B2), the header reads and `tracing`
  events (H1, V1, V2) and the chain `into_iter().map(Into::into).collect()` of two setters as a loop
  (S1, S2); human decisions HVD1, HVD2 of 2026-12-17, signed off by HVD6; and PH01–PH11 of the same
  file, the protocol-header checks and their JSON-RPC error responses: the serialized error body
  (J), the tail of `validate_standard_headers` after serialization (T), a `tracing` event (W), three
  `format!` (F), the `_meta` read through `Extensions` (M), the header reads (H, A), helper
  functions for variant tests and the message analysis (K), the boxed 405 body (N) and two function
  items as closures (L1, and L2 in `service.rs`); human decisions PHD1–PHD4 of 2026-12-18, PHD5,
  PHD7, signed off by PHD15 on 2026-12-19; statements signed off on 2026-12-20, PHD24),
  `28-enterprise.patch` (EM01 `validate_endpoint` and EM03 `parse_scope` of
  `transport/auth/enterprise.rs`: the nested patterns of a `match` on `url.host()` as a nested
  `match` and `!=` written `!a.eq(b)` with no `allow` attribute (E1, EMD5), the `split` and `all`
  expressions of `parse_scope` moved unchanged into a new opaque module `prim` (S1); EM02, EM04
  `ORIGINAL`; human decisions EMD1–EMD4 of 2026-12-21 and EMD5 of 2026-12-22, signed off by EMD12 on
  2026-12-22; statements signed off on 2026-12-23, EMD16), `29-skill-catalog.patch` (SC01–SC08,
  the synchronous helpers of `handler/server/skill_catalog.rs`: the `str` Pattern calls, `format!`,
  `String::from(URI_SCHEME)` and the iterator chains of `check_walked` moved unchanged into a new
  opaque module `prim` of nine functions (P1, U1, T1, M1, C1), the byte loop of `uri_of` written
  `for &byte in path.as_bytes()` with `char::from(byte)` (U1), `!=` written `!a.eq(b)` with no
  `allow` attribute (I1) and the function item of `Option::map(Into::into)` written as the closure
  `|m| m.into()` (D1); none `ORIGINAL`; human decisions SCD1–SCD4 of 2026-12-23 and SCD5, SCD6 of
  2026-12-24, signed off by SCD9 on 2026-12-24; statements signed off on 2026-12-25, SCD14),
  `30-mcp-param-headers.patch` (PA01–PA10, the x-mcp-header annotation checks and the request name
  and argument helpers of `transport/common/mcp_headers.rs`: the variants of the opaque `Value`
  read through its accessors (P, C, H, A, O), the method tables of `extract_name` written as
  `matches!` patterns (N), `Value::get` as the helper `value_get` (G), `ToString`, `[&str]::join`,
  `str::chars().all` and five `format!` moved unchanged into nine new functions of the opaque
  module `prim` of patch 07 (P, A), the loop body of `validate_param_header_annotations` moved into
  `check_annotation` (A), and the loops, `filter_map`, `try_fold` and `any` written as recursions
  over the same iterators (C, H, V, O), emitted as ten `partial_fixpoint` definitions whose stack
  depth is a stated exception (PAD3, PAD4); none `ORIGINAL`; human decisions PAD1–PAD12 of
  2026-12-25 to 2026-12-28, signed off on 2026-12-28, PAD12; statements signed off on 2026-12-28,
  PAD18): Aeneas workarounds, mostly a private opaque module `prim` holding the original
  expressions, and one extraction (patch 24).

Each patch header explains every hunk: the error it avoids and why the computed values are
unchanged. Patches 03–30 add and change no test; patch 02 holds the boundary tests of patches 03
(R09–R12, R15), 06, 07, 08, 09, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24 (with the
tests of decision RTD2), 25 (the `trr_` tests, 12 of which count the notifier's calls, decision
TRRD3), 26 (the 19 `prr_` tests, decision PRRD3), 27 (the 13 `hv_` tests, decisions HVD2, HVD6;
the 7 `ph_` tests, decisions PHD4, PHD7, signed off by PHD15, three vectors changed afterwards by
PHD29), 28 (the 7 `em_` tests, decisions EMD3, EMD10, signed off by EMD12), 29 (the 9 `sc_`
tests, decision SCD4, signed off by SCD9) and 30 (the 13 `pa_` tests, decision PAD2, signed off by
PAD12), and of the `resource.rs` builders and their model (decision UD1) and the
`model/annotated.rs` builders and their chrono models (decisions AND3–AND5),
which need no translation patch. Each patch is tested, not proved, to preserve behaviour. Hunk S3 of
patch 16 and hunks S1 and S2 of patch 27 agree with upstream only under a Rust-level condition on
the caller's iterator (human decisions ZD5–ZD5c, for patch 27 stated in HV07 and HV09, HVD8; "Stated
exceptions of the external models", "Subscription filter API of `model.rs`"). The start point of B30
(the `IntoContents` impl for `()`, which Charon cannot name) is the impl glob
`{impl rmcp::model::content::IntoContents for _}::into_contents`, which
`scripts/aeneas-translate.sh` accepts only through its `IMPL_MULTI` list, naming exactly B28–B30 (a
script setting, not a patch; decision BD2; [`TOOLCHAIN.md`, "Translated
configuration"](TOOLCHAIN.md#translated-configuration), and its 6 controls under "The linkage
check"). Likewise the ten `From` impls of `mrtr.rs` (V01–V10), all `ORIGINAL`, start from four typed
`IMPL_MULTI` entries `{impl core::convert::From for T}::from`, each naming exactly its listed impls
(decision VD1, 5 controls); the `ServerResult` entry also translates the 20 `From` impls generated
by `ts_union!` in `model.rs`, which are not targets (decision VD2).

**Charon settings** (`[package.metadata.charon]` of `crates/rmcp/Cargo.toml`). Opaque (signature
kept, contract given by a model): `rmcp::model::request_state_wire::prim` (HMAC and base64 `Engine`
types), `rmcp::model::skill::prim`, `rmcp::model::elicitation_schema::prim`,
`rmcp::model::meta::prim`, `rmcp::model::task::prim`, `rmcp::model::tool::prim`,
`rmcp::transport::common::mcp_headers::prim` (patch 07, decision GD1; extended by patch 30, human
decision PAD2, signed off by PAD12), `rmcp::transport::auth::metadata_resolver::{prim, Lookup}`,
`rmcp::model::request_state::_::now_ms` (system clock), the type
`rmcp::transport::auth::AuthorizationManager` (H4; it appears in no generated file), the type
`rmcp::model::mrtr::InputRequest` (decision QD1; it carries `Extensions`, boxed trait objects), the
type `rmcp::model::extension::Extensions` (decision MHD2; a map of boxed trait objects, which Aeneas
cannot translate; the type only), the type `rmcp::handler::server::router::tool::ToolRoute`
(decision TRRD2; its field `call` is a trait object whose type reaches the async service layer,
which Charon cannot translate; the type only, its field `attr` read through `prim::tool_attr` of
patch 25), the module `rmcp::handler::server::router::tool::prim` (patches 22 and 25), the type
`rmcp::handler::server::router::prompt::PromptRoute` (decisions PRRD2, PRRD5; its
field `get` is a trait object whose type reaches the async service layer; the type only, its field
`attr` read through `prim::prompt_attr` and `prim::all_prompts` of patch 26), the module
`rmcp::handler::server::router::prompt::prim` (patch 26), the module
`rmcp::transport::auth::enterprise::prim` (patch 28, hunk S1, human decision EMD4, signed off by
EMD12), the module `rmcp::handler::server::skill_catalog::prim` (patch 29, human decision SCD4,
signed off by SCD9), and the external crates `zeroize`, `base64`, `hmac`, `sha2`, `thiserror`,
`chrono`, `serde_json`, `serde_core` (signatures and trait declarations), `http`, `tokio`,
`tokio_util`, `tracing`, `tracing_core`, `futures`, `futures_util`, `futures_core`, `bytes`,
`sse_stream`, `hyper`, `tower_service`, `uuid`, `schemars`, `pin_project_lite`, `tokio_stream`,
`http_body`, `http_body_util`, `rand`, `async_trait`, `pastey`, `oauth2`, `reqwest` and the type
`url::Url`.
Excluded: crate `serde` and the functions under [`../README.md`, "Not
covered"](../README.md#not-covered).

**Translation pin.** `trusted/translation-pins.txt` records the sha256 of
`translation/Rmcp/Funs.lean` and the lines where `lean-guard.sh sources` excuses a metaprogramming
word (the literal `"initialize"` of T06 and of the `VALUE` of `InitializeResultMethod` that MH32
reaches, and, signed off with the PH hunks (PHD4, PHD15), the message literal "multiple Mcp-Method
header values supplied; initialize requires exactly one" of the `initialize` branch of PH11; see
[`TOOLCHAIN.md`, "Commands"](TOOLCHAIN.md#commands)). The guard cannot see lexical context, so a pin
updated together with an edited `Funs.lean` excuses whatever stands at the pinned line; a legitimate
re-translation updates it in a reviewed PR.

**Codec-state premises.** `specs/Defs/CodecState.lean` defines `CodecValid` (keyring clauses;
single-key codecs unconstrained; pairwise distinct key ids), `CodecFallbacksKnown` (every rs1
fallback id is a key id) and `FallbacksKnown`. They are premises, not axioms: E09, E11 and the rs1
round trips assume `CodecFallbacksKnown`, E09a `FallbacksKnown`, E10 and rs2 nothing.

**External models** (`trusted/Rmcp/FunsExternal.lean`, `TypesExternal.lean`; sources and tests
per model in [`trusted/evidence/README.md`](../trusted/evidence/README.md)). Each external type is a
`structure` (or an abstract type over an `opaque` carrier), each external function a definition
with the generated name and signature (keeping the template's `@[rust_type]`/`@[rust_fun]`
attribute where it has one). They declare **no axiom** (human decision 2026-11-23). What a model
cannot compute is one of 62 `opaque` constants, which add no axiom:

| Area | Models | `opaque` constants |
|---|---|---|
| Request state (Phase 1) | HMAC-SHA256 (`prim.hmac_sha256`, `_verify`, always succeed), Base64url without padding (`ExtModel.b64`, `b64Decode`, strict), standard library (`Option`, `Result`, `str`, `String`, `Clone`, `Hash`, `RandomState`, `DefaultHasher`, `HashMap` as an association list, `Duration`, `FromUtf8Error`), `zeroize`, the clock `now_ms`, `serde_json::Error` | `hmacSha256`, `sipHash13`, `nowMs`, `SerdeJsonErrorImplCarrier : NonemptyType` (`SerdeJsonErrorImpl` is an abstract `def` over it) |
| Phase 2 | strings, `Arc`, `Option`, `Result`, slices, ranges, `MaybeUninit`; `i64::from_str`, `ParseIntError` (all six `IntErrorKind`s); `Ipv4Addr` (4 octets), `Ipv6Addr` (8 segments) | none (the former carrier `SerdeJsonValue` is replaced by the `Value` mirror of patch 09) |
| Patch 03 | 13 functions (`Duration::as_millis`, `str::to_owned`, `HashMap::{contains_key, is_empty, new, entry}`, `VacantEntry::insert`, `Hash for str`, `Borrow<str>`/`PartialEq<str>` for `String`, `slice::Iter::any`, `Iterator::any`, `serde_json::from_slice`; the model of the default `Error::source` was dropped in the Aeneas upgrade of 2026-12-11, decision AU6); types `OccupiedEntry`, `VacantEntry` | `randomState`, `serdeJsonFromSlice` |
| Patch 04 | the 12 `skill::prim` wrappers; 28 `core`/`alloc`/`std`/`serde_json`/`unicode-general-category` functions; types `array::IntoIter`, `str::Bytes`, `HashSet` (element list), `serde_json::Map` (the `BTreeMap` entries ascending by key) | `sha256`, `nfkc`, `generalCategory` |
| Patch 05 | the 5 `metadata_resolver::prim` functions, `url::Url::{parse, host, host_str}`, 8 `core`/`alloc` functions; structures `SocketAddrV4`, `SocketAddrV6`; abstract `url::Url`, `Lookup` | `UrlCarrier`, `LookupCarrier : NonemptyType`, `urlParse`, `urlHost`, `urlHostStr`, `systemLookup`, `proxyEnvValues` |
| Patch 06 | the `auth::prim` functions (exact byte models; `trim` as Unicode `White_Space`; the log events `ok ()`), `url::Url::{scheme, path, fragment, join, port_or_known_default, clone, eq}`, `Option::zip`, `str::eq_ignore_ascii_case` | `urlScheme`, `urlPath`, `urlFragment`, `urlJoin`, `urlSerialization`, `urlPort`, `issuerUrl` |
| Patch 07 | the 8 `mcp_headers::prim` functions (the control test byte-level on every string; standard padded Base64 as the reviewed URL-safe `b64`/`b64Decode` with the alphabet renamed, decoder with Rust's buffer-size guard), `char::is_ascii_alphanumeric`, `slice::last`, `Option::copied` | none |
| Patch 08 | the 2 `elicitation_schema::prim` functions; `BTreeMap` (entries ascending by key, distinct keys), its `Default` and `insert` (linear walk with the caller's `Ord` in Rust's comparison orientation, the stored key kept on `Equal`); `Ord`/`PartialOrd` for `String` (byte order, `ExtModel.bytesCmp`); `Default` for `Vec`; `slice::Iter::all`; `<str as Debug>::fmt` (total, see below) | none |
| Floats (XD3) | root types `F64`, `F32`, which the translation names but no target creates or inspects | `F64Carrier`, `F32Carrier : NonemptyType` |
| Patch 09 | `serde_json::Value` as a mirror of its 6-constructor enum and `Number` as a mirror of its private representation (`posInt`, `negInt`, `float` over the `F64` carrier); `Map::get`, `Map` `Default`, `Value::as_str`, `Ord`/`PartialOrd` for `str`, `Option::and_then`; the 13 `meta::prim` functions: exact decode/encode of `NumberOrString` (progress token, request id), `LoggingLevel` and the decoding of `ProtocolVersion`; the `Implementation` and `ClientCapabilities` (de)serializers as opaque outcomes (decision YD1) | `f64IntegralToI64`, `decodeImplementation`, `decodeClientCapabilities`, `encodeImplementation`, `encodeClientCapabilities` |
| Patch 10 | the 3 `task::prim` messages (exact literals), `Option::ok_or_else` (exact, the closure called only on `None`), `Cow<str> == &str` (byte equality); abstract type `mrtr::InputRequest` (stored and moved only) | `InputRequestCarrier : NonemptyType` |
| Patch 11 | `tool::prim::object_value` (the constructor `Value::Object`), `<Arc<T> as AsRef<T>>::as_ref` (the shared value), `Clone for serde_json::Map<String, Value>` (the same entries); all exact (decision LD2) | none |
| No patch (`resource.rs`, UD1) | `<String as From<&str>>::from` (for `"text/plain".into()` in U16, through the Aeneas library's blanket `Into`): exact, the same function as the `str::to_owned` model | none |
| Patch 12 (`content.rs`, BD2) | `String::new` (the blob branch of B11 `EmbeddedResource::get_text`): exact, `ok ""` (B21 reaches only the existing `str::to_owned` model after hunk C1) | none |
| Patch 14 (`capabilities.rs`, JD2, JD5) | `Default` of `PhantomData` (`ok ()`), `Option::as_ref` (the same option; one Lean type for `Option<&T>` and `Option<T>`, as `Option::copied`), `Option::as_mut` (the option; the write-back keeps its shape, `some x` only over `some`, JD5), `Option::get_or_insert_with` (the payload, or `f()` on `None`; written back as `some`), `BTreeMap::new` (`[]`), `BTreeMap::contains_key` (`ExtModel.btreeContains`, the linear walk with `q.cmp(k.borrow())`; sorted entries, a lawful `Ord` and a non-failing `borrow` assumed, as `insert`); all exact (J30 and J44 reach the existing `str::to_owned` model after hunk C2) | none |
| Patch 15 (`model.rs` completion API, FD1) | `model.prim.too_many_values_message` (the `format!` text of the `Err` of F07 `CompletionInfo::new` and F12 `validate`: the literal message with both values in decimal, `Display for usize`, Lean's `toString` of a `Nat`): exact; F03 `get_argument` reaches the existing `HashMap::get` model with `Q = str` (`Borrow<str>` of `String`, `Hash` and `Eq` of `str`), besides `Q = String` | none |
| Patch 16 (`model.rs` subscription filter API, ZD1) | `Option::filter` (the payload if the predicate returns `true`, else `None`; Z03), `Option::is_none_or` (`true` on `None`, else `f x`; Z04), `Option::flatten` and `Clone` of `Option` (`some (clone x)` through the instance of `T`; Z05), `Option::get_or_insert_default` (the payload or `T::default()`, written back as `some`, as `get_or_insert_with`; Z10); all exact. Z09 and Z10 call the caller's `Into<String>` (and, Z09, `IntoIterator`/`Iterator`) instances, quantified over in the statements, no model | none |
| Patch 17 (`model.rs` initialization and discovery API, ID1, ID3) | `model.prim.implementation_from_value` (`ok (ExtModel.decodeImplementationOwned value)`, the original `serde_json::from_value(value.clone()).ok()`: the derived `Deserialize` of `Implementation`, `Icon`, `IconTheme` on the owned-`Value` deserializer, a separate constant from `decodeImplementation` of patch 09, their agreement tested, not assumed; I16, I22) and `model.prim.implementation_to_value` (`ok (ExtModel.encodeImplementation server_info)`, the reviewed opaque outcome of patch 09 on the same expression and type; the `expect` never panics; I17–I19); both also reached, through the helpers I16a and I17a, by RP26, RP27 `SubscriptionsListenResultMeta::{server_info, set_server_info}` (lead decision RPD4); every other function the targets reach has an earlier model or comes from the Aeneas library; I31 `from_build_env` translates with the `env!` values `"rmcp"` and `"3.10.0"` as literals | `decodeImplementationOwned` |
| Patch 18 (`model.rs` sampling API, OD2, OD2a) | `Vec::retain` (exact: the closure once per element, in order, `ExtModel.retainDecisions`, and the kept elements in order, `ExtModel.keptElements`; O34f and through it O34d, O34a, O34), `model.prim.unmatched_tool_result_message` (exact: `"ToolResult with toolUseId '" ++ id ++ "' has no matching ToolUse"`, the id inserted verbatim by `Display` of `str`; `fail undef` on non-UTF-8 bytes; `ExtModel.growString`, which panics above `isize::MAX` bytes) and `model.prim.unbalanced_tool_use_message` (`"ToolUse with id(s) " ++ ExtModel.stringsDebug ids ++ " not balanced with ToolResult"`, the `{:?}` of `Vec<String>` through `ExtModel.stringsDebug`, `strDebug`, `strDebugChar`: exact for ASCII, the same text on Rust 1.96 and the pinned nightly; `ExtModel.growString`; O34a, O34); the `f32` setters O29, O37–O39 move an `F32` unchanged (float rule) | `nonAsciiDebugEscaped` (whether `char::escape_debug_ext` escapes a non-ASCII code point, `U+FF9E` and `U+FF9F` included, whose escaping differs between Rust 1.96 and the pinned nightly; decision OD2a) |
| Patch 19 (`model.rs` tool-call API, DD2, DD2a) | `model.prim.value_to_string` (`ExtModel.growString (ExtModel.jsonText value)`: the exact compact JSON text of `serde_json 1.0.157`, `null`, `true`/`false`, integers in decimal, strings escaped by `ExtModel.jsonEscapeChar` (`"`, `\` and the controls below `U+0020`; `/`, `U+007F` and non-ASCII verbatim), arrays and objects in the map's key order, no whitespace; only a float's text is opaque; D04, D05), `model.prim.null_value` (exact: `ok Value.Null`; D07), `serde_json::from_value` (`ok (ExtModel.serdeJsonFromValue inst value)`; D07) and `serde_json::from_str` (`ok (ExtModel.serdeJsonFromStr inst s.val)`; D07), the caller's `Deserialize` impl and `serde_json`'s parser as two separate opaque outcomes | `f64JsonText` (the text of a finite `f64`, `null` for NaN and the infinities; its type bounds it by `ExtModel.f64JsonTextMaxBytes` = 24 UTF-8 bytes, `zmij 1.0.23` `BUFFER_SIZE`, decision DD2a), `serdeJsonFromValue`, `serdeJsonFromStr` |
| Patch 20 (`model.rs` request/notification parameter builders, RPD1) | `model.prim.request_id_to_value` (`ExtModel.encodeNumberOrString subscription_id`, the original `subscription_id.into_json_value()`: `Value::Number` of `ExtModel.numberOfI64` for a number, `Value::String` of the same bytes for a string, `ToString` of `Arc<str>` through `Display` writing the text unchanged; `fail undef` on non-UTF-8 bytes, the `str::to_owned` of the codec; RP23, RP25, RP29) and `model.prim.request_id_from_value` (`ExtModel.decodeNumberOrString value`, the original `RequestId::deserialize(value).ok()` on a `&Value`, the same expression and deserializer as `model.meta.prim.decode_request_id` of patch 09; RP24): both exact, the reviewed `NumberOrString` codecs of patch 09 reused (decision YD1), the float case through the opaque `ExtModel.f64IntegralToI64`; every other function the targets reach has an earlier model (`Vec::default`, `str::to_owned`, `Map::get`, `Map::insert`, `Option::and_then`, the patch-17 wrappers for RP26, RP27) or comes from the Aeneas library; the `f64` fields of `ProgressNotificationParam` (RP02, RP03) are only moved (float rule) | none |
| Patch 21 (`model.rs` second half MH01–MH39, MHD2, MHD3) | `core.option.Option.get_or_insert`: exact model. On `some x`, the payload `x` (the argument is dropped); on `none`, the argument. In both cases the backward function stores the final value of the returned mutable borrow as `some` (`core/src/option.rs` lines 1753–1758 and 1807–1834, `rust-src` nightly-2026-11-25). No `opaque` constant. Backed by `mh21_external_models_option` and `mh21_fill_missing_cache_hints` (MH37; MHD3). Type `model.extension.Extensions`: an abstract type over the `opaque` carrier `ExtModel.ExtensionsCarrier : NonemptyType`, as `InputRequest` (QD1). The Rust type is a map of `Box<dyn AnyClone + Send + Sync>` trait objects (`model/extension.rs` lines 14 and 43–47), which Aeneas cannot translate; it is opaque in the Charon settings, the type only. The targets MH32 (borrows the envelope and reads its `method`), MH38 and MH39 (move the envelope into `Ok` or back into `Err`) never read, compare, clone or build an `Extensions`. Adds one `opaque` constant (37 in all) and no axiom (MHD2). Patch 21 itself (hunk T1, MH36) needs no model: `Option::as_ref`, `Option::is_some_and` and `Option::take` have earlier models or come from the Aeneas library | `ExtensionsCarrier : NonemptyType` |
| `annotated.rs` builders AN01–AN05 (no patch, AND3–AND5) | chrono types as plain structures (AND5): `Utc` (unit), `FixedOffset` (offset in seconds), `LocalResult`, `NaiveDate` (days from CE), `NaiveDateTime` (UTC timestamp and sub-second nanoseconds), `DateTime` (UTC date-time and offset); a superset of chrono's range, built only by `Utc::now`. Exact models of `Clone` of `Utc`, `Utc::fix` (offset 0), `from_offset`, the four `offset_from_*` (`Utc`, `Single Utc`); `Debug` of `Utc` total, not exact (writes nothing). `Utc::now`: the one clock reading (AND4), timestamp `nowMs / 1000` (floor) and sub-second nanoseconds `(nowMs % 1000) * 10^6 + nowSubmilliNanos` (exact inverse of `timestamp_millis`, chrono `datetime/mod.rs` lines 231–234; AND4). `DateTime::to_rfc3339`: `fix` of the stored offset (`datetime/mod.rs` lines 590, 638), then `ok (rfc3339 dtUtc offset)`; Rust's two `fix` calls are one in the model (`Utc::fix` is pure). The `f32` setter AN02 moves an `F32` unchanged (float rule). Backed by `an_external_models_chrono`, `an_with_timestamp`, `an_with_timestamp_now` (patch 02). Adds two `opaque` constants (39 in all), no axiom | `nowSubmilliNanos : {n : Nat // n < 1000000}` (the nanoseconds within the millisecond of the reading whose milliseconds are `nowMs`; I/O), `rfc3339 : NaiveDateTime → FixedOffset → String` (the `write_rfc3339` text, `AutoSi`, no `Z`, of the UTC date-time shifted by the offset; calendar arithmetic and decimal formatting not modelled, AND3) |
| Patch 22 (`handler/server` HS01–HS15, HSD2, HSD3, HSD8) | Exact: `core.result.Result.and_then` (HS14), `Clone` and `PartialEq` of `Cow` (the derived impls of `ProtocolVersion`, HS04), `From<Cow<str>> for String` (HS15), `From<&str> for Cow<str>` (HS05, HS10), `router::tool::prim::starts_with` (byte prefix, HS15), `tool_name_validation::prim::{contains, starts_with, ends_with}` with a `char` (byte infix, prefix, suffix of its UTF-8 encoding, HS02) and `too_long_message` (the literal with the length in decimal, HS02). `tool_name_validation::prim::invalid_chars_message`: `none` iff every byte is in the allowed set `ExtModel.toolNameAllowedByte` (exact on UTF-8), else `some` of the opaque warning; it never fails, while its two `HashSet`s take `RandomState::new`, whose panics are a stated exception ("Random source of `RandomState::new`"). `model::prim::unsupported_protocol_version_data`: `ok` of the opaque data (HS05; `json!` of version strings does not fail). The three event functions `issue_tool_name_warning`, `warn_no_initialize_version`, `debug_fallback`: `ok ()`, the `tracing` side effect not modelled. Backed by the 15 `hs_*` tests of patch 02. Adds two `opaque` constants (41 in all), no axiom | `toolNameInvalidCharsMessage : List U8 → String` (the invalid-characters warning; one text per name, while Rust's text can vary between calls, HSD8), `unsupportedProtocolVersionData : ProtocolVersion → List ProtocolVersion → Value` (the `json!` object of HS05); both under the no-content rule (HSD3) |
| Patch 23 (`transport/` TR01–TR44, TRD1–TRD9) | Exact: the `prim` functions of `http_header.rs`, `session/local.rs` and `tower.rs` (byte-level `str` searches, splits and trims, the char at an index, the slices of byte ranges, the `Accept` values (six new functions of hunks S1 and S2, not upstream expressions: `char_at`, `slices`, `accept_count`, `accept_value`, `essence_slices`, `trim_start`), `HeaderMap::get` as the first value of the lowercased name, the `format!` of TR14), `String::from_utf8_lossy` (TRD4: one U+FFFD per maximal invalid subpart), `String::len`, `Arc::new`, `From<String> for Arc<str>`, `HashMap::insert` (exact up to the order of entries, a stated exception), `u32::saturating_pow`, `usize`/`u64` `from_str`, the `str` range indexing, the `Duration` constructors, order and `saturating_mul`; `http`: `HeaderName` (equality, the derived `Hash`, `from_static`, `as_str`), `HeaderValue::{from_str, to_str}`, `HeaderMap` (the pairs in `iter` order), `StatusCode::{OK, BAD_REQUEST, NOT_FOUND}`, `Response::builder`, `Builder::{status, body}` (the response head exact, its body opaque: TRD2 as worded on 2026-12-09); `server_side_http::prim::new_v4_string`: the exact hyphenated version-4 text of an opaque random value; `Debug for http::Error` total, not exact. Backed by the 51 `tr_*` tests of patch 02. Adds 12 `opaque` declarations (53 in all), no axiom | `uriTryFrom`, `uriSchemeStr`, `uriAuthority` (the URI parser, TRD3; `authorityTryFrom`, `authorityHost`, `authorityPortU16` and the carrier `AuthorityCarrier`, opaque until 2026-12-17, are exact definitions now, HVD3, HVD6: the parse of `http-1.6.0/src/uri/authority.rs` on the bytes with its error kind, the host and the `u16` port; compared with the crate by `trusted/evidence/http-authority-diff`; `uriSchemeStr` and `authorityHost` return `ExtModel.SliceString`, a Lean `String` within the slice bound: their text is UTF-8 by construction, human decision TRD8 of 2026-12-10), `textBody : List U8 → BoxBody` (the response bodies of TR14, TRD2), `uuidRandomBits` (one value; Rust draws fresh bits per call), and the carriers `UriCarrier`, `BoxBodyCarrier`, `HttpAnyMapCarrier`; all under the no-content rule |
| Patch 25 (`ToolRouter` registration and visibility TRR01–TRR17, TRRD1–TRRD8; signed off, TRRD9) | Type `ToolRoute`: an abstract type over the `opaque` carrier `ExtModel.ToolRouteCarrier : Type → NonemptyType` (TRRD2; no target builds, calls or clones a route), its field `attr` the opaque projection `ExtModel.toolAttr` (`prim::tool_attr`, `&route.attr`, is `ok (toolAttr route)`). `prim::Notifier`: a ghost call counter (TRRD3): `prim::notifier` (`Notifier(Arc::new(f))`) is `calls := 0`, `prim::notify` (`(notifier.0)()`) adds one; the callback's effect is not modelled (rule "Notifier counter"). Exact: `prim::visible_tools` (up to the recursive clone of each `Tool`, item (6); the `attr` of each entry whose `attr.name` is not in the disabled set, in entry order), `prim::extend_names` (the `HashSet::insert` model folded over the other set), `Borrow::borrow`, `Ord::cmp` and `Hash::hash` of `Cow` (through the `Deref` model; the `Cow` models `Deref::deref` and `PartialEq<Cow>::eq` take `Type _` arguments since this cycle, a universe widening with no semantic change, TRRD6), `HashMap::into_values` with `IntoValues::next`, `HashMap::remove`, `HashSet::{new, contains, remove}` (association lists, exact up to the order of entries and elements); `slice::sort_by`: a stable insertion sort by the comparator, exact for a comparator that is a total preorder (TRRD4; stated exception). Backed by the 21 `trr_*` tests of patch 02. Adds two `opaque` constants (55 in all), no axiom | `ToolRouteCarrier : Type → NonemptyType`, `toolAttr : ToolRoute S → Tool` (the field `attr` of a route; TRRD2) |
| Patch 26 (`PromptRouter` registration PRR01–PRR12, PRRD1–PRRD11; signed off on 2026-12-16, PRRD4, PRRD5, the statements PRRD8) | Type `PromptRoute`: an abstract type over the `opaque` carrier `ExtModel.PromptRouteCarrier : Type → NonemptyType` (PRRD2, as `ToolRoute`; no target builds, calls or clones a route), its field `attr` the opaque projection `ExtModel.promptAttr` (`prim::prompt_attr`, `&route.attr`, is `ok (promptAttr route)`). Exact: `From<String> for Cow<str>` (`Cow::Owned`); `prim::all_prompts` (the `attr` of every entry, in entry order; exact up to the order of entries and the derived clone). The other externals (the callees of the PRR blocks: `HashMap::new`, `insert`, `remove`, `contains_key`, `into_values`, `IntoValues::next`, `slice::sort_by`, the `Cow` instances `Borrow`, `Hash`, `Eq`, the `Clone`, `Deref` and `Ord::cmp` of `String`, the `Eq`, `Hash` and `ToOwned` of `str`, the `BuildHasher` of `RandomState`) are the models of earlier patches; `Vec::deref_mut` and `Into` through `From` are in the Aeneas library; `HashMap::get` is reached only by the uncovered async `get_prompt`. Backed by the 19 `prr_*` tests of patch 02. Adds two `opaque` constants (57 in all), no axiom | `PromptRouteCarrier : Type → NonemptyType`, `promptAttr : PromptRoute S → Prompt` (the field `attr` of a route; PRRD2) |
| Patch 27 (HTTP `Host`/`Origin` checks HV01–HV11, HVD1, HVD2; signed off on 2026-12-17, HVD6, the statements HVD8) | Types `tokio_util::sync::CancellationToken` and `tower::prim::SharedSessionStore` (hunk D, the newtype of `Arc<dyn SessionStore>`): abstract types over `opaque` carriers; no target clones, cancels or tests a token or calls a store. `CancellationToken::new`: `ok` of one opaque value (Rust's tokens are independent of each other). Exact: `Result::inspect_err`, `Vec::clear` (content), `From<InvalidHeaderValue> for http::Error`, `CONTENT_TYPE`, `StatusCode::FORBIDDEN`, `TryFrom<&str> for HeaderValue` (the headers are read through `prim::get_header` of patch 23, its model unchanged); `http::response::Builder::header` exact but for `MaxSizeReached` (stated exception). The seven `prim::warn_*` are `ok ()` (the `tracing` events not modelled). Backed by the 13 `hv_*` tests of patch 02. Adds three `opaque` constants, no axiom | `CancellationTokenCarrier`, `SharedSessionStoreCarrier : NonemptyType`, `newCancellationToken` |
| Patch 27, PH hunks (protocol-header checks PH01–PH11, PHD1–PHD5, PHD7; signed off on 2026-12-19, PHD15, the statements PHD24) | Exact: `Arc::clone` (up to the reference count), `ALLOW`, `StatusCode::METHOD_NOT_ALLOWED`; the `prim` functions `contains_header`, `header_protocol_version` (through the decoder of patch 09), `header_values` (at most two values, `take(2)`), `is_initialize_value`, `method_mismatch_message`, `init_mismatch_message`, `meta_mismatch_message` and `missing_meta_message` (but for the overflow panic of `join`, unreachable). Relative to opaque values: `prim::request_meta` (the stored `_meta` or the empty map; `extensionsRequestMeta`), `prim::jsonrpc_error_body` (`jsonRpcErrorBody`, TRD2 extended), `prim::body_headers_check` (the schema closure called once on `toolsCallName` if it is `some`; the outcome `standardHeadersOutcome`; stated exception: a stack overflow on a deeply nested message, in `serde_json::to_value(message)` or the drop of its value, or on a deeply nested tool schema). `prim::warn_init_version_mismatch` is `ok ()` (the event not modelled). Backed by the 7 `ph_*` tests of patch 02. Adds four `opaque` constants, no axiom | `extensionsRequestMeta`, `jsonRpcErrorBody`, `toolsCallName`, `standardHeadersOutcome` |
| Patch 28 (`transport/auth/enterprise.rs` EM01–EM04, EMD1–EMD4; signed off on 2026-12-22, EMD12, the statements EMD16) | Exact: `PartialEq<[U; N]>` for `&[T]` (the impl for `[T]`), `Vec::as_slice`, `HashSet::len` (for a set without equal elements, which every modelled set is); the `prim` functions of hunk S1: `split_space_set` (the parts of `str::split(' ')`, each once, hash builder `randomState`; exact up to the table order), `all_scope_tokens` (through the restated predicate `ExtModel.isScopeToken`, whose agreement with the translated `is_scope_token` is proved, model law `is_scope_token_eq_isScopeToken`, EMD6) and `split_space_count`. Relative to opaque values: `Url::username` (`urlUsername`) and `Url::password` (`urlPassword`), as `Url::scheme` and `Url::fragment` of patch 06. Backed by the 7 `em_*` tests of patch 02. Adds two `opaque` constants, no axiom | `urlUsername`, `urlPassword` |
| Patch 29 (`handler/server/skill_catalog.rs` SC01–SC08, SCD1–SCD6; signed off on 2026-12-24, SCD9, the statements SCD14) | Exact, the nine `prim` functions, each the original expression it holds: `rsplit_once_slash` and `rsplit_once_dot` (`str::rsplit_once` at `/` and `.`, through `ExtModel.rsplitOnceByte`), `starts_with` (`str::starts_with` with a `&str` pattern), `uri_scheme` (`String::from(URI_SCHEME)`), `percent_byte` (`format!("%{byte:02X}")`), `first_unsupported` (`slice::Iter::find`, `Option::copied`), `file_count_and_bytes` (`Filter::count` and the `u64` `Sum` of the sizes of the `File` entries, `fail integerOverflow` above `u64::MAX`, as the checked sum of the translated configuration), `unsupported_message` and `over_limit_message` (the two `format!` of `check_walked`). The other externals the targets reach are earlier models or in the Aeneas library. Backed by the 9 `sc_*` tests of patch 02. SC08 and SCC5 reach `ExtModel.sipHash13` only in the `BuildHasher` argument of the `HashMap::get` model, which does not hash, and the float carriers through `Resource` (`Annotations.priority`, the numbers of `meta`), which `directory_child` never creates or inspects (`Resource::new` sets both fields to `None`; float rule). Adds no `opaque` constant, no axiom | — |
| Patch 30 (`transport/common/mcp_headers.rs` PA01–PA10, PAD1–PAD12; signed off on 2026-12-28, PAD12, the statements PAD18) | Exact: `Value::as_object`, `as_array`, `as_number`, `as_bool`; `Map::contains_key` (through the lookup of the `Map::get` model), `Map::iter` and `Map::values` with the types `map::Iter` and `map::Values` (the entries, or values, not yet returned, in key order) and their `next`; the nine `prim` functions, each the original expression it holds: `bool_to_string` and `number_to_string` (`ToString` of `bool` and of `Number`, the float text through the opaque `f64JsonText` and the build without `arbitrary_precision`), `join_dot` (`[&str]::join(".")`), `all_tchar` (`str::chars().all(is_tchar)`, byte-level, equal on every `&str`; on the UTF-8 bytes of a `String` the model is the G02 definition `isTchar` on its characters, model law `all_tchar_eq_all_isTchar`, PAD5) and the five `format!` messages of `validate_param_header_annotations` (`type_message` with the `Debug` text of an `Option<&str>`, the helper `ExtModel.optionStrDebug?`, exact up to the opaque `nonAsciiDebugEscaped`). The other externals the targets reach are earlier models or in the Aeneas library. Backed by the 13 `pa_*` tests of patch 02. Adds no `opaque` constant, no axiom | — |

`Borrow::borrow` (blanket), `Option::ok_or`, `Result::map_err` and `Vec::is_empty` are defined in
the Aeneas library and belong to the Aeneas trust item (lead decision **N8**). The model citations
of `core`/`alloc` were re-checked against nightly-2026-09-17 (lead decision **N9**) and, in the
Aeneas upgrade of 2026-11-29, all of them against nightly-2026-11-25 (human decision **AU2**; no
behaviour change; record in `trusted/evidence/README.md`). The laws of the models are proved in
`proofs/Proofs/External/`; 121 of them are restated in `proofs/Proofs/Internal/External.lean`; the
others are not (e.g. `model.request_state.RequestStateCodec.now_ms_spec`,
`core.option.Option.get_or_insert_eq` (MHD12) and the ten chrono model lemmas of `annotated.rs`
(AND7b, ANSD2), of which the proofs use only `to_rfc3339_spec` and `now_spec`; see
`specs/README.md`, `annotated.rs` section). The placeholder values of `sha256`, `nfkc` and
`generalCategory` (32 zero bytes, the identity, `Unassigned`) are what compiled evaluation returns,
so evaluating or differentially testing anything that reaches them is meaningless. What an auditor
trusts is that each definition describes its Rust function, with the exceptions below and in its
docstring.

## Stated exceptions of the external models

The complete list of behaviours the external models do not capture. For these inputs a statement
may promise a result where Rust panics or behaves otherwise.

- **Size convention.** Inputs of `2^61` bytes or more are not modelled: SHA-256's `u64` bit-length
  counter (`sha2-0.11.3/src/block_api.rs` line 66) overflows for a message of at least
  `2^61 − 64` bytes or an HMAC key of at least `2^61` bytes (K05–K07 and the compositions that hash
  are not covered there), and a `Vec` above `isize::MAX` (the x86_64 address space is at most
  `2^57` bytes).
- **Allocation failure** is not modelled: `ok` from a `String`/`Vec` model means "returns, or
  aborts or panics for memory reasons". `HashSet::with_capacity` does not model hashbrown's
  capacity-overflow panic.
- **Clock.** `Utc::now` is opaque (`nowMs`, and for `annotated.rs` also `nowSubmilliNanos`); it
  panics if the clock is before 1970 or outside chrono's range, which is not modelled. The chrono
  model types `NaiveDate`/`NaiveDateTime` are wider than chrono's range and change its
  representation (days from the common era; UTC timestamp and sub-second nanoseconds, as `Ipv6Addr`
  below), and `FixedOffset` does not carry chrono's bound `|offset| < 86 400` seconds; AN03 and
  AN04 range over these superset values (AND5).
- **`Debug` of `chrono::Utc`** is total, not exact: the model writes nothing, chrono writes `Z`
  (`offset/utc.rs` lines 142–146); it is reached only as a field of the `TimeZone` instance that
  AN03 passes to `to_rfc3339`, and no target calls it.
- **`Arc`**: the model's `PartialEq` has no pointer-equality fast path (the only instance used is
  `str`, where the result is the same).
- **`Ipv6Addr`** is stored as eight segments instead of sixteen octets.
- **`MaybeUninit`** partial initialisation is not modelled.
- **`Str`** may hold non-UTF-8 bytes in the model; `push_str` of such bytes is `fail undef`, and
  `to_ascii_lowercase` fails on them (`to_ascii_lowercase_eq_fail`); so does the `format!` model
  `mcp_headers::prim::wrap_sentinel` (patch 07).
- **`HashMap::get`, `contains_key`, `entry`, `insert`, `remove`** (and `HashSet::contains`,
  `remove`, patch 25) assume `Hash` and `Eq` agree and do not fail (`String` keys with
  `str`/`String` queries; since patch 23 also `HeaderName` keys in TR43, whose derived `Eq` and
  `Hash` agree; since patch 25 `Cow<'static, str>` keys and elements with `str`/`Cow<str>` queries,
  byte equality); the `insert` model appends a new key, so the entry order is not Rust's (rule
  "`HashSet` order"), and keeps the stored key of an equal one, replacing only the value, as std
  documents (`std/src/collections/hash/map.rs` lines 1308–1311; for the `Cow` keys of `PromptRouter`
  and `ToolRouter` no patch-02 test pins it: a known gap, PRRD10 and PRRD13, as for the stored
  element that `HashSet::insert` keeps, `std/src/collections/hash/set.rs` lines 1016–1018;
  `../trusted/evidence/README.md`, "`PromptRouter` externals" and "`ToolRouter` externals");
  `remove` removes the first entry with an equal key, exact while the keys are pairwise distinct.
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
- **serde_json** (patch 09): the models are of serde_json 1.0.157 without the `arbitrary_precision`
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
- **`tool.rs` models** (patch 11, decision LD2): a stack overflow on a deeply nested `Value` is not
  modelled. `Clone for Map<String, Value>` copies every value with the derived, recursive `Clone`
  of `Value` (L18 `schema_as_json_value`, on a deeply nested input schema), and dropping a deeply
  nested `Value` recurses: in L13 `with_raw_output_schema` when the previous `output_schema` is
  replaced and its `Arc` was the last one to the map (`tool.rs` line 211), and in L16 `with_meta`
  when the previous `_meta` is replaced (line 229), as for Q11 above. No other tool target drops a
  `Value` (`trusted/evidence/README.md`, "Tool builder externals").
- **`resource.rs` model** (no patch, decision UD1): a stack overflow on a deeply nested `Value` is
  not modelled. Dropping a deeply nested `Value` recurses, on the success path, in U07
  `Resource::with_meta` (`resource.rs` line 81), U14 `ResourceTemplate::with_meta` (line 156) and
  U19 `ResourceContents::with_meta` (lines 221–222) when the previous `_meta` is replaced, as for
  L16 above. No other resource target drops a `Value` on its success path
  (`trusted/evidence/README.md`, "Resource builder externals").
- **`content.rs` model** (patch 12, decision BD2): a stack overflow on a deeply nested `Value` is
  not modelled. Dropping a deeply nested `Value` recurses, on the success path, in B02
  `TextContent::with_meta` (`content.rs` lines 46–49), B05 `ImageContent::with_meta` (lines
  85–88), B08 `AudioContent::with_meta` (lines 124–127) and B12 `EmbeddedResource::with_meta`
  (lines 167–170) when the previous `_meta` is replaced, as for U07, U14, U19 above. No other
  content target drops a `Value` on its success path (`trusted/evidence/README.md`, "Content block
  externals").
- **`prompt.rs` model** (patch 13, decision PD1): a stack overflow on a deeply nested `Value` is
  not modelled. Dropping a deeply nested `Value` recurses, on the success path, in P05
  `Prompt::with_meta` (`prompt.rs` lines 73–76) when the previous `_meta` is replaced, as for B02,
  B05, B08, B12 above. No other prompt target drops a `Value` on its success path
  (`trusted/evidence/README.md`, "Prompt builder externals").
- **`mrtr.rs` model** (no patch, decision VD1): a stack overflow on a deeply nested `Value` is not
  modelled. Dropping a deeply nested `Value` recurses, on the success path, in V14
  `InputRequiredResult::with_meta` (`mrtr.rs` lines 314–317) when the previous `_meta` is replaced,
  as for P05 above. No other MRTR target drops a `Value` on its success path: V03, V07 and V10 move
  their payloads (`mrtr.rs` lines 130–132, 168–169, 199–202; decision VD1).
- **`capabilities.rs` models** (patch 14, human decisions JD1, JD2, JD5): a stack overflow on a
  deeply nested `Value` is not modelled. Dropping a deeply nested `Value` recurses, on the success
  path, where a target replaces a JSON object that was already there: J12–J19 and J34–J37
  (`enable_<field>` and `enable_<field>_with` of the `JsonObject`-valued fields `experimental`,
  `extensions`, `logging`, `completions`, `capabilities.rs` lines 332–356, drop the previous field
  value, which the typestate does not exclude because the builder fields are public), J40 and J41
  (`sampling`, a `SamplingCapability` of two optional `JsonObject`s), J30 and J44 (`enable_tasks`,
  upstream lines 448–453 and 502–507: `BTreeMap::insert` returns, and the function drops, the
  previous settings of the tasks key) and J46, J47 (`enable_sampling_tools`/
  `enable_sampling_context`, upstream lines 535–540 and 547–552: the previous `tools` or `context`
  object), as for P05 above. No other capabilities target drops a `Value` on its success path.
  `BTreeMap::contains_key` (J07, J08) assumes sorted entries with distinct keys, a lawful,
  non-failing `Ord` of `str`, as `BTreeMap::insert` of patch 08 does, and a non-failing
  `Borrow<str>` of `String` (its model fails only for a string longer than `Usize.max` bytes,
  outside the size convention). `Option::as_mut` (J26–J29, J45–J47) needs no caller premise: its
  write-back keeps the shape of the option (human decision JD5). `Option::as_ref` has one Lean type
  for `Option<&T>` and `Option<T>`; its identity model does not depend on which is meant (the
  exception of the `Option::copied` model of patch 07). The linkage of J07 and J08 relies on the
  widened `str` instances `Ord`, `PartialOrd` and `Eq` (`Ord::min` through the "projected by
  nothing" branch), as YD5 for `String` (human decision JD4). The skills functions of
  `capabilities.rs` (`skills`, `supports_skills`, `supports_directory_read`, `enable_skills`,
  `enable_skills_with_directory_read`) are not targets (human decision JD3).
- **Completion API of `model.rs`** (patch 15, human decisions FD1–FD3): F03 `get_argument` calls
  `HashMap::get` with `Q = str`; the model borrows each key it compares through the `Borrow<str>`
  model of `String`, which is `String::as_bytes` and fails (`maximumSizeExceeded`) for a Lean
  `String` of more than `Usize.max` bytes, which no Rust `String` is (size convention, as M13/M14);
  F03 states this as the premise "reached keys fit", with a `_fail` companion for the complement.
  Hashing is not modelled (the lookup is a walk with `Eq` of `str`; faithful as `Hash` and `Eq` of
  `String` and `str` agree, `trusted/evidence/README.md`, "`HashMap::get` without hashing"). No
  completion target drops a `serde_json::Value` on its success path. The model of
  `prim::too_many_values_message` is exact for every `len` and `max`; the patch-02 tests reach it
  only with `max` 100 and `len` 101, 1000, 12345. `CompletionContext::argument_names` (FD2) and the
  `RequestParamsMeta` impl of `CompleteRequestParams` (FD3) are not targets.
- **Subscription filter API of `model.rs`** (patch 16, human decisions ZD1–ZD5c): Z09
  `SubscriptionFilterBuilder::resource_subscriptions` is a target under caller-code premises (ZD2):
  the caller's `into_iter` returns an iterator that yields a finite list of items and then `None`
  (`Defs.CodecState.IterYields`) and each item converts by the caller's `into()`. Hunk S3 replaces
  upstream's `collect`, which also calls the iterator's `size_hint` and may consume it through
  `fold`/`try_fold`, by a `next` loop that never calls `size_hint`. The Lean statements are about
  the patched loop; they describe upstream only under a **Rust-level condition** that no Lean
  hypothesis expresses (ZD5–ZD5c): the caller's iterator is finite; its `size_hint` returns,
  without side effect or panic, with a lower bound not exceeding the items still to be yielded; and
  no impl, written outside the standard library, of an unstable std iterator-specialisation trait
  (`TrustedLen`, `InPlaceIterable`, `TrustedRandomAccess`, `TrustedRandomAccessNoCoerce`,
  `TrustedStep`) applies to the caller's iterator or anything it is built from (std adapters
  such as `Map`, `Take`, `Zip` and `Range` inherit these impls; ZD5c).
  Exception (ZD5a): a finite length whose `Vec<String>` would exceed `isize::MAX` bytes, announced
  by `size_hint` (e.g. `repeat_n("a", usize::MAX)`), makes upstream panic with "capacity overflow"
  and the loop fail when memory runs out, while the statements, which model neither, give success up
  to `Usize.max` items. Outside the condition upstream may panic, diverge or collect other items
  where the loop returns; the patch header and `trusted/evidence/README.md`, "Subscription filter
  externals", give the std paths and their agreement. Hunks S1 and S2 need no condition (the chain
  S1 replaces reads only the size hint of a std iterator). A stack overflow on a deeply nested
  `Value` is not modelled: dropping a deeply nested `Value` recurses, on the success path, in Z13
  `SubscriptionsListenRequestParams::with_meta` when the previous `_meta` is replaced, as for P05
  above; Z09 drops the replaced URI list (strings only). The five `Option` models are exact. The
  `RequestParamsMeta` impl of `SubscriptionsListenRequestParams` is not a target (ZD3); the listen
  result and acknowledgement types, not targets of this cycle (ZD3), are targets RP23–RP31 of the
  request/notification parameter builders since decisions RPD1–RPD2 (below).
- **Initialization and discovery API of `model.rs`** (patch 17, human decisions ID1–ID4): a stack
  overflow on a deeply nested `Value` under the server-information key
  `"io.modelcontextprotocol/serverInfo"` is not modelled (it aborts the process):
  `serde_json::Value` has a derived, recursive `Clone` and no iterative `Drop`
  (`serde_json 1.0.157`, `value/mod.rs` line 115), so the clone that
  `prim::implementation_from_value` makes (I16, I22), the decoding of that clone, and the drop of it
  or of a value that `Map::insert` replaces (I17–I19, hunk D2) recurse; the owned-`Value`
  deserializer also drops ignored values (`value/de.rs` lines 505–511).
  `ExtModel.decodeImplementationOwned` is opaque (human decision ID3); what it satisfies with
  `encodeImplementation`, e.g. `decodeImplementationOwned (encodeImplementation x) = some x`, enters
  a statement only as an explicit premise on the specific value stored (the two `_of_decode_encode`
  compositions; review rule "Serde outcomes"), backed by the patch-02 tests `i17_external_models`
  and `i17_discover_result_server_info`. The reads of the server-information key take the premise
  that the keys the lookup borrows before it fit in `usize::MAX` bytes (as F03; met by every Rust
  map). I31 `Implementation::from_build_env` is translated with the `env!` values of the translated
  build (`"rmcp"`, `"3.10.0"`); another crate version gives other literals. The `RequestParamsMeta`
  impl of `InitializeRequestParams`, `Display for ProtocolVersion` and the derived, serde and
  `schemars` impls are not targets (ID4).
- **Sampling API of `model.rs`** (patch 18, human decisions OD1–OD8): whether `Debug` escapes a
  non-ASCII character is the opaque predicate `ExtModel.nonAsciiDebugEscaped` (the Unicode classes
  of `char::escape_debug_ext` above U+007F, `U+FF9E` and `U+FF9F` included, which the pinned nightly
  writes verbatim and Rust 1.96, upstream's toolchain, escapes; decision OD2a): no statement opens
  it, the balance error is stated through `ExtModel.stringsDebug` unopened, and it is computable
  and the same on both toolchains for ASCII ids. The drop of the ids `retain` removes and of the
  replaced fields is not modelled (as every drop); the error texts panic in the models above
  `isize::MAX` bytes (`ExtModel.growString`), whereas Rust's amortized growth may already panic
  with "capacity overflow" for an unmatched id above about `isize::MAX / 2` bytes (not modelled;
  far beyond the `2^57`-byte address space). The extra vectors that hunks E1 and V1 allocate (the
  `Vec` of O05, capacity 4 instead of 1, not observable through the returned iterator) are covered
  only up to allocation failure, which is not modelled. The four `f32` setters (O29, O37–O39)
  store an abstract `F32` (decision OD5, the float rule). The patched copy builds only on nightly
  (hunk R1, `#![feature(register_tool)]`; decision OD1); the `patched-tests.yml` runs and the
  recorded runs use `nightly-2026-11-25`. `SamplingContent::{into_vec, is_empty, len, first}` as
  sampling targets (M09–M12), the `RequestParamsMeta` impl of `CreateMessageRequestParams`, the
  derived, serde and `schemars` impls and the `STOP_REASON_*` constants are not targets (OD4).
- **Tool-call API of `model.rs`** (patch 19, human decisions DD1–DD6): the text of a float is the
  opaque `ExtModel.f64JsonText`, known only to have at most `ExtModel.f64JsonTextMaxBytes` = 24
  UTF-8 bytes (decision DD2a; `zmij 1.0.23`, `BUFFER_SIZE`, `src/lib.rs` line 125, the formatter
  that `serde_json 1.0.157` calls for every finite `f64`; `zmij 1.0.23` is pinned in `PINNED_DEPS`,
  so the cited formatter cannot drift; backed by the DD test `d19_float_text_bound`); no statement
  opens it, and the statements' vectors hold no float. The JSON text model is of `serde_json`
  without `preserve_order` (keys in the `BTreeMap` order) and without `arbitrary_precision` (the
  `Number` mirror); the translated configuration enables neither, while rmcp's dev-dependencies
  enable `arbitrary_precision`, so the integer path was also run in a scratch crate without it.
  `ExtModel.serdeJsonFromValue` and `ExtModel.serdeJsonFromStr` (D07) are opaque: a panicking,
  non-terminating, non-deterministic or side-effecting `Deserialize` impl of the caller's type is
  not modelled (as `serde_json::from_slice`), and no statement relates two decoder outcomes (review
  rule "Serde decoders of the tool-call API"). A stack overflow in the serializer, the
  deserializers, a clone or a drop of a deeply nested `Value` is not modelled. `value_to_string`
  panics in the model above `isize::MAX` bytes (`ExtModel.growString`), whereas Rust's amortized
  growth may already panic earlier (not modelled; far beyond the `2^57`-byte address space). The
  drop of replaced fields and of the unused `content` of D07 is not modelled. The custom
  `Deserialize` of `CallToolResult` (DD3), the `RequestParamsMeta` impl and the derived `Default` of
  `CallToolRequestParams` and the derived, serde and `schemars` impls (DD4) are not targets.
- **Request/notification parameter builders of `model.rs`** (patch 20, human decisions RPD1–RPD3,
  lead decision RPD4): the two models reuse the reviewed `NumberOrString` codecs of patch 09
  (`ExtModel.encodeNumberOrString`, `ExtModel.decodeNumberOrString`; decision YD1), with their
  stated exceptions: `RequestId::deserialize` on a `&Value` first deserializes a copy of the whole
  value, and a stack overflow on a deeply nested value under the subscription-id key is not modelled
  (it aborts the process), nor is one when that copy, or a value replaced by `Map::insert` in RP25
  `set_subscription_id` or RP27 `set_server_info`, is dropped (`serde_json 1.0.157` has no iterative
  `Drop` for `Value`). The float case of the decoding goes through the opaque
  `ExtModel.f64IntegralToI64` (float rule), and the `f64` fields of `ProgressNotificationParam` are
  only moved. RP26 and RP27 reach the patch-17 models (`decodeImplementationOwned`,
  `encodeImplementation`, opaque outcomes): the round trip of a stored `Implementation` enters a
  statement only as a premise on the specific value (review rule "Serde outcomes"), backed by the
  patch-02 tests `i17_external_models`, `i17_discover_result_server_info` and `rp20_server_info`.
  The reads of the subscription-id and server-information keys take the premise that the keys the
  lookup borrows before the key fit in `usize::MAX` bytes (as I16a; met by every Rust map). The six
  `RequestParamsMeta` impls, the custom `Deserialize`, the `JsonSchema` impl and the
  `Deref`/`DerefMut` of `SubscriptionsListenResultMeta`, `deserialize_ttl_ms`,
  `deserialize_cache_scope`, the derived `Default` of `PaginatedRequestParams` and
  `GetPromptRequestParams` and the other derived, serde and `schemars` impls are not targets (RPD2,
  RPD3); `ListToolsResult` and `ListSkillsResult` were deferred (RPD3) to the cycle of the second
  half of `model.rs` (MH10–MH13, MH23–MH26, next bullet). No new `opaque` constant.
- **Second half of `model.rs`** (patch 21, decisions MHD1–MHD7): the drop of the replaced
  `MetaObject`/`RequestMetaObject`/`NotificationMetaObject` or `Value` fields in MH03, MH05, MH08,
  MH09, MH21, MH28 and MH31 is not modelled (as every drop; a deeply nested `Value` recurses when
  dropped, and a stack overflow there is not modelled); nor is the drop of the unused value of
  `Option::get_or_insert` (the argument, dropped when the option is `Some`), whose instantiations in
  MH37, `u64` and `CacheScope`, have no drop glue; the drop glue of `Extensions` is the bullet
  "`Extensions` drops" below. Allocation failure is not modelled. The `Deref`/`DerefMut` of
  `TaskStatusNotificationParams` (MHD3), the six `RequestParamsMeta` impls, the `ts_union!` `From`
  impls and the serde, `schemars` and derived impls (MHD4), and the 13 `const_string!` marker types
  with their impls, the `ConstString::as_str` default and the `VALUE` constants that MH32 reaches
  (MHD6) are not targets. The only new `opaque` constant is `ExtensionsCarrier` (37 in all).
- **`annotated.rs` builders** (no patch, decisions AND1–AND7): `extension.rs` is not covered
  (`Box<dyn AnyClone>` trait objects, AND1) and `Annotations::for_resource` is not a target (its
  assertion compares an `f32`; float rule, AND2). The `String` allocation of `to_rfc3339` and the
  drop of the replaced `audience`/`last_modified` are not modelled. The serde, `schemars` and other
  derived impls are not targets. New `opaque` constants: `nowSubmilliNanos` and `rfc3339` (39 in
  all).
- **`handler/server` code and `negotiate_protocol_version`** (patch 22, decisions HSD1–HSD8, HSD5a):
  stack depth: the recursion of hunk S3 (`newest_index_with_initialize`, HS04c) takes a stack frame
  per element of the server's supported-version list in a debug build (measured on
  aarch64-apple-darwin, debug profile, in spawned threads: a 2 MiB thread overflows between 21,210
  and 21,987 entries, an 8 MiB one between 87,284 and 88,062, about 96 bytes per frame; on
  x86_64-unknown-linux-gnu, the translated target, a reviewer's replica measured an 80-byte debug
  frame, so these figures are the conservative ones; the callers' frames above the call reduce the
  depth), where upstream's iterator chain uses constant stack. This is a stated exception, not a
  premise ((W) of `specs/README.md`; HSD5a, replacing HSD5): the model has no stack, the abort is
  not modelled, and the HS04 statements (and those of HS04a–HS04c) take no length premise and hold
  for the model for every length of the list. The `tracing` events moved by hunks S1 and V1 keep
  their level, message, fields and, through an explicit `target:`, their target; their callsite
  module path, line, name (`event <file>:<line>`) and identity change (HSD6, as AD2). The three
  event functions are `ok ()`: the logging side effect is not modelled. The invalid-characters
  warning is one opaque text per name, while Rust lists the characters in the order of a `HashSet`
  with a fresh `RandomState`, so its text can vary between calls (HSD8, as `randomState`).
  `tool_name_validation::prim::invalid_chars_message` (HS01, HS02) is modelled as never panicking,
  while its two `HashSet`s take `RandomState::new`, which can panic (the bullet "Random source of
  `RandomState::new`" below). Allocation and the drops of the moved values (earlier in patch 22 than
  upstream for J1, S2, V1; patch header) are not modelled. Not covered (HSD1): `Router`,
  `ToolRouter` except its registration and visibility API (covered since 2026-12-14, patch 25,
  below), `PromptRouter` except its registration API (covered since 2026-12-16, patch 26, below),
  the request contexts, the schema caches and the generic `IntoCallToolResult` for `T:
  IntoContents`. New `opaque` constants: `toolNameInvalidCharsMessage` and
  `unsupportedProtocolVersionData` (41 in all).
- **`transport/` helpers** (patch 23, human decisions of 2026-12-08/09): hunks S1 and S2 compute the
  pieces of `split_unquoted` and the essences of `accepted_media_types` eagerly into `Vec`s, where
  upstream's `split` and iterator chain compute them as the caller pulls (a difference in time and
  memory: the time is not modelled; the memory of the two collected `Vec`s is modelled by the size
  bound of `ExtModel.collectVec`, which gives the two patch-induced premises, premise (F) of TR12
  and clause (1) of `AcceptFits` of TR13, unreachable in practice, TRD12). `session_id` (TR03) is
  modelled as never panicking, while `Uuid::new_v4` panics when the operating system's random source
  fails (`uuid-1.26.1/src/rng.rs` lines 53–63); its random bits are the one opaque value
  `uuidRandomBits`, so the model returns the same session id on every call, where Rust returns fresh
  ones (that they differ and that their random bits vary are Rust-side facts, checked only by two
  patch-02 tests: `tr_session_id_distinct_values` checks that 64 ids differ,
  `tr_session_id_random_bits_vary` that each of the 122 free bits varies): no statement may state or
  rely on two session ids being equal or different. The response bodies of TR14 are the opaque
  `textBody` of their text (TRD2; the response head, status, version and headers, is exact), the URI
  parsing of TR24–TR26 three opaque functions (TRD3; the authority parsing, three more until
  2026-12-17, is exact since, HVD3; TR22–TR26 confirmed over it, HVD5). The `Debug` of `http::Error`
  is total, not exact. New `opaque` declarations: the eight functions and constants and four
  carriers of patch 23 (53 in all then; five and three of them since HVD3).
- **`ToolRouter` registration and visibility** (patch 25, human decisions TRRD1–TRRD8 of 2026-12-14;
  signed off, TRRD9; the statements TRR01–TRR17, TRR07a signed off on 2026-12-14, TRRD16, and
  proved): (1) the notifier is a ghost call counter (`prim::Notifier`, TRRD3): the model counts the
  calls of `prim::notify` and keeps no callback, so what the callback does (in the SDK: spawn a task
  that sends `notifications/tools/list_changed`, or nothing while no peer is bound) is not modelled;
  the model's `notify` is always `ok`, and a callback that panics is not modelled, nor a callback
  that does not return (a caller's callback that blocks; TRRD14 (1), added here by TRRD15 (2)),
  including the SDK's own that panic: the callbacks of `bind_peer_notifier` and
  `deferred_peer_notifier` (`handler/server/router/tool.rs` lines 519–529, 532–550) call
  `tokio::spawn` (lines 523, 542), which panics outside a Tokio runtime (tokio 1.54.2, as resolved
  on 2026-12-14 (not pinned; cited only for a stated exception, no model relies on it),
  `src/task/spawn.rs` lines 101–103, 211–214); in `disable_route` the call precedes the insert into
  the disabled set (lines 476–478), so such a panic leaves the tool enabled (observation O5 of
  `trusted/evidence/README.md`, bug H88); a router and its clone count separately while the Rust
  clone shares the callback (no target clones a router); (2) `ToolRoute` is abstract (TRRD2): a
  statement speaks of a route only through `ExtModel.toolAttr`; (3) `slice::sort_by` (TRRD4) is
  exact only for a comparator that is a total preorder and does not fail: for another comparator
  Rust's order is unspecified and Rust may panic ("user-provided comparison function does not
  correctly implement a total order"), the model returns its insertion order; the model calls the
  comparator in its own order and number of times, so the effects of a stateful comparator are not
  Rust's; the one caller, `list_all`, compares `Cow<str>` names by `Ord` (a total order, stateless);
  (4) `HashMap::into_values` yields the values in the model's entry order, where Rust's is the
  unspecified table order: `merge` (and `Add`, `AddAssign`) adds the other router's routes in that
  order, so its result depends on the order only when two of the other router's routes carry equal
  `attr` names (possible only through the public field `map` with keys other than the names), a case
  a statement excludes or does not depend on; tools with equal names in `list_all` keep the order of
  `visible_tools` (rule "`HashSet` order"); (5) the `Cow` models take their type arguments in any
  universe since this cycle (no semantic change; human decision TRRD6); (6) clones and drops of
  caller data are not modelled: `list_all` clones each visible `Tool` (`item.attr.clone()`, line
  586; the derived `Clone`, recursive through the `serde_json` values of `_meta`), so a stack
  overflow on a deeply nested `_meta` is not modelled (as for L18, bullet "`tool.rs` models");
  `add_route` drops the route it replaces (line 439), `remove_route` the route it removes (line
  457), `merge`, `Add` and `AddAssign` the routes they replace and the other router's notifier,
  `set_notifier` (line 510) and `clear_notifier` (line 514) the previous callback; a dropped route
  runs the destructors of its handler closure (caller code; key (P) of `specs/README.md`, bullet
  "Caller `Drop`") and drops its `Tool`, recursive through the `serde_json` values of its `_meta`
  and, when the last reference goes, of its schema maps `input_schema` and `output_schema`
  (`Arc<JsonObject>`; the clone of `list_all` shares them, it does not copy them), so a stack
  overflow while dropping a deeply nested `_meta` or schema map is not modelled either (TRRD15 (1);
  the schema maps: reviewer finding TFc-3). `HashSet::new` (TRR01, TRR02) is modelled as never
  failing (the bullet "Random source of `RandomState::new`"). Not covered (TRRD1):
  `IntoIterator::into_iter`, the `WithToolAttr` builders, `with_route`, `with_sync_tool`,
  `with_async_tool`, `bind_peer_notifier`, `deferred_peer_notifier`, `call`, `Clone` and `Debug` of
  `ToolRouter`. New `opaque` constants: `ToolRouteCarrier` and `toolAttr` (55 in all).
- **`PromptRouter` registration** (patch 26, human decisions PRRD1–PRRD3 of 2026-12-15; the patch
  and the models signed off on 2026-12-16, PRRD4, PRRD5; the statements PRR01–PRR12 signed off on
  2026-12-16, PRRD8, with the limits of PRRD9, and proved): (1) `PromptRoute` is abstract (PRRD2, as
  `ToolRoute`): a statement speaks of a route only through `ExtModel.promptAttr`; no target builds,
  calls or clones a route; (2) `prim::all_prompts` yields the `attr` of the entries in the model's
  entry order, where Rust's is the unspecified table order of `values()`; `list_all` sorts by name
  afterwards (the stable `slice::sort_by` model of patch 25, exact for the total order of `String`),
  so only the relative order of prompts with equal names (possible only through the public field
  `map` with keys other than the names) follows the entry order (rule "`HashSet` order");
  `HashMap::into_values` in `merge` (and `Add`, `AddAssign`) likewise, as in item (4) of the bullet
  above; (3) clones and drops of caller data are not modelled: `list_all` clones each `Prompt`
  (`item.attr.clone()`, upstream line 192; the derived `Clone`, recursive through the `serde_json`
  values of `_meta`), so a stack overflow on a deeply nested `_meta` is not modelled; `add_route`
  drops the route it replaces (line 159), `remove_route` the route it removes (line 169), `merge`,
  `Add` and `AddAssign` the routes they replace, `with_route` (through `add_route`) likewise; a
  dropped route runs the destructors of its handler closure (caller code; key (P) of
  `specs/README.md`, bullet "Caller `Drop`") and drops its `Prompt`, recursive through the
  `serde_json` values of its `_meta` (`model/prompt.rs` lines 24–25), so a stack overflow while
  dropping a replaced or removed route's `Prompt` with a deeply nested `_meta` is not modelled
  either, for `add_route`, `remove_route`, `merge`, `Add`, `AddAssign` and `with_route` (as item (6)
  of the bullet above, TRRD15 (1)); (4) `HashMap::new` (PRR01, PRR02) is modelled as never failing
  (the bullet "Random source of `RandomState::new`"). Not covered (PRRD1): `PromptRoute::new`,
  `new_dyn`, the `IntoPromptRoute` impls of `(P, H)` and of the `#[prompt]` adapter,
  `IntoIterator::into_iter`, `Clone` of `PromptRouter` and of `PromptRoute`, `get_prompt`, `Debug`.
  New `opaque` constants: `PromptRouteCarrier` and `promptAttr` (57 in all).
- **HTTP `Host` and `Origin` checks** (patch 27, human decisions HVD1–HVD3 of 2026-12-17, signed off
  by HVD6; statements signed off on 2026-12-18, HVD8): (1) `http::response::Builder::header` never
  returns the error `MaxSizeReached` of a header map grown past its limit
  (`http-1.6.0/src/header/map.rs` lines 1900–1945); HV01 adds one header to an empty map; (2) the
  seven `tracing` events of HV03–HV05 are not modelled (bullet "Tracing events"); (3)
  `CancellationToken::new` is one value for every call, so no statement may say that two
  configurations share or do not share a token; (4) the setters' caller iterator and `Into<String>`
  are caller code (bullet "Caller code"); hunks S1 and S2 replace upstream's `collect` (lines 359,
  371) by a `next` loop, as hunk S3 of patch 16, so HV07 and HV09 describe upstream only under the
  Rust-level iterator condition of Z09 (bullet "Subscription filter API of `model.rs`"), a stated
  exception that no Lean hypothesis expresses; and the drop of the replaced list is not modelled;
  (5) hunk D changes the type of the public field `session_store` in the copy only, so code that
  assigns an `Arc<dyn SessionStore>` to it compiles on the unmodified source and needs `.into()` on
  the copy. New `opaque` constants: `CancellationTokenCarrier`, `SharedSessionStoreCarrier`,
  `newCancellationToken` (60 in all with them, 56 since the exact `Authority` model, which removes
  `AuthorityCarrier`, `authorityTryFrom`, `authorityHost` and `authorityPortU16`). The exact
  `Authority` is total where Rust's `host` panics, on texts that `Authority::try_from` refuses; the
  opaque `uriAuthority` may give any text in the model.
- **Protocol-header checks** (the PH hunks of patch 27, human decisions PHD1–PHD5 and PHD7, signed
  off by PHD15; statements signed off on 2026-12-20, PHD24): (1) the `tracing` event of PH01
  (`prim::warn_init_version_mismatch`) is not modelled (bullet "Tracing events"); (2) `[&str]::join`
  in `prim::missing_meta_message` panics when the total length overflows `usize`, which the model
  does not have (at most two keys reach it); (3) `prim::body_headers_check`, the tail of PH11, is
  modelled relative to the opaque `toolsCallName` and `standardHeadersOutcome`, so PH11 is exact for
  its version gate and its `initialize` branch only (PHD1); a stack overflow (an abort) is not
  modelled: in the recursion of `serde_json::to_value(message)`
  (`serde_json-1.0.157/src/value/mod.rs` lines 1022–1027, the `Serialize` of `Value`,
  `src/value/ser.rs` lines 11–31) and of the drop of the serialized value over a deeply nested
  message (its `_meta`, `params` or tool `arguments`), and in the recursion of
  `collect_property_annotations` (`mcp_headers.rs` lines 118–138) over a deeply nested tool schema;
  a message that `expect_json` parsed (`serde_json::from_slice`, `server_side_http.rs` line 256,
  nesting limit 128, `src/de.rs` line 63) is not deep enough for the first, but PH11 as a function
  takes any message; (4) the serialized error body of PH05–PH07 is the opaque `jsonRpcErrorBody`
  (TRD2 extended): the response head is exact, the bytes of the body are not modelled. New `opaque`
  constants: `extensionsRequestMeta`, `jsonRpcErrorBody`, `toolsCallName`, `standardHeadersOutcome`
  (60 in all).
- **Enterprise-managed authorization checks** (patch 28, human decisions EMD1–EMD4 of 2026-12-21 and
  EMD6–EMD8 of 2026-12-22, signed off by EMD12; statements signed off on 2026-12-23, EMD16): (1)
  `prim::split_space_set` stores `ExtModel.randomState` as the hash builder of the set of scopes and
  the order of its elements is not the table order of Rust (bullets "`HashSet`" and "Random source
  of `RandomState::new`"; review rules "`randomState`" and "`HashSet` order", EMD8); (2)
  `Url::username` and `Url::password` are the opaque `urlUsername` and `urlPassword` (`url.Url` is
  abstract; that the parser never writes an empty password, so that `password` is never `Some("")`
  on a parsed URL, is not stated; their no-panic assumption: bullet "`url::Url::{username,
  password}`"; review rule of the seven opaque `url` values, EMD7). The restated predicate
  `ExtModel.isScopeToken` of `prim::all_scope_tokens` adds no trust: its agreement with the
  translated `is_scope_token` (EM02) is proved (EMD6). (3) The EM statements take as stated
  exceptions, not premises (EMD14): (N), the panic of `RandomState::new` when the random source
  fails, for the set of EM03 (bullet "Random source of `RandomState::new`"), and the key "`url`
  parser", a panic inside `Url::parse` or the five component readers that EM01 calls (`host`,
  `scheme`, `username`, `password`, `fragment`; bullets "`url::Url::{username, password}`" and
  "`url::Url::{parse, host, host_str}`"), for EM01, EMC2 and EMC6. New `opaque` constants:
  `urlUsername`, `urlPassword` (62 in all).
- **x-mcp-header annotation checks of `mcp_headers.rs`** (patch 30, human decisions PAD1–PAD12 of
  2026-12-25 to 2026-12-28, signed off by PAD12; statements signed off on 2026-12-28, PAD18): (1)
  stack depth: hunks C, H, V and O write loops and iterator adaptors as recursions over the same
  iterators, which in the patched Rust take one stack frame per entry of a `properties` map
  (`collect_property_entries`), per annotation (`push_param_header_annotations`), per key of a path
  (`value_at_keys`) and per entry, map value or array item scanned
  (`entries_have_off_chain_annotation`, `schemas_have_off_chain_annotation`,
  `items_have_off_chain_annotation`), where upstream's loops and adaptors use one frame for the
  whole iteration; the recursion of `collect_property_annotations` (bullet "Protocol-header
  checks", (3)) and that of the off-chain scan PA05–PA07 into nested schemas (upstream lines
  207–238 at `7caec76`) are upstream's own, and a stack overflow there is not modelled either. Lean
  emits them as ten `partial_fixpoint` definitions (PAD3); the model has no stack, a stack overflow
  (an abort) is not modelled, and the PA statements take no premise on the stack depth, nor on the
  number of entries, annotations, path keys or scanned items (PAD4, as HSD5a for patch 22), but for
  the Lean-only bound (C) of the Aeneas `Vec::push` (`ChainFits`, `AnnotationsFit`: every path at
  most `usize::MAX` names, at most `usize::MAX` annotations), which every Rust value meets, accepted
  for PA01–PA04 and PAC4 as an exception to the text of PAD4 (PAD13). (2) The `seen` set of PA01 is
  created by `HashSet::new` (the model of patch 25, `ExtModel.randomState`; bullets "`HashSet`" and
  "Random source of `RandomState::new`") and filled by the `HashSet::insert` model with the
  ASCII-lowered annotations. (3) `prim::number_to_string` writes a float through the opaque
  `ExtModel.f64JsonText` (float rule) and models the build without `arbitrary_precision` (bullet
  "serde_json"); `prim::type_message` writes the `Debug` text of a string through
  `ExtModel.strDebug`, exact up to the opaque `nonAsciiDebugEscaped` (as patch 18). (4) The path
  texts and the messages are subject to the `String` length limit (`ExtModel.growString`; size
  convention). (5) The PA statements take as stated exceptions, not premises: (W) stack depth, item
  (1) (PA01–PA07, PA10 and PAC2–PAC4); allocation (PA01–PA04, PA08, PA09 and PAC4); and (N), the
  panic of `RandomState::new` when the random source fails, for the set `seen` of PA01 and PAC4
  (bullet "Random source of `RandomState::new`"; PAD14); PAC5, about the definitions alone, has
  none. No new `opaque` constant (62 in all).
- **`InputRequest` drops** (patch 10, decision QD1): dropping an `InputRequest` (in an
  `InputRequests` map that Q09 drops) runs the destructors of the values in its `Extensions` (boxed
  trait objects, possibly caller code), which the abstract type does not model.
- **`Extensions` drops** (second half of `model.rs`, decision MHD2): drop glue of `Extensions` is
  not modelled: dropping a request or notification envelope runs the destructors of the trait
  objects in its `Extensions` (arbitrary user types inserted with `Extensions::insert`). No MH
  target drops one: MH32 only borrows the envelope, and MH38 and MH39 return it in both arms.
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
- **`url::Url::{username, password}`** (patch 28, EMD4, signed off by EMD12) are assumed to return
  and not to panic: `password` has a `debug_assert!` (url-2.5.9 `src/lib.rs` line 1093, in lines
  1086–1098), which holds for every URL the parser builds (`src/parser.rs` lines 904–930 write the
  `@` after a username or password); `username` slices within the serialization (lines 1053–1060).
  For EM01, EMC2 and EMC6 this is part of the stated exception "`url` parser" of `specs/README.md`
  (EMD14).
- **`url::Url::{parse, host, host_str}`** are assumed to return and not to panic; so are
  `Url::scheme` and `Url::fragment` (the patch-06 models `url.Url.scheme` and `url.Url.fragment`,
  over the opaque `urlScheme` and `urlFragment`; url-2.5.9 `src/lib.rs` lines 902–904 and 1544–1549,
  with the `debug_assert!` at line 1546), and `Url::join` and the setters inside
  `auth::prim::issuer_url` (patch 06). For EM01, EMC2 and EMC6 a panic inside `Url::parse` or the
  readers `host`, `scheme` and `fragment` is part of the stated exception "`url` parser" of
  `specs/README.md` (EMD14). Exception for the setters of `issuer_url`: for a discovery URL of more
  than `u32::MAX` bytes with no query and no fragment (which `Url::parse` accepts), they can panic
  (`to_u32(..).unwrap()`, url-2.5.9 `src/lib.rs` 1768); A09 statements take a premise bounding the
  URL (decision AD7). Exception for `Url::join`: with debug assertions on (the translated
  configuration), it can panic at url-2.5.9 `src/parser.rs` 1304 for a `file:` base whose last path
  segment is a normalized Windows drive letter, joined with an input whose first segment is `..` or
  a percent-encoded double dot; A07 statements assume the base URL's scheme is `http` or `https`
  (decision AD8).
- **Tracing events** (`auth::prim` log functions, patch 06; the three event functions of patch 22;
  the seven `warn_*` functions of patch 27 and its `warn_init_version_mismatch`, PHD2, PHD15;
  through it PH01 and PH08) are `ok ()`: the logging side effect is not modelled (a subscriber that
  panics or blocks included; through HS01 also TRR03, TRR04, TRR15, TRR16, named on 2026-12-14,
  TRRD13).
- **Caller code**: caller conversions or closures with side effects outside their state are not
  covered (K04, K05, K08–K10; key (I) of `specs/README.md` for R04–R06, R11, R12, R15; since patch
  25 also TRR07, TRR10, the caller's `name.into()`, accepted on 2026-12-14, TRRD13; since patch 26
  also PRR11 `with_route`, the caller's `into_prompt_route`, accepted on 2026-12-16, PRRD9; since
  patch 27 also HV02, the caller's `message.into()`, and HV07 and HV09, the caller's iterator and
  `into()`, accepted on 2026-12-18, HVD8; Z09 and Z10, whose caller code is of the same kind, named
  here since then; since the PH hunks of patch 27 also PH05–PH07, the caller's `message.into()`, and
  PH11, the schema closure `tool_schema`, a caller `Fn` (for both: side effects outside the argument
  or state, or a result that depends on anything else), accepted on 2026-12-20, PHD19, PHD24).
- **Random source of `RandomState::new`**: every model whose Rust code creates a `RandomState` never
  fails (one that returns the `RandomState` returns `ExtModel.randomState`), while on a thread's
  first `RandomState` Rust's `RandomState::new` (`std/src/hash/random.rs` lines 55–76) runs
  `hashmap_random_keys`, which panics when the operating system's random source fails
  (`std/src/sys/random/linux.rs` lines 166–172, `getrandom` with `insecure = true`: the panics at
  lines 127 and 159). This applies to each such model (`formal/trusted/Rmcp/FunsExternal.lean`):
  `HashMap::new` (R15; exception (N) of `specs/README.md`; since patch 25 also TRR01, TRR02),
  `HashSet::with_capacity` (patch 04, K13, K16: "`HashSet` random source" of `specs/README.md`),
  `tool_name_validation::prim::invalid_chars_message` (patch 22, HS01, HS02; accepted as exception
  (N) by the human on 2026-12-08; through HS01 also TRR03, TRR04, TRR15, TRR16, accepted on
  2026-12-14, TRRD12) and `HashSet::new` (patch 25, TRR01, TRR02; accepted as
  exception (N) by the human on 2026-12-14, TRRD11); `HashMap::new` reached by PRR01, PRR02
  (accepted as exception (N) by the human on 2026-12-16, PRRD9); `enterprise::prim::split_space_set`
  (patch 28, EM03 `parse_scope` and its companions EMC3, EMC4; accepted as exception (N) by the
  human on 2026-12-23, EMD14); `HashSet::new` reached by PA01 and its companion PAC4 (patch 30, the
  set `seen`; accepted as exception (N) by the human on 2026-12-28, PAD14).
- **Caller `Drop`**: drops are not translated; a caller `Drop` impl that panics is not covered (key
  (P) of `specs/README.md`, R11, R12, R15; since patch 25 also TRR03–TRR05, TRR11, TRR12, TRR15,
  TRR16; since patch 26 also PRR03, PRR04, PRR05, PRR08, PRR09, PRR11, accepted on 2026-12-16,
  PRRD9; since patch 27 also HV07 and HV09, the caller's iterator, accepted on 2026-12-18, HVD8; Z09
  named here since then; since the PH hunks of patch 27 also PH11, a caller `Drop` of the schema
  closure, accepted on 2026-12-20, PHD19, PHD24).
- **Patch-induced premises** of K13/K16 (`NfkcFits`, `hlen`) and of TR12/TR13 (premise (F),
  `AcceptFits` clause (1); TRD12): patches 04 and 23 under ["What each patch
  changes"](../trusted/patches/README.md#what-each-patch-changes) and in the patch headers.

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
  Extension (human decisions AND7, AND7a, AND7b and AND7c, 2026-12-06): in addition to the
  exceptions above, only (i) the spec theorem of `model.annotated.Annotations.with_timestamp_now`
  (AN04) and its restatement and (ii) the unrestated step lemma `chrono.offset.utc.Utc.now_spec` in
  `proofs/Proofs/External/` may mention `model.annotated.Annotations.with_timestamp_now`,
  `chrono.offset.utc.Utc.now`, `ExtModel.nowMs`, `ExtModel.nowSubmilliNanos` or the `Defs`
  definition of the `Utc::now` model value; of these names that definition itself names only `nowMs`
  and `nowSubmilliNanos`, and any other mention of it counts as a mention of both (AND7c). AN04
  concludes only that the result is `self` with `last_modified := some (ExtModel.rfc3339 …)` of
  that model value at offset 0 (the value of `with_timestamp` at it, written through the `Defs`
  definition, so the statement names no intermediate function and stays top-level, AND7b);
  `now_spec` concludes only that the result is that model value. Their docstrings state the
  one-reading caveat. No statement has a premise or conclusion about the values of `nowMs` or
  `nowSubmilliNanos`, and none relates two calls of `with_timestamp_now` or `Utc::now`. No
  statement states a law of `ExtModel.rfc3339` (no injectivity, length or format fact, AND7); AN03
  concludes only that the result is `self` with `last_modified := some (rfc3339 …)` of the
  timestamp (directly or through the `to_rfc3339` model; AND7c).
- **`randomState`.** No statement has a premise or conclusion about its value or about the
  `hash_builder` of a map built by `HashMap::new`, or of a set built by `HashSet::new` or
  `prim::split_space_set` (human decision EMD8, 2026-12-22), and none states or relies on the
  equality (or inequality) of maps or sets, or codecs containing them, built by distinct calls of
  these functions (e.g. two results of `new_with_keyring`): in Rust their keys differ (`std/src/hash/random.rs` lines
  71–75), and the `hash_builder` is unobservable through the modelled API. A conclusion that a
  result's `hash_builder` equals that of an argument map (the same map, changed in place or moved
  through, as TR43's insert branch) names no value and is allowed (TRD13).
- **`handler/server` values** (decisions HSD3, HSD8; the no-content rule).
  `ExtModel.toolNameInvalidCharsMessage` and `ExtModel.unsupportedProtocolVersionData` appear in
  conclusions only unopened, as the warning or the error data returned (HS01, HS02, HS04, HS05). No
  statement has a premise or conclusion about their values (no text, length, prefix, listed
  character, field or shape) or relates two of their values (for two names, two version lists or two
  calls). As for `randomState`, no statement states or relies on the equality of the warnings of two
  calls of `validate_tool_name` or `validate_and_warn_tool_name` with the same name: the model gives
  one text per name, Rust's text can vary between calls.
- **`transport/` values** (decisions TRD2, TRD3, TRD5, TRD8, TRD9, HVD3; the no-content rule; rule
  text by human decisions of 2026-12-09 and 2026-12-10; the passages on the exact `Authority`
  functions and on `uriAuthority` by HVD5 (human decision 2026-12-17)). `ExtModel.uriTryFrom`,
  `uriSchemeStr`, `uriAuthority`, `textBody` and `uuidRandomBits` (until 2026-12-17 also
  `authorityTryFrom`, `authorityHost` and `authorityPortU16`, which are exact definitions since
  human decision HVD3 and no longer under this rule) appear in conclusions only unopened, as the
  value returned. No statement has a premise or conclusion about their values (the outcome of a
  parse for a given string, the bytes of a body, a particular text of a session id) or relates two
  of their values. Allowed (human decision of 2026-12-09, after review round 3): facts true of every
  value of `uuidRandomBits`, that is of every session id text (36 characters, `-` at positions 8,
  13, 18 and 23, lowercase hexadecimal digits elsewhere, version digit `4`, variant digit `8`–`b`),
  and statements that branch on the outcome of any of the three opaque URI functions (`uriTryFrom`,
  `uriSchemeStr`, `uriAuthority`; human decision of 2026-12-09, after review round 4) and hold for
  every outcome (the allowlist results of TR20–TR26 were stated so, for the then six functions;
  TR22–TR26 were confirmed over the exact `Authority` model by HVD5); a statement may also branch on
  the joint outcome of several of them (such as the outcomes for the allowlist entries in TR26, each
  through TR25 and TR24) if its conclusion holds for every combination (human decision TRD9 of
  2026-12-10, question X7). The authority that `uriAuthority` returns stays under this rule: the
  exact `authorityHost` and `authorityPortU16` may be applied to it, but no statement states or
  assumes anything about its text, not even that `Authority::try_from` accepts it. The text results
  of `uriSchemeStr` and `authorityHost` are `ExtModel.SliceString` values, Lean `String`s whose
  UTF-8 bytes the models of `Uri::scheme_str` and `Authority::host` return
  (`ExtModel.SliceString.toStr`): they are UTF-8 by construction, as a Rust `&str` is (human
  decision TRD8 of 2026-12-10, review finding TR6-3), so `to_ascii_lowercase` on them (TR20, TR24)
  cannot fail `undef`; this is a property of the type, not a statement about a value, and the
  no-content rule is unchanged. As for `randomState`, no statement states or relies on two session
  ids (or two bodies) being equal or unequal.
- **`newCancellationToken`** (patch 27, HVD2; rule text by HVD5 (human decision 2026-12-17)). It
  appears in conclusions only unopened, as the token that `Default` returns (HV06). No statement
  says what it is, or that the tokens, or the configurations holding them, of two calls are equal,
  shared or different.
- **Protocol-header values** (the PH hunks of patch 27, PHD2; rule text approved by PHD8 (human
  decision 2026-12-19)). `ExtModel.jsonRpcErrorBody` is under the
  no-content rule of `textBody` (TRD2 extended to the serialized bodies of PH05–PH07): it appears
  in conclusions only unopened, as the body of the response returned; no statement says what bytes
  it has or relates the bodies of two errors. `ExtModel.extensionsRequestMeta`,
  `ExtModel.toolsCallName` and `ExtModel.standardHeadersOutcome` appear only unopened: a statement
  may branch on their outcome (the stored `_meta` or none; a tool name or none; `Ok` or the reason)
  if its conclusion holds for every outcome, and may use that each is a function of its arguments
  (the same request, message and headers give the same value, as the Rust code reads the same
  stored value and serializes the same message); no statement says what they give for a given
  request, message or header map, or relates their values for different arguments. A statement
  may also have as a premise a Lean-side size bound on the stored `_meta` that
  `ExtModel.extensionsRequestMeta` gives for the request it is about (`Defs.Meta.KeysFit`, or
  `Defs.Meta.StringAtFits` at the version key, of `Defs.Tower.requestMeta`), which every Rust
  `serde_json::Map<String, Value>` meets; the premise says nothing else about that value. Its
  satisfiability rests on that Rust bound: no Lean term determines the stored `_meta` of a given
  request (clause added by PHD16, human decision 2026-12-19; wording approved by PHD21). A failure
  companion may also have as a premise that `ExtModel.toolsCallName` gives a name for the message
  it is about (`ExtModel.toolsCallName message = some toolName`, the case of the tail of PH11 in
  which the schema closure is called); the premise says nothing about which messages have a name,
  and its only witness is a `tools/call` request or notification whose `params.name` is text in
  Rust (`tower.rs` lines 1047–1054; `ph_standard_headers`), as `ExtModel.toolsCallName` is opaque
  (clause added by PHD20, human decision 2026-12-20; wording approved by PHD26).
- **`serdeJsonFromSlice`.** A statement may only say that the result of
  `open_json`/`open_json_with` is this outcome for the opened payload, mapped as the Rust code
  maps it; no statement relates two calls of `open_json`/`open_json_with` or
  `serde_json::from_slice`.
- **Serde decoders of the tool-call API** (decision DD2, patch 19). `ExtModel.serdeJsonFromValue`
  and `ExtModel.serdeJsonFromStr` appear in conclusions only unopened: a statement may say which of
  them `CallToolResult::into_typed` (D07) applies to which input, in the Rust order of its three
  cases, and that the result is that outcome. No statement relates two decoder outcomes (two
  calls, or `from_value` with `from_str`, e.g. that the text of `structured(v)` decodes to what
  `v` decodes to), and none has a premise about their values. `ExtModel.f64JsonText` is used only
  through its type's bound (`ExtModel.f64JsonTextMaxBytes`, decision DD2a); no statement says what
  text a float has.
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
  entries are sorted by key, and statements may rely on that. A statement about EM03 `parse_scope`
  states its `some` result only up to order (membership with `Nodup`, or `Perm`), never as an
  equality of `elements`, and nothing about the hash builder (human decision EMD8, 2026-12-22).
  Extended to `HashMap` (human decision of 2026-12-09, transport cycle): no statement depends on the
  order of a `HashMap`'s `entries`, whose model order is insertion order where Rust's is
  unspecified. SC08 `directory_child` is stated over the model of `HashMap::get`, the value of the
  first entry whose key equals the URI, with no premise of distinct keys, as F03 `get_argument`: for
  a map with pairwise distinct keys, as every Rust map is, that is the value stored under the key,
  whatever the order; its companion SCC5 states the `None` cases with no order (human decision
  SCD11, 2026-12-24). PA01 `validate_param_header_annotations` and its companion PAC4 use only the
  membership test of the set `seen`, never the order of its elements (PAD18).
- **Notifier counter** (from human decision TRRD3 of 2026-12-14; narrowed by TRRD5, clarified by
  TRRD8; signed off with patch 25, TRRD9, and applied by the statements TRR01–TRR17, TRR07a, signed
  off on 2026-12-14, TRRD16). The field `calls` of `prim::Notifier` is
  ghost state: a statement may compare `calls` before and after one operation (the number of
  notifier calls that operation makes, e.g. `calls` of the result is `calls` of the argument plus
  one, or unchanged) and may say whether the field `notifier` of a `ToolRouter` is `none`; it may
  not state the absolute value of `calls` as a fact about the Rust value, except that `set_notifier`
  installs a notifier with `calls = 0`, a fact about the model (no call since the callback was
  installed), not a value the Rust router stores (TRRD5, TRRD8), and says nothing about what the
  callback does. The model keeps no callback: every notifier that `set_notifier` installs is
  `{ calls := 0 }`. A statement may not conclude that two notifiers created by different
  `set_notifier` calls (`prim::notifier`), or two `ToolRouter` values holding such notifiers, are
  equal or different (e.g. `set_notifier r f = set_notifier r g`), nor relate the `calls` of two
  different notifiers (e.g. of a router and its clone). Nor may a statement conclude that two values
  differ only because their `calls` differ (e.g. the result of `notify_if_visible` and its argument:
  upstream `notify_if_visible` takes `&self`, lines 552–558). It may state that an operation leaves
  the field `notifier` of its argument unchanged, that it adds one to its `calls` (the Rust field
  keeps the same `Arc`), and that `set_notifier` installs a notifier with `calls = 0`. The rule
  governs what a stated theorem concludes (in `Specs/` and `Proofs/`, corollaries and internal
  lemmas included), not what is derivable: the forbidden equation follows in one step from the
  permitted statement of `set_notifier` and still may not be stated. (Human decisions TRRD5, TRRD8.)
  `ExtModel.toolAttr` appears in conclusions only unopened (e.g. `list_all` returns the `toolAttr`
  of the visible routes, sorted by name); a fact about the `attr` of a specific route enters only as
  a premise on that route. The same holds for `ExtModel.promptAttr` of patch 26 (the constant:
  PRRD2, PRRD5; the rule: human decision PRRD11, 2026-12-16; `list_all` of `PromptRouter` returns
  the `promptAttr` of every route, sorted by name).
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
- **`urlParse`, `urlHost`, `urlHostStr`, `urlScheme`, `urlFragment`, `urlUsername`,
  `urlPassword`.** They appear in conclusions only unopened; a fact about them (such as the
  agreement of `host` and `host_str`, or the host of a given URL string) enters a statement only as
  an explicit premise true of `url 2.5.9` on the inputs it quantifies over. (Extended from the first
  three to all seven by human decision EMD7, 2026-12-22: `urlScheme` and `urlFragment` of patch 06,
  `urlUsername` and `urlPassword` of patch 28; url-2.5.9 `src/lib.rs` lines 1053–1060 and
  1086–1098, `src/parser.rs` lines 904–930.)
- **UTF-8 premise.** A statement may assume that a `Str` is valid UTF-8 (the Rust `&str` invariant)
  (i) only as the premise `ExtModel.IsUtf8 s.val` (`ExtModel.IsUtf8 l := ∃ t : String, l =
  ExtModel.utf8 t`, a definition in `formal/trusted/Rmcp/FunsExternal.lean`; no axiom asserts it,
  and it holds by definition of the `http` URI texts below), and (ii) only for (a) a `&str` argument
  of the function the statement is about, or a `&str` carried by an argument (such as the domain `d`
  of the argument `host : Host<&str>` of `AuthorizationManager::is_loopback_metadata_host`, `host =
  url.host.Host.Domain d`), or a `String` carried by an argument (such as an element of a
  `&[String]` argument; human decision TRD11 of 2026-12-10), and (b) the hosts that the opaque `url`
  functions return:
  `ExtModel.IsUtf8 d.val` for `ExtModel.urlHost u = some (url.host.Host.Domain d)` and
  `ExtModel.IsUtf8 h.val` for `ExtModel.urlHostStr u = some h`. No premise is needed for the scheme
  and host texts of the `http` URI functions: `ExtModel.uriSchemeStr` and `ExtModel.authorityHost`
  return `ExtModel.SliceString` values, whose `Str` (`SliceString.toStr`) is `ExtModel.utf8` of a
  Lean `String`, so `ExtModel.IsUtf8` holds of it by definition (human decision TRD8 of 2026-12-10).
  That a `Str` computed from such values is UTF-8 is proved, not assumed (`isUtf8_dropTrailingDots`,
  `isUtf8_map_asciiLowercase` in `Proofs.External.MetadataResolver`).
  Approved exception (spec owner, 2026-11-27): G04 `decode_header_value` assumes the conditional
  form `Defs.McpHeaders.sentinelInner? value.val = none → ExtModel.IsUtf8 value.val` (UTF-8 only on
  the non-sentinel path, where it is needed), which is weaker than `ExtModel.IsUtf8 value.val` and
  shown exact by `Theorems.mcp_headers.decode_header_value_fail_undef`.
  Approved exception (spec owner, 2026-12-08, decision HSS4): HS15 `into_tool_argument_error`
  assumes the conditional form `error.code = rmcp.model.ErrorCode.INVALID_PARAMS → Defs.utf8Bytes
  "failed to deserialize parameters:" <+: Defs.Handler.cowBytes error.message → ∀ b, error.message =
  .Borrowed b → ExtModel.IsUtf8 b.val` (UTF-8 only where the borrowed message is copied into the
  tool result, `handler/server/router/tool.rs` line 152), weaker than `ExtModel.IsUtf8` of every
  borrowed message and shown exact by `Theorems.tool.into_tool_argument_error_fail_utf8` (it and
  `Defs.Handler.cowBytes` in the `Proofs` library, `Defs.utf8Bytes` in `Defs`;
  `rmcp.model.ErrorCode.INVALID_PARAMS` is the translated constant of the `Rmcp` library); premise
  (M) of `specs/README.md`. SC05 `mime_type_of` (the whole path, a `&str` argument) and SC08
  `directory_child` with its companion SCC5 (every MIME text stored in the argument `files`, a
  `&'static str` carried by an argument) take the premise in form (a), not in a weaker conditional
  form, which would need an approved exception (human decision SCD12, 2026-12-24).
- `systemLookup` is only stored; no rule is needed.
- **The float rule** (decision XD3). No statement inspects, compares or constructs a value of `F64`
  or `F32` (the number fields of `NumberSchema` and `Annotations.priority`, and the `f32` fields of
  the sampling API, decision OD5); they are opaque
  carriers, and the translated targets only move them. A statement may say that a value containing
  them is moved unchanged (an equality of the whole stored value, e.g. a `PrimitiveSchemaDefinition`
  kept in a property map; decision XS2), never what the float fields hold. The same holds for
  `serde_json::Number.float` and `ExtModel.f64IntegralToI64` (patch 09): a statement about a float
  progress token or request id concludes only `(ExtModel.f64IntegralToI64 f).map
  NumberOrString.Number`; and for `ExtModel.f64JsonText` (patch 19), of which a statement uses
  only the 24-byte bound of its type (decision DD2a); PA09 `primitive_to_string` (patch 30, PAD18)
  states its result for a float only as `ExtModel.f64JsonText` of it, to which
  `ExtModel.jsonNumberText` passes the float unopened.
- **Serde outcomes** (decision YD1, patch 09; patch 17, decision ID3; reused by patch 20, decision
  RPD1). `ExtModel.decodeImplementation`, `ExtModel.decodeClientCapabilities`,
  `ExtModel.encodeImplementation`, `ExtModel.encodeClientCapabilities` and
  `ExtModel.decodeImplementationOwned` (the owned-`Value` decoder of patch 17) appear in conclusions
  only unopened (e.g. `client_info` returns `ExtModel.decodeImplementation v` for the stored `v`). A
  fact about them enters a statement only as an explicit premise, never as an axiom, and each such
  premise is true of the derived serde impls of rmcp at 7caec76 with serde_json 1.0.157 in the
  translated configuration on every Lean value it quantifies over that represents a Rust value (the
  premises may also range over Lean values with no Rust counterpart, e.g. a map with unsorted or
  duplicate keys or `negInt i` with `0 ≤ i`, only when the reviewer checks that all premises of the
  statement are jointly satisfiable by one choice of the five serde outcomes (with
  `f64IntegralToI64` arbitrary), every other definition fixed, that agrees with Rust on the
  representable values: `Ok x` as `some x`, `Err` as `none`, values compared through the `Value`
  mirror), backed by a test of the translated-configuration probe `trusted/evidence/meta-probe/`
  (run by `patched-tests.yml`; the patch-02 tests run with `arbitrary_precision`), absent stack
  overflow (see the stated exceptions). Allowed: laws in implication or universal form (the round
  trips `decodeImplementation (encodeImplementation x) = some x`, `decodeClientCapabilities
  (encodeClientCapabilities c) = some c`, and that an encoding is an object), the round trip
  `decodeImplementationOwned (encodeImplementation x) = some x` (decision ID3) stated only as a
  premise on the specific `Implementation` stored (the two `_of_decode_encode` compositions of patch
  17's targets and `server_info_set_server_info_of_decode_encode` of RP26 ∘ RP27), which holds for
  every Rust `Implementation` because the derived `Serialize`/`Deserialize` of `Implementation`,
  `Icon` and `IconTheme` round-trip through `serde_json::Value` and is backed by the patch-02 tests
  `i17_external_models` and `i17_discover_result_server_info` (and, for RP26 ∘ RP27,
  `rp20_server_info`), and domain facts about a statement's specific inputs backed by a Rust vector.
  Apart from the injectivity that these three round trips imply, no premise asserts injectivity of
  an encoder or relates decoders and encoders otherwise. Each premise is declared as a law or a
  domain fact in its docstring and in the Assumptions column of `specs/README.md`.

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
- Mathlib: its oleans are **prebuilt**, fetched by `lake exe cache get` (in CI only the modules
  the project and Aeneas import, with their imports; `TOOLCHAIN.md`, "What CI checks"), and not
  rebuilt from source.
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
(patch, model, `exclude`/`opaque` entry, accepted axiom) in this file (a patch in the
[registry](../trusted/patches/README.md#registry), with its summary here) and its summary in
[`specs/README.md`](../specs/README.md), "What you must trust", in the PR that adds or changes it.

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

> - **Tools:** Charon `0.1.343`, Aeneas `nightly-2026.12.24-e70d34e` and the Lean `v4.36.0` kernel
>   (since the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14, on GitHub CI on BAIF `main`
>   since the merge of BAIF PR #65 (`e1a7207`, 2026-12-30); until 2026-12-29 Charon `0.1.338` and
>   Aeneas `nightly-2026.12.08-0a8562f`, since the Aeneas upgrade of 2026-12-11, human decisions
>   AU5–AU8, on GitHub CI on BAIF `main` since the merge of BAIF PR #50 (`6135bab`, 2026-12-12);
>   until 2026-12-11 Charon `0.1.329` and Aeneas `nightly-2026.11.28-b434e6e`, since the Aeneas
>   upgrade of 2026-11-29, human decisions AU1–AU3; the upgrade of 2026-11-24 to
>   `nightly-2026.11.24-fb44cb4` was reviewed and re-signed by the spec owner 2026-11-24); the
>   prebuilt Aeneas Lean library (archive digest checked) and Mathlib oleans (not digest-checked).
> - **The translated configuration:** target `x86_64-unknown-linux-gnu`,
>   `--no-default-features --features request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,auth-enterprise-managed,skills-fs`
>   (`auth-enterprise-managed` since human decision EMD2, 2026-12-21, signed off with the
>   translation, EMD12; `skills-fs` since human decision SCD2, 2026-12-23, signed off with the
>   translation, SCD9), `overflow-checks=true` and `debug-assertions=true` (overflow panics), Rust
>   `nightly-2026-11-25` (until 2026-11-29 `nightly-2026-09-17`), the Charon settings in
>   `crates/rmcp/Cargo.toml`. Other targets, features or release builds without overflow checks
>   are not covered.
> - **Translation patches 01 and 03–30** (02 is test only and changes no translation; patch 24,
>   `Router`, reviewed and signed off on 2026-12-13, RTD4; patch 25, `ToolRouter`, reviewed and
>   signed off on 2026-12-14, TRRD9; patch 26, `PromptRouter`, reviewed and signed off on
>   2026-12-16, PRRD4; patch 27, the `Host` and `Origin` checks, reviewed and signed off on
>   2026-12-17, HVD6; its PH hunks for the protocol-header checks PH01–PH11, PHD3, PHD5, PHD7,
>   reviewed and signed off on 2026-12-19, PHD15; patch 28, the synchronous checks of
>   `transport/auth/enterprise.rs` EM01–EM04, human decisions EMD1–EMD5, reviewed and signed off on
>   2026-12-22, EMD12; patch 29, the synchronous helpers of `handler/server/skill_catalog.rs`
>   SC01–SC08, human decisions SCD1–SCD6, reviewed and signed off on 2026-12-24, SCD9; patch 30, the
>   x-mcp-header annotation checks of `transport/common/mcp_headers.rs` PA01–PA10, human decisions
>   PAD1–PAD12 of 2026-12-25 to 2026-12-28, signed off on 2026-12-28, PAD12; its statements
>   PA01–PA10 and PAC1–PAC5 signed off on 2026-12-28, PAD18): small rewrites on `7caec76`, all
>   reviewed and signed off; their equivalence with the unpatched code is tested, not proved (patch
>   01: regression tests and about 2.9M differential `open` calls; the others: the existing tests,
>   the patch-02 boundary tests (decisions AD5, GD3, XD8, QD2, LD2, UD1, BD2, PD1, JD1, FD1, ZD1,
>   ID1, OD1, DD1, RPD1, MHD1, HSD2, TRD1–TRD4, RTD2, TRRD3, PRRD3, HVD2, PHD4, EMD3, SCD4, PAD2),
>   differential tests and, for patch 09, the translated-configuration probe (YD6)). Patch 04 adds
>   one behavioural difference that the statements take as a premise (NFKC fits, above); patch 23
>   adds two, from one bound (premise (F) of TR12 and clause (1) of `AcceptFits` of TR13,
>   unreachable in practice; TRD12, above); the recursion of hunk S3 of patch 22 can overflow the
>   Rust stack on a very long supported-version list, where upstream uses constant stack, a stated
>   exception ((W), HSD5a, above), and so can the recursions of hunks C, H, V and O of patch 30 on
>   many entries, annotations, path keys or scanned items, where upstream's loops use one frame
>   (PAD3; above); hunk S3 of patch 16 and hunks S1 and S2 of patch 27 agree with
>   upstream only under the Rust-level iterator condition of Z09 (ZD5–ZD5c; HV07, HV09; a stated
>   exception, above). Per patch: the targets, the sign-off, what it changes, the tests that back it
>   and its linkage are in the [patch registry](../trusted/patches/README.md#registry) and ["What
>   each patch changes"](../trusted/patches/README.md#what-each-patch-changes). The patch-08 targets
>   are specified (109 statements X01–X75, signed off and proved 2026-11-28, decision XS6). Phase 2
>   uses no patch; this rests on `scripts/check-original-linkage.sh` (the committed translation,
>   generated from the patched copy, equals block for block the translation of unmodified `7caec76`
>   for the Phase 2 targets, and likewise for every other `ORIGINAL` target): passes locally and in
>   CI (S22; on `main` at the merge of BAIF PR #41, 2026-12-05; for EM02 and EM04 on BAIF `main` at
>   the merge of BAIF PR #61 (`a0e03db`, 2026-12-23)); likewise in CI on BAIF `main` for the 37
>   `ORIGINAL` targets of the second half of `model.rs` (BAIF PR #43, merge `704db6c`, 2026-12-05),
>   the 5 `ORIGINAL` targets of `model/annotated.rs` (AN01–AN05; BAIF PR #44, merge `12d9dc2`,
>   2026-12-06) and the 10 `ORIGINAL` targets of `handler/server` (HS03, HS06–HS14) with the
>   `patch-22` linkage of HS01, HS02, HS04, HS05 and HS15 (BAIF PR #46, merge `e9415e5`,
>   2026-12-08); the 18 `ORIGINAL` and 15 `patch-23` linkages of `transport/` (TR01–TR44,
>   translated, patch 23 signed off on 2026-12-10; 48 statements signed off and proved on
>   2026-12-10, TRD16) on GitHub CI on BAIF `main` at the merge of BAIF PR #48 (`ea6468a`,
>   2026-12-11), with Aeneas `nightly-2026.11.28-b434e6e`. With Aeneas `nightly-2026.12.08-0a8562f`
>   (AU5), the `Router` helpers RT01–RT03 (translation patch 24, the Lean build and guards of their
>   3 statements, the 4 `rt_*` tests, the `patch-24` linkages) and the `ToolRouter` targets
>   TRR01–TRR17, TRR07a (translation patch 25, the Lean build and guards of their 21 statements, the
>   21 `trr_*` tests, the `patch-25` linkages) ran on GitHub CI on BAIF `main` at the merges of BAIF
>   PR #52 (`3b2bddd`, 2026-12-13) and BAIF PR #55 (`2acda29`, 2026-12-15). The `PromptRouter`
>   targets PRR01–PRR12 (translation patch 26, their 15 statements, the 19 `prr_*` tests, 5
>   `ORIGINAL` and 7 `patch-26` linkages) ran on GitHub CI on BAIF `main` at the merge of BAIF PR
>   #57 (`56aa015`, 2026-12-16). The `Host` and `Origin` checks HV01–HV11 (translation patch 27,
>   their 25 statements and 2 laws, the 13 `hv_*` tests, 11 `patch-27` linkages) ran on GitHub CI on
>   BAIF `main` at the merge of BAIF PR #59 (`bb4681b`, 2026-12-18). The protocol-header checks
>   PH01–PH11 (the PH hunks of translation patch 27, their 22 statements, the 7 `ph_*` tests, 11
>   `patch-27` linkages) ran on GitHub CI on BAIF `main` at the merge of BAIF PR #60 (`9dd877f`,
>   2026-12-21). The enterprise-managed checks EM01–EM04 (translation patch 28, their 10 statements
>   and 1 law, the 7 `em_*` tests, 2 `ORIGINAL` and 2 `patch-28` linkages) ran on GitHub CI on BAIF
>   `main` at the merge of BAIF PR #61 (`a0e03db`, 2026-12-23). The skill-catalog helpers
>   SC01–SC08 (translation patch 29 and the feature `skills-fs`, their 13 statements, the 9 `sc_*`
>   tests, 8 `patch-29` linkages) ran on GitHub CI on BAIF `main` at the merge of BAIF PR #62
>   (`f11f4c8`, 2026-12-25). The x-mcp-header annotation checks PA01–PA10 (translation patch 30 and
>   the linkage-check changes, PAD3, PAD6; their 15 statements, the 13 `pa_*` tests, 10 `patch-30`
>   linkages) ran on GitHub CI on BAIF `main` at the merge of BAIF PR #63 (`420b895`, 2026-12-29);
>   the 111 controls of `scripts/linkage/controls.py`, which no workflow runs, passed locally.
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
>   and the abstract `InputRequest`; for `tool.rs` the `prim` constructor `object_value`,
>   `Arc::as_ref` and `Clone` of `serde_json::Map`; for `resource.rs` `From<&str> for String`; for
>   `content.rs` `String::new`; for `capabilities.rs` `Default` of `PhantomData`, `Option::{as_ref,
>   as_mut, get_or_insert_with}` and `BTreeMap::{new, contains_key}`; for the completion API of
>   `model.rs` the `prim` message `too_many_values_message`; for the subscription filter API of
>   `model.rs` `Option::{filter, is_none_or, flatten, clone, get_or_insert_default}`; for the
>   initialization and discovery API of `model.rs` the serde wrappers `implementation_from_value`,
>   through the new opaque owned-value decoder `decodeImplementationOwned`, and
>   `implementation_to_value`, through `encodeImplementation`; for the sampling API of `model.rs`
>   `Vec::retain` and the two `prim` error texts, the `Debug` form of the ids through the new opaque
>   predicate `nonAsciiDebugEscaped`; for the tool-call API of `model.rs` the exact compact JSON
>   text of `value_to_string`, with the float text `f64JsonText` opaque and bounded by 24 bytes,
>   `null_value`, and `serde_json::{from_value, from_str}` through the opaque decoders
>   `serdeJsonFromValue`, `serdeJsonFromStr`; for the request/notification parameter builders of
>   `model.rs` the two `prim` wrappers `request_id_to_value`, `request_id_from_value`, through the
>   `NumberOrString` codecs of patch 09, no new `opaque` constant; for the second half of `model.rs`
>   the exact `Option::get_or_insert` and the abstract `Extensions` over the new opaque carrier
>   `ExtensionsCarrier`; for `annotated.rs` the chrono structures and the opaque `nowSubmilliNanos`
>   and `rfc3339`; for the `handler/server` code of patch 22 the exact `Result::and_then`, the `Cow`
>   impls, the `str` pattern wrappers and the too-long message, the opaque invalid-characters
>   warning `toolNameInvalidCharsMessage` and error data `unsupportedProtocolVersionData`, and the
>   `tracing` events as `ok ()`; for the `transport/` code of patch 23 the `prim` wrappers (`str`
>   searches, splits and trims, byte slices, the `Accept` values), `String::from_utf8_lossy`,
>   `HashMap::insert`, `Duration`, the `http` types (`HeaderName`, `HeaderValue`, `HeaderMap::get`,
>   `StatusCode`, the response head), `bytes::Bytes`, and the opaque `Uri` parser, response bodies
>   and UUID random bits (the `Authority` parser, opaque then, is exact since HVD3, HVD6); for the
>   `ToolRouter` code of patch 25 the abstract `ToolRoute`, the ghost notifier counter, the
>   `HashMap`/`HashSet`/`Cow` functions and the stable `sort_by`; for the `PromptRouter` code of
>   patch 26 the abstract `PromptRoute`, `From<String> for Cow<str>` and the two `prim` functions;
>   for the `Host` and `Origin` checks of patch 27 the abstract `CancellationToken` and
>   `SharedSessionStore`, the opaque `newCancellationToken`, `Result::inspect_err`, `Vec::clear`,
>   the `http` constants, conversions and `Builder::header` (but for `MaxSizeReached`), and the
>   seven `tracing` events as `ok ()`; for the protocol-header checks of patch 27, PHD2, PHD15,
>   `Arc::clone`, `ALLOW`, `METHOD_NOT_ALLOWED`, the PH `prim` functions and their event as `ok ()`;
>   for the enterprise-managed checks of patch 28 (EMD4, EMD12) `PartialEq<[U; N]>` for `&[T]`,
>   `Vec::as_slice`, `HashSet::len`, `Url::{username, password}` and the three `prim` functions;
>   for the skill-catalog helpers of patch 29 (SCD4, SCD6, SCD9) the nine `prim` functions; for the
>   x-mcp-header annotation checks of patch 30 (PAD2, PAD12) four `Value` accessors,
>   `Map::{contains_key, iter, values}`, the `next` of `map::Iter` and `map::Values` and the nine
>   `prim` functions):
>   definitions, structures and 62 `opaque` constants (patch 04 adds SHA-256, NFKC and the Unicode
>   General_Category, whose laws enter statements only as premises; patches 05 and 06 the abstract
>   `url::Url` and its accessors, the DNS lookup, the proxy settings and the issuer-URL rewrite;
>   patch 10 the carrier `InputRequestCarrier`; patch 17 the owned-value decoder
>   `decodeImplementationOwned`; patch 18 the predicate `nonAsciiDebugEscaped`; patch 19
>   `f64JsonText`, `serdeJsonFromValue`, `serdeJsonFromStr`; the second half of `model.rs` the
>   carrier `ExtensionsCarrier`; `annotated.rs` `nowSubmilliNanos` and `rfc3339`; patch 22
>   `toolNameInvalidCharsMessage` and `unsupportedProtocolVersionData`; patch 23 the URI parser, the
>   response bodies, the UUID random bits and three carriers; patch 25 the carrier
>   `ToolRouteCarrier` and the projection `toolAttr`; patch 26 the carrier `PromptRouteCarrier` and
>   the projection `promptAttr`; patch 27 the carriers `CancellationTokenCarrier` and
>   `SharedSessionStoreCarrier` and the value `newCancellationToken`, and, signed off with the PH
>   hunks, the stored `_meta` `extensionsRequestMeta`, the error body `jsonRpcErrorBody`,
>   `toolsCallName` and `standardHeadersOutcome`; patch 28 (EMD4, EMD12) `urlUsername` and
>   `urlPassword`; list in "External models" above), no trusted axiom (`axioms.lock` is empty). They
>   do not appear in `#print axioms`; their fidelity rests on review and their cited sources. Stated
>   exceptions (`formal/trusted/Rmcp/FunsExternal.lean`, module docstring, "Memory" and "Size
>   convention"): the models make no claim about inputs of `2^61` bytes or more, which cannot exist
>   on `x86_64` (address space at most `2^57` bytes); in particular HMAC's bit-length counter
>   overflow (a message of at least `2^61 − 64` bytes or a key of at least `2^61` bytes, equally
>   impossible) and a `Vec` above `isize::MAX` bytes are not modelled; allocation failure is not
>   modelled. For such inputs a statement may promise a result where Rust panics. The models also
>   state representation choices that change no result of the targets (`Arc` equality checks pointer
>   equality first; `Ipv6Addr` as eight segments; `MaybeUninit` partial initialisation; non-UTF-8
>   `Str` bytes; `HashMap::get` and `insert` assume `Hash`/`Eq` agree; for `serde_json` (patches
>   09–11, `resource.rs`, `content.rs`, `prompt.rs`, `mrtr.rs`, `capabilities.rs`, the subscription
>   filter API, the initialization and discovery API, the tool-call API and the request/notification
>   parameter builders): `to_value` of `Implementation`/`ClientCapabilities` assumed `Ok`,
>   `Map::get` a first-match lookup); other stated exceptions can change a result, among them the
>   clock (one opaque reading), stack overflow on deeply nested `serde_json` values and in the
>   recursions of patch 22 (HSD5a) and patch 30 (PAD3), the invalid-characters warning of
>   `validate_tool_name` (one text per name), the `RandomState::new` panics (exception (N) of
>   `specs/README.md` for `HashMap::new` and `invalid_chars_message`; the "`HashSet` random source"
>   of K13/K16 for `HashSet::with_capacity`) and a panicking caller `Drop` (P) or `Deserialize`
>   impl: complete list in ["Stated exceptions of the external
>   models"](#stated-exceptions-of-the-external-models).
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
>   Extended to `Annotations::with_timestamp_now` (AN04; AND4, AND7–AND7c): the same reading with
>   its sub-millisecond part `ExtModel.nowSubmilliNanos`; besides the statements above, only the
>   AN04 spec theorem and restatement and the step lemma `Utc.now_spec` may name
>   `with_timestamp_now`, `Utc::now`, `nowMs`, `nowSubmilliNanos` or the `Defs` definition of the
>   `Utc::now` value (which of these names only `nowMs` and `nowSubmilliNanos`), each only with the
>   conclusion stated in "Review rules"; no statement has a premise or conclusion about the
>   reading's value or relates two of its calls; no law of the opaque `ExtModel.rfc3339`, and AN03
>   concludes only that its result is `self` with `last_modified := some (rfc3339 …)`.
> - **No native-code assumption** since the Aeneas upgrade of 2026-11-24:
>   [`formal/trusted/native-axioms.lock`](../trusted/native-axioms.lock) is empty, because the
>   `toStr` of `nightly-2026.11.24-fb44cb4` (and of `nightly-2026.11.28-b434e6e`,
>   `nightly-2026.12.08-0a8562f` and the pinned `nightly-2026.12.24-e70d34e`) checks the length of a
>   string literal in the kernel. Until then 35 were locked: the side conditions of the Aeneas
>   `toStr` of string literals, decided by compiled code (5 for Phase 1, one of which R07, R08 and
>   the R08 corollary also reached; 30 for the method names and `"http"`/`"https"` of T05–T08 and
>   C05).
> - **The translation pin** [`formal/trusted/translation-pins.txt`](../trusted/translation-pins.txt)
>   (S21): the sha256 of the generated `Funs.lean` and the lines where `lean-guard.sh sources`
>   excuses a metaprogramming word (the literal `"initialize"` of T06 and of the `VALUE` of
>   `InitializeResultMethod` that MH32 reaches, and, signed off with the PH hunks (PHD4, PHD15), the
>   message literal "multiple Mcp-Method header values supplied; initialize requires exactly one" of
>   the `initialize` branch of PH11); a trusted file.
> - **The statements themselves** (`../specs/`, `../proofs/Proofs/Internal/`) and the
>   definitions they use (`../specs/Defs/`, `../proofs/Proofs/Defs/`). `Specs` imports `Proofs`, so
>   a reviewer also checks `proofs/` for instances or notation that change a statement's meaning.
>
> Details: the sections above.
