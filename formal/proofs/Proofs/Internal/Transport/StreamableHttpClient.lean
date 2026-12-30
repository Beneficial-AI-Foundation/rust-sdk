/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Proofs.Transport.TransportClient

@[expose] public section

/-!
# Internal spec file for `crates/rmcp/src/transport/streamable_http_client.rs` (TR38, TR43)

Guarantees about crate-internal and private functions, kept out of `formal/specs/`, which holds
only the public API (human decision 2026-11-24): TR43 `negotiate_version_headers` (private, line
118) and TR38 `json_rpc_body_preview` (`pub(crate)`, line 275) with its failure companion
`json_rpc_body_preview_fail`, both `ORIGINAL`. Definitions used: `Defs.TransportClient`
(`formal/proofs/Proofs/Defs/TransportClient.lean`), `Defs.HttpHeader`
(`formal/proofs/Proofs/Defs/HttpHeader.lean`), `Defs.Meta.versionBytes`, `Defs.Meta.VersionFits`.
The untranslated items of this file are listed in
`formal/specs/Specs/Transport/StreamableHttpClient.lean`. Index of all guarantees:
`formal/specs/README.md`.

| ID | Function | Guarantee | Assumptions |
|---|---|---|---|
| TR43 | `negotiate_version_headers` | Not an initialization response: the default version and the headers unchanged; else the server's version `pv`, unchecked, and, if its text is a valid header value, the headers with `mcp-protocol-version` set to it, else unchanged (TRSR-B7); entries up to order, `hash_builder` and allocator those of `base` (TRD13). `ORIGINAL`. | fits, (K) |
| TR38 | `json_rpc_body_preview` | `Borrowed("<empty>")` for an empty body, else `Owned` of the lossy text cut to its longest whole-char prefix of at most 256 bytes (`bodyPreview`; TRSR-B5, TRSR-B6). `ORIGINAL`. | (F) |
| TR38 | `…` (`_fail`) | A lossy text over `isize::MAX` bytes: `panic` (the model's bound). | not (F) |

Each row says that the call does not panic and that its result satisfies the guarantee; a `_fail`
row states the outcome when the premise fails. Assumptions: **(F)** the lossy text of a non-UTF-8
body fits in `isize::MAX` bytes; **fits** the server's version text fits a slice
(`Defs.Meta.VersionFits`); **(K)** the keys of `base` are pairwise distinct (the documented
invariant hypothesis of a Rust `HashMap`, which the model's entry list does not carry).

Classification (TRD20): TRSR-B5, TRSR-B6 and TRSR-B7 (which TR43's docstring calls "unclassified")
and TRSR-A5 are recorded behaviours, not bugs (`formal/docs/FINDINGS.md`); the theorem docstrings
were not changed for the classification (apart from the TRD21 rewordings stated below).

Translated configuration (the proofs hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan Section 15,
human decision H1), `overflow-checks=true`, `debug-assertions=true`; Charon 0.1.343, Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas `nightly-2026.12.08-0a8562f`;
until 2026-12-11 Charon 0.1.329, Aeneas `nightly-2026.11.28-b434e6e`).

Each statement was signed off by the spec owner (Hoang Le Truong) on 2026-12-10 (TRD16); the
definitions it names were accepted (TRD17). The statements are byte-identical to the signed-off
drafts (checked mechanically, comments stripped and whitespace normalised). The theorem docstrings
are identical to the signed-off ones except the rewordings forced by the token ban of
`scripts/lean-guard.sh`, accepted by the spec owner (TRD21): in TR43 the bare MCP method name, a
banned token, became "initialization request" or "initialization response" (four places). Each
statement is restated as a theorem `Theorems.<module>.<function>` (`_spec` dropped; `_fail` and
`_eq` companions keep their names), proved by the spec theorem in
`formal/proofs/Proofs/Transport/TransportClient.lean` and followed by the assumptions its proof
depends on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace
of the function (`theorem _root_.Theorems.…`), so that the statement text is unchanged, and appear
in Rust source order (TRD23).
-/

open Aeneas Aeneas.Std Result

namespace rmcp.transport.streamable_http_client

/-- **Spec theorem for `negotiate_version_headers`** (TR43, internal)

For a message that is not a `Response` with an `InitializeResult`: the default version
(`ProtocolVersion::default()`, `LATEST`, line 122) and the headers unchanged (lines 124–125,
133). For an initialization response with version `pv`: the version `pv` (line 127), and, if its
text is a valid header value (`HeaderValue::from_str`, every byte
`Defs.HttpHeader.isValidHeaderByte`), the headers with the `mcp-protocol-version` entry
(`Defs.HttpHeader.protocolVersionKey`) set to that text, replacing an existing one, with the
`hash_builder` and the allocator of `base` (`HashMap::insert` changes neither), else the headers
unchanged (lines 129–131; TRSR-B7) (`streamable_http_client.rs` lines 118–134). The entries are
given up to their order only (`List.Perm`; the `HashMap` order rule); the `hash_builder` is stated
only as equal to that of the argument `base`, never as a value (the `randomState` rule; human
decision TRD13).

Recorded behaviour TRSR-B7, cross-reference (found by reading untranslated code, unclassified; see
TRSR-A5 at TR01): a user-set custom `MCP-Protocol-Version` header passes `validate_custom_header`
and is sent unchanged on the initialization requests posted with the custom headers (startup, lines
1231–1240; fallback, 1620–1652; re-initialization after a 404, 1398–1405 and 1145); a later
initialization request from the handler gets the header of `request_version_headers` (lines
1704–1709, 79–90). After an initialization response the client passes its custom headers as `base`
here (lines 1158, 1291, 1679–1682); the entry is replaced only when the server's version text is a
valid header value (lines 129–131), otherwise the user's value is kept until a request whose
`_meta` carries a version with a valid header text replaces it (lines 79–90, 1698–1718). The
non-legacy startup uses `request_version_headers` instead (lines 1239–1248, 1290–1294).

Premises: the version text fits a slice (`Defs.Meta.VersionFits`, the bound of
the model of `ProtocolVersion::as_str`), and the documented invariant hypothesis `h_keys`: the
keys of `base` are pairwise distinct (the invariant of a Rust `HashMap`, which the model's entry
list does not carry; the model's `insert` replaces the first equal key only). Internal
(private; its caller, the client worker, is not translated). -/
theorem
    _root_.Theorems.streamable_http_client.negotiate_version_headers
    (init_response : rmcp.model.JsonRpcMessage rmcp.model.ServerRequest rmcp.model.ServerResult
      rmcp.model.ServerNotification)
    (base : std.collections.hash.map.HashMap http.header.name.HeaderName
      http.header.value.HeaderValue std.hash.random.RandomState alloc.alloc.Global)
    (h_fits : ∀ pv, Defs.TransportClient.initializeVersion? init_response = some pv →
      Defs.Meta.VersionFits pv)
    (h_keys : (base.entries.map (fun e => e.1.text.val)).Nodup) :
    negotiate_version_headers init_response base ⦃ (result : rmcp.model.ProtocolVersion ×
        std.collections.hash.map.HashMap http.header.name.HeaderName
          http.header.value.HeaderValue std.hash.random.RandomState alloc.alloc.Global) =>
      match Defs.TransportClient.initializeVersion? init_response with
      | none => result.1 = rmcp.model.ProtocolVersion.LATEST ∧ result.2 = base
      | some pv =>
        result.1 = pv ∧
        if (Defs.Meta.versionBytes pv).all Defs.HttpHeader.isValidHeaderByte then
          result.2.hash_builder = base.hash_builder ∧ result.2.alloc = base.alloc ∧
          ∃ (key : http.header.name.HeaderName) (value : http.header.value.HeaderValue),
            key.text.val = Defs.HttpHeader.protocolVersionKey ∧
            value.inner.data.val = Defs.Meta.versionBytes pv ∧ value.sensitive = false ∧
            result.2.entries.Perm
              (base.entries.filter (fun e =>
                  decide (e.1.text.val ≠ Defs.HttpHeader.protocolVersionKey)) ++
                [(key, value)])
        else result.2 = base ⦄ :=
  rmcp.transport.streamable_http_client.negotiate_version_headers_spec
    init_response base h_fits h_keys

/--
info: 'Theorems.streamable_http_client.negotiate_version_headers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.streamable_http_client.negotiate_version_headers

/-- **Spec theorem for `json_rpc_body_preview`** (TR38, internal)

`Borrowed("<empty>")` for an empty body (lines 276–278); otherwise `Owned` of
`Defs.TransportClient.bodyPreview body`: the `String::from_utf8_lossy` text (line 279), whole if it
has at most 256 bytes (lines 280–282), else cut to its longest prefix of whole chars with at most
256 bytes (lines 283–287) (`streamable_http_client.rs` lines 272, 275–288; TRSR-B6). An empty
body and a body of the seven bytes `<empty>` give the same preview text (`Borrowed` and `Owned`
of `<empty>`, TRSR-B5). Premise: for a
body that is not UTF-8, the lossy text has at most `isize::MAX` bytes (`ExtModel.maxStringBytes`),
the final-size bound that the model of `from_utf8_lossy` checks (`ExtModel.growString`);
`json_rpc_body_preview_fail` shows it exact for the model. It is not a bound under which Rust never
panics: `from_utf8_lossy` (`alloc/src/string.rs` lines 632–658) starts from
`String::with_capacity(v.len())` (line 646) and grows by doubling, so a body of `2^62` bytes `a`
followed by `0xFF` makes the push of U+FFFD request a capacity of `2^63 + 2` bytes and panic,
although the lossy text has only `2^62 + 3` bytes. Such panics depend on the capacity history and
fall under the stated exception of the memory convention (`trusted/Rmcp/FunsExternal.lean`, module
docstring, lines 95–103: `ok` means "returns, or panics for memory reasons"). Internal
(`pub(crate)`, line 275; its callers in the client transport are not translated). -/
theorem _root_.Theorems.streamable_http_client.json_rpc_body_preview (body : Slice U8)
    (h_size : ExtModel.strOfBytes? body.val = none →
      (Defs.TransportClient.lossyText body.val).utf8ByteSize ≤ ExtModel.maxStringBytes) :
    json_rpc_body_preview body ⦃ (result : alloc.borrow.Cow Str String) =>
      match result with
      | .Borrowed b => body.val = [] ∧ b.val = Defs.utf8Bytes "<empty>"
      | .Owned s => body.val ≠ [] ∧ s = Defs.TransportClient.bodyPreview body.val ⦄ :=
  rmcp.transport.streamable_http_client.json_rpc_body_preview_spec body h_size

/--
info: 'Theorems.streamable_http_client.json_rpc_body_preview' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.streamable_http_client.json_rpc_body_preview

/-- **Failure companion of `json_rpc_body_preview`** (TR38): a body that is not UTF-8 and whose
lossy text has more than `isize::MAX` bytes makes `from_utf8_lossy` panic (capacity overflow of
the `String` it builds, `alloc/src/string.rs` lines 632–658; `ExtModel.growString`). A witnessing
input: `2^62` bytes `0xFF` (one U+FFFD of 3 bytes each, so `3 · 2^62` bytes of lossy text), a Lean
`Slice` only. -/
theorem _root_.Theorems.streamable_http_client.json_rpc_body_preview_fail (body : Slice U8)
    (h_invalid : ExtModel.strOfBytes? body.val = none)
    (h_size : ExtModel.maxStringBytes < (Defs.TransportClient.lossyText body.val).utf8ByteSize) :
    json_rpc_body_preview body = fail .panic :=
  rmcp.transport.streamable_http_client.json_rpc_body_preview_fail body h_invalid h_size

/--
info: 'Theorems.streamable_http_client.json_rpc_body_preview_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.streamable_http_client.json_rpc_body_preview_fail

end rmcp.transport.streamable_http_client
