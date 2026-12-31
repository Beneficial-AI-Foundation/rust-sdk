#!/usr/bin/env bash
# Translate the verification targets of rmcp (Phase 1 request-state, Phase 2 protocol,
# transport and SSRF foundations) to Lean with the pinned Charon and Aeneas (plan Section 9,
# "Charon settings", and Section 15), into formal/translation/.
#
# What is translated is set in [package.metadata.charon] of crates/rmcp/Cargo.toml,
# which the pinned Charon reads itself; this script fixes only the configuration.
# It fails on:
#   - an environment variable that changes how cargo or rustc build the crate (RUSTFLAGS,
#     RUSTC*, RUSTDOC*, CARGO_* other than a short allowlist, RUSTUP_* other than
#     RUSTUP_TOOLCHAIN and RUSTUP_HOME, CHARON_*, AENEAS_*), see check_environment below;
#   - a selected toolchain whose `rustc -vV` is not the pinned nightly (RUSTC_VV_PINNED),
#     or a Charon whose toolchain-version is not the bundle's channel; see
#     check_environment below,
#   - a cargo configuration file (.cargo/config or .cargo/config.toml) in the work copy or in
#     any ancestor directory of it; cargo runs with an isolated CARGO_HOME that has no
#     configuration file (only the registry and git caches of the real one, by symlink),
#   - [profile], [patch], [replace] or cargo-features in the workspace or rmcp manifest,
#   - a build script of rmcp other than the pinned crates/rmcp/build.rs, or one that emits
#     anything (its output file must be empty),
#   - a scratch source (RMCP_SOURCE_ROOT) combined with an output directory inside the
#     repository, or an output directory that contains the repository (both canonicalised),
#   - a work directory (RMCP_LLBC_DIR) that is /, $HOME, the repository or contains one of
#     them, contains or lies inside the source (except <source>/.llbc), or exists, is not
#     empty and has no marker file .rmcp-llbc-dir from an earlier run (the repository's own
#     .llbc excepted); see scripts/llbc-dir-guard.sh,
#   - a pinned crate (PINNED_DEPS) whose version on rmcp's own edges, in the translated
#     configuration, differs from its pin (since S21; see the check below) (Cargo.lock is
#     git-ignored and never copied into .llbc/work/, so the dependencies are resolved
#     afresh on every run and this is what catches drift; plan Section 4), or any
#     dependency of rmcp in the translated configuration that does not come from the
#     crates.io registry (a path, git or other-registry source, e.g. through [patch]),
#   - a nonzero Charon exit, or an LLBC file flagged with errors,
#   - [package.metadata.charon] with a key other than start_from, hide_marker_traits,
#     exclude, opaque, or with an empty or missing start_from/exclude/opaque list,
#   - an LLBC whose preset is not Aeneas, without overflow checks, or for a target other than
#     TARGET_TRIPLE (Charon >= 0.1.324 no longer records its options in the LLBC; the lists of
#     [package.metadata.charon] are checked on the translation instead, below),
#   - a translated item (translation.json) that matches an exclude pattern, a function, type or
#     global that matches an opaque pattern but has a body, a local (rmcp) item without a body that
#     matches no opaque pattern, a start_from pattern that matches no translated item, or a
#     `Type::method` start_from pattern naming other than exactly one local function (or the
#     functions of its TYPE_MULTI entry) or also matching an item by its own path (the logged count
#     is a consistency check; these per-pattern checks are what enforce it), or an impl pattern
#     `{impl Trait for Type}::method` naming other than exactly one local function (decision QD2)
#     or, for an IMPL_MULTI pattern `{impl Trait for _}::method` (B30, decision BD2) or
#     `{impl Trait for Type}::method` (V01-V10 of mrtr.rs), other than exactly its listed local
#     functions (widening options cannot be set: the metadata keys are restricted as
#     above, the command line is fixed here and CHARON_* variables are refused),
#   - a nonzero Aeneas exit,
#   - a target missing from Funs.lean, a Phase 2 `_` glob matching other than exactly one
#     definition, or any `sorry` in the generated files.
# formal/translation/ is replaced only when every check passes.
#
# Usage:
#   scripts/aeneas-translate.sh            full run: patch, check, translate, check, install
#   scripts/aeneas-translate.sh --check D  only the output checks on an existing output
#                                          directory D (containing Rmcp/Funs.lean)
#   scripts/aeneas-translate.sh --check-deps
#                                          dependency checks only: the environment and
#                                          pinned-rustc checks, apply-patches.sh, the cargo
#                                          configuration and manifest refusals, the crates.io
#                                          source and PINNED_DEPS checks and the build.rs
#                                          digest, exactly as in a full run (same code); then
#                                          it stops before Charon, leaving the checked
#                                          resolution in <work>/Cargo.lock and the isolated
#                                          CARGO_HOME in <llbc>/cargo-home. It needs no Aeneas
#                                          bundle (the toolchain is RUSTUP_TOOLCHAIN, which
#                                          must be unset or the pinned nightly) and writes no
#                                          translation. patched-tests.yml runs it, then
#                                          `cargo test --locked` on that Cargo.lock.
# Every cargo call after the dependency check (cargo metadata, and cargo build through
# Charon) gets --locked, so the translation uses exactly the resolution that was checked.
# The overflow mode is fixed explicitly: every cargo call gets
#   --config profile.dev.overflow-checks=true --config profile.dev.debug-assertions=true
# (command-line --config has the highest precedence in cargo). Aeneas models overflow as
# failure, which is the meaning of the checked arithmetic of this mode.
#
# Environment (default to the repository; used for scratch runs):
#   RMCP_SOURCE_ROOT        workspace to translate (passed to apply-patches.sh)
#   RMCP_TARGET_SET         all (default) or phase2 (scripts/check-original-linkage.sh)
#   RMCP_NO_PATCHES         1: no translation patch applied (passed to apply-patches.sh)
#   RMCP_LLBC_DIR           work directory (default: <repo>/.llbc)
#   RMCP_TRANSLATION_DEST   output directory (default: <repo>/formal/translation);
#                           required when RMCP_SOURCE_ROOT is not the repository
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LLBC="${RMCP_LLBC_DIR:-$ROOT/.llbc}"
DEST="${RMCP_TRANSLATION_DEST:-$ROOT/formal/translation}"
WORK="$LLBC/work"
CRATE_DIR="$WORK/crates/rmcp"

# The translated configuration. The proofs hold only for it (plan Section 1).
TARGET_TRIPLE="x86_64-unknown-linux-gnu"
# Fixed profile settings, passed to every cargo call (also through Charon).
CONFIG_ARGS=(--config 'profile.dev.overflow-checks=true' --config 'profile.dev.debug-assertions=true')
# Phase 2 widened the feature list (plan Section 15, human decision H1); the Phase 1 output is
# byte-identical under it. auth-enterprise-managed added by human decision EMD2 (2026-12-21; the
# EM targets of transport/auth/enterprise.rs): no new crate, the translation of every earlier
# target unchanged. skills-fs added by human decision SCD2 (2026-12-23, in review; the SC targets
# of handler/server/skill_catalog.rs, which the feature compiles): 16 new crates in the build, none
# of them translated, and the earlier translation byte-identical up to the position of five items
# in Funs.lean.
FEATURES="request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,auth-enterprise-managed,skills-fs"
FEATURE_ARGS=(--target "$TARGET_TRIPLE" --no-default-features --features "$FEATURES")
CARGO_ARGS=("${CONFIG_ARGS[@]}" "${FEATURE_ARGS[@]}" --lib)

# crates/rmcp/build.rs (installs git hooks; prints no cargo: directive, so it adds no cfg,
# flag or environment variable to the build; in .llbc/work/ there is no .git, so it does
# nothing). Any change to it must be reviewed and this digest updated.
BUILD_RS_SHA256="31b905abf91292bab290271e993e347e06a1944e6305f742f69dbd01e6b89349"

# Dependency versions the external models of plan Section 4 rely on: hmac, sha2, base64
# resolved at S03; digest, zeroize, chrono, serde_json added at S08-S09, whose models cite their
# sources (formal/trusted/evidence/README.md); serde_core added with translation patch 03
# (2026-11-24: opaque crate whose trait declarations, e.g. DeserializeOwned, are translated).
PINNED_DEPS=(
  "hmac 0.13.0"
  "sha2 0.11.3"
  "base64 0.23.1"
  "digest 0.11.3"
  "zeroize 1.9.2"
  # chrono 0.4.46 (decision CP1, 2026-12-11): the formatter rounds an offset to at most 23:59.
  "chrono 0.4.46"
  "serde_json 1.0.158"
  # serde_core 1.0.230 also fixes serde_derive (its cfg(any()) dependency =1.0.230) and, with
  # serde_json 1.0.158 (cfg(any()) serde ^1.0.220), serde: every serde from 1.0.220 requires
  # serde_core of its own version; re-check on a bump (decision SP1).
  "serde_core 1.0.230"
  # Tool-call targets D01-D11 (translation patch 19, human decision DD2a): the bound of
  # ExtModel.f64JsonText cites zmij's float formatting (Buffer::format_finite, BUFFER_SIZE 24),
  # which serde_json 1.0.158 calls for every finite f64.
  "zmij 1.0.23"
  # Skills targets K01-K20 (translation patch 04): the models of prim::{percent_encode_controls,
  # percent_decode_utf8, nfkc} and of get_general_category cite these crates; the enum
  # GeneralCategory is translated from unicode-general-category's source.
  "percent-encoding 2.3.2"
  "unicode-normalization 0.1.26"
  "unicode-general-category 1.1.0"
  # metadata_resolver.rs targets N01-N11 (translation patch 05): the enums url::host::Host and
  # url::parser::ParseError are translated from url's source; the models of Url::{parse, host,
  # host_str} cite this crate.
  "url 2.5.9"
  # handler/server targets HS01-HS15 (translation patch 22): the models of the tracing events of
  # prim::{warn_no_initialize_version, debug_fallback, issue_tool_name_warning} cite the event
  # macros of this crate.
  "tracing 0.1.45"
  # transport targets TR01-TR44 (translation patch 23, human decisions of 2026-12-08): the models
  # of HeaderName, HeaderValue, HeaderMap, StatusCode, the response Builder and the Uri/Authority
  # signatures cite http; the Bytes type and the text bodies of TR14 cite bytes and
  # http-body-util; the model of session_id cites Uuid::new_v4 and its Display in uuid; the
  # opaque body models (ExtModel.textBody and the BoxBody type, hunks V1 and V3) cite the Body
  # trait, its poll_frame and Frame in http-body, the reason the bodies are opaque (human
  # decision 2026-12-09).
  "http 1.6.0"
  "bytes 1.12.2"
  "http-body 1.1.0"
  "http-body-util 0.1.5"
  "uuid 1.26.1"
  # Host and Origin checks HV01-HV11 (translation patch 27, human decision HVD2): the opaque type
  # CancellationToken and the constant ExtModel.newCancellationToken cite this crate.
  "tokio-util 0.7.20"
)

# Lean names of the targets (plan Section 2): each needs a `def` in Funs.lean.
TARGETS=(
  model.request_state_wire.b64_len                          # W01
  model.request_state_wire.key_length_ok                    # W02
  model.request_state_wire.check_kid_len                    # W03
  model.request_state_wire.bytes_eq                         # W04
  model.request_state_wire.next_dot                         # W05
  model.request_state_wire.component_count                  # W06
  model.request_state_wire.version_of                       # W07
  model.request_state_wire.parse_rs1                        # W08
  model.request_state_wire.parse_rs2                        # W09
  model.request_state_wire.transcript_v1                    # W10
  model.request_state_wire.transcript_v2                    # W11
  model.request_state_wire.decode_expiry                    # W12
  model.request_state_wire.is_expired                       # W13
  model.request_state_wire.open_frame                       # W14
  model.request_state_wire.frame                            # W15
  model.request_state.RequestStateCodec.open_authenticated_body  # E01
  model.request_state.RequestStateCodec.b64_len             # E02
  model.request_state.RequestStateCodec.validate_key_length # E03
  model.request_state.RequestStateCodec.validate_config_kid # E04
  model.request_state.RequestStateCodec.seal_rs1            # E07
  model.request_state.RequestStateCodec.seal_rs2            # E08
  model.request_state.RequestStateCodec.open_rs1_at         # E09
  model.request_state.RequestStateCodec.rs1_fallbacks_verify  # E09a
  model.request_state.RequestStateCodec.open_rs2_at         # E10
  model.request_state.RequestStateCodec.open_at             # E11
  # Phase 2 (plan Section 16): existing upstream functions, unmodified.
  model.JsonRpcMessage.into_request                         # M01
  model.JsonRpcMessage.into_response                        # M02
  model.JsonRpcMessage.into_notification                    # M03
  model.JsonRpcMessage.into_error                           # M04
  model.JsonRpcMessage.into_result                          # M05
  model.NumberOrString.numeric_string_value                 # M06
  model.NumberOrString.matches_response_id                  # M07
  model.task.TaskStatus.is_terminal                         # M08
  model.SamplingContent.into_vec                            # M09
  model.SamplingContent.is_empty                            # M10
  model.SamplingContent.len                                 # M11
  model.SamplingContent.first                               # M12
  model.Reference.as_prompt_name                            # M13
  model.Reference.as_resource_uri                           # M14
  transport.common.client_side_sse.SseEventSizeLimiter.check_limit  # T01
  transport.common.client_side_sse.SseEventSizeLimiter.finish_line  # T02
  transport.common.client_side_sse.SseEventSizeLimiter.observe      # T03
  transport.async_rw.without_carriage_return                # T04
  transport.async_rw.is_standard_notification               # T05
  transport.async_rw.is_standard_method                     # T06
  transport.streamable_http_server.tower.default_port       # T07
  transport.streamable_http_server.tower.AllowedPort.matches  # T08
  transport.auth.AuthorizationManager.embedded_ipv4         # A01
  transport.auth.AuthorizationManager.is_disallowed_metadata_ipv4  # A02
  transport.auth.AuthorizationManager.is_disallowed_metadata_ipv6  # A03
  # Skills (SEP-2640), translation patch 04.
  model.skill.Resource.is_directory                         # K01
  model.skill.SkillsCapability.new                          # K02
  model.skill.SkillsCapability.with_directory_read          # K03
  model.skill.SkillResource.new                             # K04
  model.skill.SkillResource.from_bytes                      # K05
  model.skill.SkillResource.verify                          # K06
  model.skill.sha256_digest                                 # K07
  model.skill.SkillFrontmatter.new                          # K08
  model.skill.SkillFrontmatter.with_field                   # K09
  model.skill.Skill.new                                     # K10
  model.skill.Skill.with_meta                               # K11
  model.skill.Skill.name                                    # K12
  model.skill.Skill.validate                                # K13
  model.skill.is_valid_skill_name                           # K13 (private helper)
  model.skill.manifest_resource_key                         # K13 (private helper)
  model.skill.normalize_percent_encoding                    # K13 (private helper)
  model.skill.skill_name_from_uri                           # K14
  model.skill.is_sha256_digest                              # K15
  model.skill.validate_skills                               # K16
  model.skill.GetSkillResult.new                            # K17
  model.skill.GetSkillResult.with_ttl_ms                    # K18
  model.skill.GetSkillResult.with_cache_scope               # K19
  model.skill.GetSkillResult.with_meta                      # K20
  # metadata_resolver.rs (OAuth metadata address policy), translation patch 05.
  transport.auth.metadata_resolver.AddressClass.of          # N01
  transport.auth.metadata_resolver.MetadataAddressResolver.new  # N03 (patch 05)
  transport.auth.metadata_resolver.MetadataAddressResolver.with_base_url  # N04 (patch 05 helper)
  transport.auth.AuthorizationManager.is_loopback_metadata_host  # N04 (callee, patch 05)
  transport.auth.metadata_resolver.MetadataAddressResolver.with_proxy_hosts  # N05
  transport.auth.metadata_resolver.proxy_host               # N05 (patch 05 helper)
  transport.auth.metadata_resolver.MetadataAddressResolver.allowing_private_addresses  # N06
  transport.auth.metadata_resolver.MetadataAddressResolver.allows_url  # N07
  transport.auth.metadata_resolver.MetadataAddressResolver.is_allowed  # N08
  transport.auth.metadata_resolver.MetadataAddressResolver.allowed_addresses  # N09 (patch 05 helper)
  transport.auth.metadata_resolver.literal_ip               # N10
  transport.auth.metadata_resolver.normalize_host           # N11
  # auth.rs OAuth metadata URL and issuer checks, translation patch 06.
  transport.auth.AuthorizationManager.is_http_url           # A04
  transport.auth.AuthorizationManager.is_disallowed_metadata_host  # A05
  transport.auth.AuthorizationManager.is_disallowed_metadata_hostname  # A05 (callee)
  transport.auth.AuthorizationManager.is_allowed_metadata_url  # A06
  transport.auth.AuthorizationManager.is_allowed_disallowed_host  # A06 (patch 06 helper)
  transport.auth.AuthorizationManager.resolve_resource_metadata_url  # A07
  transport.auth.AuthorizationManager.is_same_origin        # A07 (callee)
  transport.auth.AuthorizationManager.check_authorization_response_issuer  # A08 (patch 06 helper)
  transport.auth.AuthorizationManager.check_authorization_metadata_issuer  # A09 (patch 06 helper)
  transport.auth.AuthorizationManager.expected_issuer_for_authorization_metadata_url  # A09 (callee)
  transport.auth.AuthorizationManager.issuer_identifiers_match  # A09 (callee)
  transport.auth.AuthorizationManager.trim_root_slash       # A09 (patch 06 helper)
  transport.auth.AuthorizationManager.is_root_url           # A09 (patch 06 helper)
  transport.auth.AuthorizationManager.check_resource_metadata_resource  # A10 (patch 06 helper)
  transport.auth.AuthorizationManager.is_resource_identifier_valid  # A10 (callee)
  # mcp_headers.rs header-value encoding, translation patch 07.
  transport.common.mcp_headers.requires_base64              # G01
  transport.common.mcp_headers.is_tchar                     # G02
  transport.common.mcp_headers.encode_header_value          # G03
  transport.common.mcp_headers.decode_header_value          # G04
  # mcp_headers.rs x-mcp-header annotation checks and request name and argument helpers, all
  # through translation patch 30 (human decisions PAD1, PAD2, 2026-12-25, signed off by PAD12).
  transport.common.mcp_headers.validate_param_header_annotations  # PA01
  transport.common.mcp_headers.property_annotations         # PA02
  transport.common.mcp_headers.collect_property_annotations  # PA03
  transport.common.mcp_headers.param_header_annotations     # PA04
  transport.common.mcp_headers.has_off_chain_annotation     # PA05
  transport.common.mcp_headers.schema_map_has_off_chain_annotation  # PA06
  transport.common.mcp_headers.subschema_has_off_chain_annotation  # PA07
  transport.common.mcp_headers.extract_name                 # PA08
  transport.common.mcp_headers.primitive_to_string          # PA09
  transport.common.mcp_headers.value_at                     # PA10
  # elicitation_schema.rs builders (X01-X75); X29, X32, X33, X35-X38, X40, X74, X75 need patch 08.
  model.elicitation_schema.StringSchema.new  # X01
  model.elicitation_schema.StringSchema.email  # X02
  model.elicitation_schema.StringSchema.uri  # X03
  model.elicitation_schema.StringSchema.date  # X04
  model.elicitation_schema.StringSchema.date_time  # X05
  model.elicitation_schema.StringSchema.impl.title  # X06
  model.elicitation_schema.StringSchema.impl.description  # X07
  model.elicitation_schema.StringSchema.with_length  # X08
  model.elicitation_schema.StringSchema.length  # X09
  model.elicitation_schema.StringSchema.impl.min_length  # X10
  model.elicitation_schema.StringSchema.impl.max_length  # X11
  model.elicitation_schema.StringSchema.impl.format  # X12
  model.elicitation_schema.StringSchema.with_default  # X13
  model.elicitation_schema.IntegerSchema.new  # X14
  model.elicitation_schema.IntegerSchema.with_range  # X15
  model.elicitation_schema.IntegerSchema.range  # X16
  model.elicitation_schema.IntegerSchema.impl.minimum  # X17
  model.elicitation_schema.IntegerSchema.impl.maximum  # X18
  model.elicitation_schema.IntegerSchema.impl.title  # X19
  model.elicitation_schema.IntegerSchema.impl.description  # X20
  model.elicitation_schema.IntegerSchema.with_default  # X21
  model.elicitation_schema.BooleanSchema.new  # X22
  model.elicitation_schema.BooleanSchema.impl.title  # X23
  model.elicitation_schema.BooleanSchema.impl.description  # X24
  model.elicitation_schema.BooleanSchema.with_default  # X25
  model.elicitation_schema.EnumSchemaBuilder.impl.title  # X26
  model.elicitation_schema.EnumSchemaBuilder.impl.description  # X27
  model.elicitation_schema.EnumSchemaBuilder.untitled  # X28
  model.elicitation_schema.EnumSchemaBuilder.impl.enum_titles  # X29 (patch 08)
  model.elicitation_schema.EnumSchemaBuilderSingleSelect.new  # X30
  model.elicitation_schema.EnumSchemaBuilderSingleSelect.multiselect  # X31
  model.elicitation_schema.EnumSchemaBuilderSingleSelect.with_default  # X32 (patch 08)
  model.elicitation_schema.EnumSchemaBuilderSingleSelect.build  # X33 (patch 08)
  model.elicitation_schema.EnumSchemaBuilderMultiSelect.single_select  # X34
  model.elicitation_schema.EnumSchemaBuilderMultiSelect.with_default  # X35 (patch 08)
  model.elicitation_schema.EnumSchemaBuilderMultiSelect.min_items  # X36 (patch 08)
  model.elicitation_schema.EnumSchemaBuilderMultiSelect.max_items  # X37 (patch 08)
  model.elicitation_schema.EnumSchemaBuilderMultiSelect.build  # X38 (patch 08)
  model.elicitation_schema.EnumSchema.builder  # X39
  model.elicitation_schema.ElicitationSchema.new  # X40 (patch 08)
  model.elicitation_schema.ElicitationSchema.with_required  # X41
  model.elicitation_schema.ElicitationSchema.with_title  # X42
  model.elicitation_schema.ElicitationSchema.with_description  # X43
  model.elicitation_schema.ElicitationSchema.with_schema  # X44
  model.elicitation_schema.ElicitationSchema.builder  # X45
  model.elicitation_schema.ElicitationSchemaBuilder.new  # X46
  model.elicitation_schema.ElicitationSchemaBuilder.property  # X47
  model.elicitation_schema.ElicitationSchemaBuilder.required_property  # X48
  model.elicitation_schema.ElicitationSchemaBuilder.string_property  # X49
  model.elicitation_schema.ElicitationSchemaBuilder.required_string_property  # X50
  model.elicitation_schema.ElicitationSchemaBuilder.integer_property  # X51
  model.elicitation_schema.ElicitationSchemaBuilder.required_integer_property  # X52
  model.elicitation_schema.ElicitationSchemaBuilder.bool_property  # X53
  model.elicitation_schema.ElicitationSchemaBuilder.required_bool_property  # X54
  model.elicitation_schema.ElicitationSchemaBuilder.required_string  # X55
  model.elicitation_schema.ElicitationSchemaBuilder.optional_string  # X56
  model.elicitation_schema.ElicitationSchemaBuilder.required_email  # X57
  model.elicitation_schema.ElicitationSchemaBuilder.optional_email  # X58
  model.elicitation_schema.ElicitationSchemaBuilder.required_string_with  # X59
  model.elicitation_schema.ElicitationSchemaBuilder.optional_string_with  # X60
  model.elicitation_schema.ElicitationSchemaBuilder.required_integer  # X61
  model.elicitation_schema.ElicitationSchemaBuilder.optional_integer  # X62
  model.elicitation_schema.ElicitationSchemaBuilder.required_integer_with  # X63
  model.elicitation_schema.ElicitationSchemaBuilder.optional_integer_with  # X64
  model.elicitation_schema.ElicitationSchemaBuilder.required_bool  # X65
  model.elicitation_schema.ElicitationSchemaBuilder.optional_bool  # X66
  model.elicitation_schema.ElicitationSchemaBuilder.required_bool_with  # X67
  model.elicitation_schema.ElicitationSchemaBuilder.optional_bool_with  # X68
  model.elicitation_schema.ElicitationSchemaBuilder.required_enum_schema  # X69
  model.elicitation_schema.ElicitationSchemaBuilder.optional_enum_schema  # X70
  model.elicitation_schema.ElicitationSchemaBuilder.mark_required  # X71
  model.elicitation_schema.ElicitationSchemaBuilder.impl.title  # X72
  model.elicitation_schema.ElicitationSchemaBuilder.impl.description  # X73
  model.elicitation_schema.ElicitationSchemaBuilder.build  # X74 (patch 08)
  model.elicitation_schema.ElicitationSchemaBuilder.build_unchecked  # X75 (patch 08)
  # The `_meta` helpers of meta.rs (Y01-Y27; human decisions YD1-YD3; the (patch 09) entries
  # need formal/trusted/patches/09-meta.patch, Y01/Y09/Y24 are ORIGINAL)
  model.meta.MetaObject.new  # Y01
  model.meta.MetaObject.get_traceparent  # Y02 (patch 09)
  model.meta.MetaObject.set_traceparent  # Y03 (patch 09)
  model.meta.MetaObject.get_tracestate  # Y04 (patch 09)
  model.meta.MetaObject.set_tracestate  # Y05 (patch 09)
  model.meta.MetaObject.get_baggage  # Y06 (patch 09)
  model.meta.MetaObject.set_baggage  # Y07 (patch 09)
  model.meta.MetaObject.extend  # Y08 (patch 09)
  model.meta.RequestMetaObject.new  # Y09
  model.meta.RequestMetaObject.with_progress_token  # Y10 (patch 09)
  model.meta.RequestMetaObject.with_client_context  # Y11 (patch 09)
  model.meta.RequestMetaObject.get_progress_token  # Y12 (patch 09)
  model.meta.RequestMetaObject.set_progress_token  # Y13 (patch 09)
  model.meta.RequestMetaObject.protocol_version  # Y14 (patch 09)
  model.meta.RequestMetaObject.set_protocol_version  # Y15 (patch 09)
  model.meta.RequestMetaObject.client_info  # Y16 (patch 09)
  model.meta.RequestMetaObject.set_client_info  # Y17 (patch 09)
  model.meta.RequestMetaObject.client_capabilities  # Y18 (patch 09)
  model.meta.RequestMetaObject.set_client_capabilities  # Y19 (patch 09)
  model.meta.RequestMetaObject.log_level  # Y20 (patch 09)
  model.meta.RequestMetaObject.set_log_level  # Y21 (patch 09)
  model.meta.RequestMetaObject.missing_required_keys  # Y22 (patch 09)
  model.meta.RequestMetaObject.extend  # Y23 (patch 09)
  model.meta.NotificationMetaObject.new  # Y24
  model.meta.NotificationMetaObject.subscription_id  # Y25 (patch 09)
  model.meta.NotificationMetaObject.set_subscription_id  # Y26 (patch 09)
  model.meta.NotificationMetaObject.extend  # Y27 (patch 09)
  # task.rs Tasks API (Q01-Q16, Q15/Q16 in model.rs; human decisions QD1-QD3): Q09 needs
  # formal/trusted/patches/10-task.patch, the others are ORIGINAL
  model.task.Task.new  # Q01
  model.task.Task.with_status_message  # Q02
  model.task.Task.with_ttl_ms  # Q03
  model.task.Task.with_poll_interval_ms  # Q04
  model.task.TaskPayload.status  # Q05
  model.task.DetailedTask.new  # Q06
  model.task.DetailedTask.status  # Q07
  model.task.DetailedTaskWire.Insts.CoreConvertFromDetailedTask.from  # Q08
  model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from  # Q09 (patch 10)
  model.task.CreateTaskResult.new  # Q10
  model.task.CreateTaskResult.with_meta  # Q11
  model.task.GetTaskResult.new  # Q12
  model.task.TaskAckResult.Insts.CoreDefaultDefault.default  # Q13
  model.task.TaskAckResult.new  # Q14
  model.ResultType.is_complete  # Q15
  model.ResultType.is_task  # Q16
  # tool.rs Tool builders (L01-L18): L18 needs formal/trusted/patches/11-tool.patch, the others
  # are ORIGINAL
  model.tool.ToolAnnotations.new  # L01
  model.tool.ToolAnnotations.from_raw  # L02
  model.tool.ToolAnnotations.with_title  # L03
  model.tool.ToolAnnotations.read_only  # L04
  model.tool.ToolAnnotations.destructive  # L05
  model.tool.ToolAnnotations.idempotent  # L06
  model.tool.ToolAnnotations.open_world  # L07
  model.tool.ToolAnnotations.is_destructive  # L08
  model.tool.ToolAnnotations.is_idempotent  # L09
  model.tool.Tool.new  # L10
  model.tool.Tool.new_with_raw  # L11
  model.tool.Tool.with_title  # L12
  model.tool.Tool.with_raw_output_schema  # L13
  model.tool.Tool.with_annotations  # L14
  model.tool.Tool.with_icons  # L15
  model.tool.Tool.with_meta  # L16
  model.tool.Tool.annotate  # L17
  model.tool.Tool.schema_as_json_value  # L18 (patch 11)
  # resource.rs builders (U01-U19)
  model.resource.Resource.new  # U01
  model.resource.Resource.with_title  # U02
  model.resource.Resource.with_description  # U03
  model.resource.Resource.with_mime_type  # U04
  model.resource.Resource.with_size  # U05
  model.resource.Resource.with_icons  # U06
  model.resource.Resource.with_meta  # U07
  model.resource.Resource.with_annotations  # U08
  model.resource.ResourceTemplate.new  # U09
  model.resource.ResourceTemplate.with_title  # U10
  model.resource.ResourceTemplate.with_description  # U11
  model.resource.ResourceTemplate.with_mime_type  # U12
  model.resource.ResourceTemplate.with_icons  # U13
  model.resource.ResourceTemplate.with_meta  # U14
  model.resource.ResourceTemplate.with_annotations  # U15
  model.resource.ResourceContents.text  # U16
  model.resource.ResourceContents.blob  # U17
  model.resource.ResourceContents.with_mime_type  # U18
  model.resource.ResourceContents.with_meta  # U19
  # content.rs content blocks (B01-B30): B21 needs formal/trusted/patches/12-content.patch, the
  # others are ORIGINAL
  model.content.TextContent.new  # B01
  model.content.TextContent.with_meta  # B02
  model.content.TextContent.with_annotations  # B03
  model.content.ImageContent.new  # B04
  model.content.ImageContent.with_meta  # B05
  model.content.ImageContent.with_annotations  # B06
  model.content.AudioContent.new  # B07
  model.content.AudioContent.with_meta  # B08
  model.content.AudioContent.with_annotations  # B09
  model.content.EmbeddedResource.new  # B10
  model.content.EmbeddedResource.get_text  # B11
  model.content.EmbeddedResource.with_meta  # B12
  model.content.EmbeddedResource.with_annotations  # B13
  model.content.ToolUseContent.new  # B14
  model.content.ToolResultContent.new  # B15
  model.content.ToolResultContent.error  # B16
  model.content.ContentBlock.text  # B17
  model.content.ContentBlock.image  # B18
  model.content.ContentBlock.audio  # B19
  model.content.ContentBlock.resource  # B20
  model.content.ContentBlock.embedded_text  # B21 (patch 12)
  model.content.ContentBlock.resource_link  # B22
  model.content.ContentBlock.as_text  # B23
  model.content.ContentBlock.as_image  # B24
  model.content.ContentBlock.as_resource  # B25
  model.content.ContentBlock.as_resource_link  # B26
  model.content.ContentBlock.as_audio  # B27
  model.content.ContentBlock.Insts.RmcpModelContentIntoContents.into_contents  # B28
  alloc.string.String.Insts.RmcpModelContentIntoContents.into_contents  # B29
  Tuple.Insts.RmcpModelContentIntoContents.into_contents  # B30
  # prompt.rs builders (P01-P14): P01 and P02 need formal/trusted/patches/13-prompt.patch, the
  # others are ORIGINAL
  model.prompt.Prompt.new  # P01 (patch 13)
  model.prompt.Prompt.from_raw  # P02 (patch 13)
  model.prompt.Prompt.with_title  # P03
  model.prompt.Prompt.with_icons  # P04
  model.prompt.Prompt.with_meta  # P05
  model.prompt.PromptArgument.new  # P06
  model.prompt.PromptArgument.with_title  # P07
  model.prompt.PromptArgument.with_description  # P08
  model.prompt.PromptArgument.with_required  # P09
  model.prompt.PromptMessage.new  # P10
  model.prompt.PromptMessage.new_text  # P11
  model.prompt.PromptMessage.new_resource  # P12
  model.prompt.PromptMessage.new_text_with_meta  # P13
  model.prompt.PromptMessage.new_resource_link  # P14
  # mrtr.rs MRTR model (V01-V14 in Rust source order), all ORIGINAL: the ten `From` impls
  # (V01-V10, reached through the IMPL_MULTI impl patterns) and the InputRequiredResult builders
  model.mrtr.CallToolResponse.Insts.CoreConvertFromCallToolResult.from  # V01
  model.mrtr.CallToolResponse.Insts.CoreConvertFromInputRequiredResult.from  # V02
  model.ServerResult.Insts.CoreConvertFromCallToolResponse.from  # V03
  model.mrtr.CallToolResponse.Insts.CoreConvertFromCreateTaskResult.from  # V04
  model.mrtr.GetPromptResponse.Insts.CoreConvertFromGetPromptResult.from  # V05
  model.mrtr.GetPromptResponse.Insts.CoreConvertFromInputRequiredResult.from  # V06
  model.ServerResult.Insts.CoreConvertFromGetPromptResponse.from  # V07
  model.mrtr.ReadResourceResponse.Insts.CoreConvertFromReadResourceResult.from  # V08
  model.mrtr.ReadResourceResponse.Insts.CoreConvertFromInputRequiredResult.from  # V09
  model.ServerResult.Insts.CoreConvertFromReadResourceResponse.from  # V10
  model.mrtr.InputRequiredResult.new  # V11
  model.mrtr.InputRequiredResult.from_input_requests  # V12
  model.mrtr.InputRequiredResult.from_request_state  # V13
  model.mrtr.InputRequiredResult.with_meta  # V14
  # capabilities.rs capability builders (J01-J47 in Rust source order): J30 and J44 need
  # formal/trusted/patches/14-capabilities.patch, the others are ORIGINAL; J09-J25 and J31-J43
  # are generated by the builder! macro (one const-generic impl per enable_<field> pair)
  model.capabilities.FormElicitationCapability.new  # J01
  model.capabilities.FormElicitationCapability.with_schema_validation  # J02
  model.capabilities.UrlElicitationCapability.new  # J03
  model.capabilities.ElicitationCapability.new  # J04
  model.capabilities.ElicitationCapability.with_form  # J05
  model.capabilities.ElicitationCapability.with_url  # J06
  model.capabilities.ClientCapabilities.supports_tasks  # J07
  model.capabilities.ServerCapabilities.supports_tasks  # J08
  model.capabilities.ServerCapabilities.builder  # J09
  model.capabilities.ServerCapabilitiesBuilder.build  # J10
  model.capabilities.ServerCapabilities.Insts.CoreConvertFromServerCapabilitiesBuilder.from  # J11
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental  # J12
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateFalseEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_experimental_with  # J13
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions  # J14
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALFalseLOGGINGCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_extensions_with  # J15
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging  # J16
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseCOMPLETIONSPROMPTSRESOURCESTOOLS.enable_logging_with  # J17
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions  # J18
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGFalsePROMPTSRESOURCESTOOLS.enable_completions_with  # J19
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts  # J20
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSFalseRESOURCESTOOLS.enable_prompts_with  # J21
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources  # J22
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSFalseTOOLS.enable_resources_with  # J23
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools  # J24
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSLOGGINGCOMPLETIONSPROMPTSRESOURCESFalse.enable_tools_with  # J25
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPRTrue.enable_tool_list_changed  # J26
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCTrueRT.enable_prompts_list_changed  # J27
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_list_changed  # J28
  model.capabilities.ServerCapabilitiesBuilderServerCapabilitiesBuilderStateEEXTLCPTrueT.enable_resources_subscribe  # J29
  model.capabilities.ServerCapabilitiesBuilder.enable_tasks  # J30 (patch 14)
  model.capabilities.ClientCapabilities.builder  # J31
  model.capabilities.ClientCapabilitiesBuilder.build  # J32
  model.capabilities.ClientCapabilities.Insts.CoreConvertFromClientCapabilitiesBuilder.from  # J33
  model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental  # J34
  model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateFalseEXTENSIONSROOTSSAMPLINGELICITATION.enable_experimental_with  # J35
  model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions  # J36
  model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALFalseROOTSSAMPLINGELICITATION.enable_extensions_with  # J37
  model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots  # J38
  model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSFalseSAMPLINGELICITATION.enable_roots_with  # J39
  model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling  # J40
  model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSFalseELICITATION.enable_sampling_with  # J41
  model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation  # J42
  model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEXPERIMENTALEXTENSIONSROOTSSAMPLINGFalse.enable_elicitation_with  # J43
  model.capabilities.ClientCapabilitiesBuilder.enable_tasks  # J44 (patch 14)
  model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTTrueSEL.enable_roots_list_changed  # J45
  model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_tools  # J46
  model.capabilities.ClientCapabilitiesBuilderClientCapabilitiesBuilderStateEEXTRTrueEL.enable_sampling_context  # J47
  # model.rs completion API (F01-F21 in Rust source order): F07-F09 and F12 need
  # formal/trusted/patches/15-completion.patch, the others are ORIGINAL
  model.CompletionContext.new  # F01
  model.CompletionContext.with_arguments  # F02
  model.CompletionContext.get_argument  # F03
  model.CompletionContext.has_arguments  # F04
  model.CompleteRequestParams.new  # F05
  model.CompleteRequestParams.with_context  # F06
  model.CompletionInfo.new  # F07 (patch 15)
  model.CompletionInfo.with_all_values  # F08 (patch 15)
  model.CompletionInfo.with_pagination  # F09 (patch 15)
  model.CompletionInfo.has_more_results  # F10
  model.CompletionInfo.total_available  # F11
  model.CompletionInfo.validate  # F12 (patch 15)
  model.CompleteResult.Insts.CoreDefaultDefault.default  # F13
  model.CompleteResult.new  # F14
  model.Reference.for_prompt  # F15
  model.Reference.for_resource  # F16
  model.Reference.reference_type  # F17
  model.ResourceTemplateReference.new  # F18
  model.PromptReference.new  # F19
  model.PromptReference.with_title  # F20
  model.ArgumentInfo.new  # F21
  # model.rs subscription filter API (Z01-Z13 in Rust source order): Z03, Z04 and Z09 need
  # formal/trusted/patches/16-subscriptions.patch, the others are ORIGINAL
  model.SubscriptionFilter.new  # Z01
  model.SubscriptionFilter.builder  # Z02
  model.SubscriptionFilter.intersection  # Z03 (patch 16)
  model.SubscriptionFilter.is_subset_of  # Z04 (patch 16)
  model.SubscriptionFilter.supported_by  # Z05
  model.SubscriptionFilterBuilder.tools_list_changed  # Z06
  model.SubscriptionFilterBuilder.prompts_list_changed  # Z07
  model.SubscriptionFilterBuilder.resources_list_changed  # Z08
  model.SubscriptionFilterBuilder.resource_subscriptions  # Z09 (patch 16)
  model.SubscriptionFilterBuilder.resource_subscription  # Z10
  model.SubscriptionFilterBuilder.build  # Z11
  model.SubscriptionsListenRequestParams.new  # Z12
  model.SubscriptionsListenRequestParams.with_meta  # Z13
  # model.rs initialization and discovery API (I01-I35 in Rust source order): I04, I16-I19 and
  # I22 need formal/trusted/patches/17-initialization.patch, the others are ORIGINAL
  model.ProtocolVersion.Insts.CoreDefaultDefault.default  # I01
  model.ProtocolVersion.as_str  # I02
  model.ProtocolVersion.has_initialize  # I03
  model.ProtocolVersion.known_up_to  # I04 (patch 17)
  model.InitializeRequestParams.new  # I05
  model.InitializeRequestParams.with_protocol_version  # I06
  model.InitializeResult.new  # I07
  model.InitializeResult.with_instructions  # I08
  model.InitializeResult.with_server_info  # I09
  model.InitializeResult.with_protocol_version  # I10
  model.ServerPeerInfo.new  # I11
  model.ServerPeerInfo.with_server_info  # I12
  model.ServerPeerInfo.with_instructions  # I13
  model.ServerPeerInfo.Insts.CoreConvertFromInitializeResult.from  # I14
  model.DiscoverResult.new  # I15
  model.DiscoverResult.server_info  # I16 (patch 17)
  model.DiscoverResult.set_server_info  # I17 (patch 17)
  model.DiscoverResult.with_server_info  # I18 (patch 17)
  model.DiscoverResult.from_server_info  # I19 (patch 17)
  model.DiscoverResult.with_ttl_ms  # I20
  model.DiscoverResult.with_cache_scope  # I21
  model.ServerPeerInfo.from_discover_result  # I22 (patch 17)
  model.InitializeResult.Insts.CoreDefaultDefault.default  # I23
  model.InitializeRequestParams.Insts.CoreDefaultDefault.default  # I24
  model.Icon.new  # I25
  model.Icon.with_mime_type  # I26
  model.Icon.with_sizes  # I27
  model.Icon.with_theme  # I28
  model.Implementation.Insts.CoreDefaultDefault.default  # I29
  model.Implementation.new  # I30
  model.Implementation.from_build_env  # I31
  model.Implementation.with_title  # I32
  model.Implementation.with_description  # I33
  model.Implementation.with_icons  # I34
  model.Implementation.with_website_url  # I35
  # model.rs sampling API (O01-O45 in Rust source order): O05, O34 (with its private helper) and
  # O42-O45 need formal/trusted/patches/18-sampling.patch, the others are ORIGINAL
  model.ToolChoice.auto  # O01
  model.ToolChoice.required  # O02
  model.ToolChoice.none  # O03
  model.SamplingContent.Insts.CoreDefaultDefault.default  # O04
  model.SamplingContent.iter  # O05 (patch 18)
  model.SamplingMessageContentBlock.as_text  # O06
  model.SamplingMessageContentBlock.as_tool_use  # O07
  model.SamplingMessageContentBlock.as_tool_result  # O08
  model.SamplingContent.Insts.CoreConvertFrom.from  # O09
  model.SamplingContent.Insts.CoreConvertFromVec.from  # O10
  model.SamplingMessageContentBlock.text  # O11
  model.SamplingMessageContentBlock.tool_use  # O12
  model.SamplingMessageContentBlock.tool_result  # O13
  model.SamplingMessage.new  # O14
  model.SamplingMessage.new_multiple  # O15
  model.SamplingMessage.user_text  # O16
  model.SamplingMessage.assistant_text  # O17
  model.SamplingMessage.user_tool_result  # O18
  model.SamplingMessage.assistant_tool_use  # O19
  model.SamplingMessageContentBlock.Insts.CoreConvertFromTextContent.from  # O20
  model.SamplingMessageContentBlock.Insts.CoreConvertFromString.from  # O21
  model.SamplingMessageContentBlock.Insts.CoreConvertFromShared0Str.from  # O22
  model.SamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from  # O23
  model.SamplingContentSamplingMessageContentBlock.Insts.CoreConvertTryFromContentBlockSharedStaticStr.try_from  # O24
  model.CreateMessageRequestParams.new  # O25
  model.CreateMessageRequestParams.with_model_preferences  # O26
  model.CreateMessageRequestParams.with_system_prompt  # O27
  model.CreateMessageRequestParams.with_include_context  # O28
  model.CreateMessageRequestParams.with_temperature  # O29
  model.CreateMessageRequestParams.with_stop_sequences  # O30
  model.CreateMessageRequestParams.with_metadata  # O31
  model.CreateMessageRequestParams.with_tools  # O32
  model.CreateMessageRequestParams.with_tool_choice  # O33
  model.CreateMessageRequestParams.validate  # O34 (patch 18)
  model.CreateMessageRequestParams.validate_tool_use_result_balance  # O34 private helper (patch 18)
  model.ModelPreferences.new  # O35
  model.ModelPreferences.with_hints  # O36
  model.ModelPreferences.with_cost_priority  # O37
  model.ModelPreferences.with_speed_priority  # O38
  model.ModelPreferences.with_intelligence_priority  # O39
  model.ModelPreferences.Insts.CoreDefaultDefault.default  # O40
  model.ModelHint.new  # O41
  model.CreateMessageResult.new  # O42 (patch 18)
  model.CreateMessageResult.with_stop_reason  # O43 (patch 18)
  model.CreateMessageResult.with_model  # O44 (patch 18)
  model.CreateMessageResult.validate  # O45 (patch 18)
  # model.rs tool-call API (CallToolResult, CallToolRequestParams; D01-D11 in Rust source order):
  # D04, D05 and D07 need formal/trusted/patches/19-toolcall.patch, the others are ORIGINAL
  model.CallToolResult.Insts.CoreDefaultDefault.default  # D01
  model.CallToolResult.success  # D02
  model.CallToolResult.error  # D03
  model.CallToolResult.structured  # D04 (patch 19)
  model.CallToolResult.structured_error  # D05 (patch 19)
  model.CallToolResult.with_meta  # D06
  model.CallToolResult.into_typed  # D07 (patch 19)
  model.CallToolRequestParams.new  # D08
  model.CallToolRequestParams.with_arguments  # D09
  model.CallToolRequestParams.with_input_responses  # D10
  model.CallToolRequestParams.with_request_state  # D11
  # model.rs request/notification parameter builders, first half (RP01-RP43 in Rust source
  # order): RP23-RP25 and RP29 need formal/trusted/patches/20-reqparams.patch, RP26 and RP27
  # reach the patch-17 helpers server_info_from_meta and set_server_info_on_meta (linkage
  # patch-17); the others are ORIGINAL
  model.PaginatedRequestParams.with_cursor  # RP01
  model.ProgressNotificationParam.new  # RP02
  model.ProgressNotificationParam.with_total  # RP03
  model.ProgressNotificationParam.with_message  # RP04
  model.ListResourcesResult.Insts.CoreDefaultDefault.default  # RP05
  model.ListResourcesResult.with_all_items  # RP06
  model.ListResourcesResult.with_ttl_ms  # RP07
  model.ListResourcesResult.with_cache_scope  # RP08
  model.ListResourceTemplatesResult.Insts.CoreDefaultDefault.default  # RP09
  model.ListResourceTemplatesResult.with_all_items  # RP10
  model.ListResourceTemplatesResult.with_ttl_ms  # RP11
  model.ListResourceTemplatesResult.with_cache_scope  # RP12
  model.ReadResourceRequestParams.new  # RP13
  model.ReadResourceRequestParams.with_meta  # RP14
  model.ReadResourceRequestParams.with_input_responses  # RP15
  model.ReadResourceRequestParams.with_request_state  # RP16
  model.ReadResourceResult.new  # RP17
  model.ReadResourceResult.with_ttl_ms  # RP18
  model.ReadResourceResult.with_cache_scope  # RP19
  model.SubscribeRequestParams.new  # RP20
  model.UnsubscribeRequestParams.new  # RP21
  model.ResourceUpdatedNotificationParam.new  # RP22
  model.SubscriptionsListenResultMeta.new  # RP23 (patch 20)
  model.SubscriptionsListenResultMeta.subscription_id  # RP24 (patch 20)
  model.SubscriptionsListenResultMeta.set_subscription_id  # RP25 (patch 20)
  model.SubscriptionsListenResultMeta.server_info  # RP26 (patch 17)
  model.SubscriptionsListenResultMeta.set_server_info  # RP27 (patch 17)
  model.SubscriptionsListenResult.new  # RP28
  model.SubscriptionsListenResult.complete  # RP29 (patch 20)
  model.SubscriptionsAcknowledgedNotificationParams.new  # RP30
  model.SubscriptionsAcknowledgedNotificationParams.with_meta  # RP31
  model.ListPromptsResult.Insts.CoreDefaultDefault.default  # RP32
  model.ListPromptsResult.with_all_items  # RP33
  model.ListPromptsResult.with_ttl_ms  # RP34
  model.ListPromptsResult.with_cache_scope  # RP35
  model.GetPromptRequestParams.new  # RP36
  model.GetPromptRequestParams.with_arguments  # RP37
  model.GetPromptRequestParams.with_meta  # RP38
  model.GetPromptRequestParams.with_input_responses  # RP39
  model.GetPromptRequestParams.with_request_state  # RP40
  model.SetLevelRequestParams.new  # RP41
  model.LoggingMessageNotificationParam.new  # RP42
  model.LoggingMessageNotificationParam.with_logger  # RP43
  # model.rs second half (MH01-MH39 in Rust source order; human decisions MHD1-MHD4, lead
  # decisions MHD5, MHD6): MH36 needs formal/trusted/patches/21-modelrest.patch (MHD1), MH33
  # reaches the type CreateMessageResult of patch 18 (hunk R1, linkage patch-18, no hunk of its
  # own; MHD5); the others are ORIGINAL
  model.Root.new  # MH01
  model.Root.with_name  # MH02
  model.Root.with_meta  # MH03
  model.ListRootsResult.new  # MH04
  model.ListRootsResult.with_meta  # MH05
  model.ElicitRequestParams.Insts.CoreConvertTryFromElicitRequestParamsWireError.try_from  # MH06
  model.ElicitResult.new  # MH07
  model.ElicitResult.with_content  # MH08
  model.ElicitResult.with_meta  # MH09
  model.ListToolsResult.Insts.CoreDefaultDefault.default  # MH10
  model.ListToolsResult.with_all_items  # MH11
  model.ListToolsResult.with_ttl_ms  # MH12
  model.ListToolsResult.with_cache_scope  # MH13
  model.GetPromptResult.Insts.CoreDefaultDefault.default  # MH14
  model.GetPromptResult.new  # MH15
  model.GetPromptResult.with_description  # MH16
  model.GetTaskParams.new  # MH17
  model.UpdateTaskParams.new  # MH18
  model.CancelTaskParams.new  # MH19
  model.TaskStatusNotificationParams.new  # MH20
  model.TaskStatusNotificationParams.with_meta  # MH21
  model.TaskStatusNotificationParams.Insts.CoreConvertFromDetailedTask.from  # MH22
  model.ListSkillsResult.Insts.CoreDefaultDefault.default  # MH23
  model.ListSkillsResult.with_all_items  # MH24
  model.ListSkillsResult.with_ttl_ms  # MH25
  model.ListSkillsResult.with_cache_scope  # MH26
  model.GetSkillRequestParams.new  # MH27
  model.GetSkillRequestParams.with_meta  # MH28
  model.ReadResourceDirectoryRequestParams.new  # MH29
  model.ReadResourceDirectoryRequestParams.with_cursor  # MH30
  model.ReadResourceDirectoryRequestParams.with_meta  # MH31
  model.ClientRequest.method  # MH32
  model.ClientResult.empty  # MH33 (patch 18, MHD5: carries CreateMessageResult, hunk R1)
  model.ServerResult.empty  # MH34
  model.ServerResult.task_ack  # MH35
  model.ServerResult.strip_result_type_for_legacy_peer  # MH36 (patch 21)
  model.ServerResult.fill_missing_cache_hints  # MH37
  model.ServerNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamServerNotification.try_into  # MH38
  model.ClientNotification.Insts.CoreConvertTryIntoNotificationCancelledNotificationMethodCancelledNotificationParamClientNotification.try_into  # MH39
  # model/annotated.rs (AN01-AN04 in Rust source order, then the derived Default AN05; human
  # decisions AND1-AND7): all ORIGINAL
  model.annotated.Annotations.with_audience  # AN01
  model.annotated.Annotations.with_priority  # AN02
  model.annotated.Annotations.with_timestamp  # AN03
  model.annotated.Annotations.with_timestamp_now  # AN04
  model.annotated.Annotations.Insts.CoreDefaultDefault.default  # AN05
  # handler/server sync code and service/server.rs negotiate_protocol_version (HS01-HS15, scope B,
  # human decisions HSD1-HSD2 of 2026-12-07); HS01, HS02, HS04 with its helpers HS04a-d, HS05 and
  # HS15 need translation patch 22, the others are ORIGINAL
  handler.server.tool_name_validation.validate_and_warn_tool_name  # HS01 (patch 22)
  handler.server.tool_name_validation.validate_tool_name  # HS02 (patch 22)
  handler.server.tool_name_validation.ToolNameValidationResult.new  # HS03
  service.server.negotiate_protocol_version  # HS04 (patch 22)
  service.server.fallback_version  # HS04a (patch 22)
  service.server.newest_version_with_initialize  # HS04b (patch 22)
  service.server.newest_index_with_initialize  # HS04c (patch 22)
  service.server.is_newer_with_initialize  # HS04d (patch 22)
  model.ErrorData.unsupported_protocol_version  # HS05 (patch 22)
  model.CallToolResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result  # HS06
  model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result  # HS07
  model.mrtr.CallToolResponse.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result  # HS08
  model.ErrorData.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result  # HS09
  core.result.Result.Insts.RmcpHandlerServerToolIntoCallToolResult.into_call_tool_result  # HS10
  model.GetPromptResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result  # HS11
  model.mrtr.InputRequiredResult.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result  # HS12
  alloc.vec.VecPromptMessage.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result  # HS13
  core.result.ResultTErrorData.Insts.RmcpHandlerServerPromptIntoGetPromptResult.into_get_prompt_result  # HS14
  handler.server.router.tool.into_tool_argument_error  # HS15 (patch 22)
  # transport/ helpers (TR01-TR44, scope M, human decision of 2026-12-08; the scout's IDs, gaps
  # are candidates left out of scope); TR01-TR03, TR08, TR11-TR14 with the helpers TR12a, TR12b
  # and TR13a-TR13c, and TR20-TR26 need translation patch 23, the others are ORIGINAL
  transport.common.http_header.validate_custom_header  # TR01 (patch 23)
  transport.common.http_header.extract_scope_from_header  # TR02 (patch 23)
  transport.common.server_side_http.session_id  # TR03 (patch 23)
  transport.common.server_side_http.ServerSseMessage.new  # TR04
  transport.common.server_side_http.ServerSseMessage.from_message  # TR05
  transport.common.server_side_http.ServerSseMessage.priming  # TR06
  transport.common.server_side_http.ServerSseMessage.impl.retry  # TR07
  transport.streamable_http_server.session.local.EventId.Insts.CoreStrTraitsFromStrEventIdParseError.from_str  # TR08 (patch 23)
  transport.streamable_http_server.session.local.SessionConfig.Insts.CoreDefaultDefault.default  # TR09
  transport.streamable_http_server.session.store.SessionState.new  # TR10
  transport.streamable_http_server.tower.quality_is_acceptable  # TR11 (patch 23)
  transport.streamable_http_server.tower.split_unquoted  # TR12 (patch 23)
  transport.streamable_http_server.tower.split_unquoted_ranges  # TR12a (patch 23)
  transport.streamable_http_server.tower.unquoted_step  # TR12b (patch 23)
  transport.streamable_http_server.tower.accepted_media_types  # TR13 (patch 23)
  transport.streamable_http_server.tower.push_accepted_essences  # TR13a (patch 23)
  transport.streamable_http_server.tower.accepted_essence_range  # TR13b (patch 23)
  transport.streamable_http_server.tower.parameter_is_acceptable  # TR13c (patch 23)
  transport.streamable_http_server.tower.validate_protocol_version_header  # TR14 (patch 23)
  transport.streamable_http_server.tower.jsonrpc_http_status  # TR19
  transport.streamable_http_server.tower.normalize_host  # TR20 (patch 23)
  transport.streamable_http_server.tower.normalize_authority  # TR21 (patch 23)
  transport.streamable_http_server.tower.parse_allowed_authority  # TR22 (patch 23)
  transport.streamable_http_server.tower.host_is_allowed  # TR23 (patch 23)
  transport.streamable_http_server.tower.parse_origin_value  # TR24 (patch 23)
  transport.streamable_http_server.tower.parse_allowed_origin  # TR25 (patch 23)
  transport.streamable_http_server.tower.origin_is_allowed  # TR26 (patch 23)
  transport.common.client_side_sse.FixedInterval.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry  # TR30
  transport.common.client_side_sse.ExponentialBackoff.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry  # TR31
  transport.common.client_side_sse.NeverRetry.Insts.RmcpTransportCommonClient_side_sseSseRetryPolicy.retry  # TR32
  transport.common.client_side_sse.ExponentialBackoff.Insts.CoreDefaultDefault.default  # TR33
  transport.common.client_side_sse.FixedInterval.Insts.CoreDefaultDefault.default  # TR34
  transport.streamable_http_client.HttpStatusError.new  # TR35
  transport.streamable_http_client.InsufficientScopeError.can_upgrade  # TR36
  transport.streamable_http_client.InsufficientScopeError.get_required_scope  # TR37
  transport.streamable_http_client.json_rpc_body_preview  # TR38
  transport.streamable_http_client.negotiate_version_headers  # TR43
  transport.streamable_http_client.StreamableHttpResponseLimits.Insts.CoreDefaultDefault.default  # TR44
  # Router results of handler/server/router.rs (RT01-RT03, scope A, human decision RTD1 of
  # 2026-12-12): private helpers extracted by translation patch 24, which all three need
  handler.server.router.list_tools_result  # RT01 (patch 24)
  handler.server.router.list_prompts_result  # RT02 (patch 24)
  handler.server.router.mark_tools_list_changed  # RT03 (patch 24)
  # ToolRouter registration and visibility (TRR01-TRR17, TRR07a the private notify_if_visible;
  # human decisions TRRD1-TRRD4 of 2026-12-14); all need translation patch 25
  handler.server.router.tool.ToolRouter.new  # TRR01 (patch 25)
  handler.server.router.tool.ToolRouter.Insts.CoreDefaultDefault.default  # TRR02 (patch 25)
  handler.server.router.tool.ToolRouter.add_route  # TRR03 (patch 25)
  handler.server.router.tool.ToolRouter.merge  # TRR04 (patch 25)
  handler.server.router.tool.ToolRouter.remove_route  # TRR05 (patch 25)
  handler.server.router.tool.ToolRouter.has_route  # TRR06 (patch 25)
  handler.server.router.tool.ToolRouter.disable_route  # TRR07 (patch 25)
  handler.server.router.tool.ToolRouter.notify_if_visible  # TRR07a (patch 25)
  handler.server.router.tool.ToolRouter.enable_route  # TRR08 (patch 25)
  handler.server.router.tool.ToolRouter.is_disabled  # TRR09 (patch 25)
  handler.server.router.tool.ToolRouter.with_disabled  # TRR10 (patch 25)
  handler.server.router.tool.ToolRouter.set_notifier  # TRR11 (patch 25)
  handler.server.router.tool.ToolRouter.clear_notifier  # TRR12 (patch 25)
  handler.server.router.tool.ToolRouter.list_all  # TRR13 (patch 25)
  handler.server.router.tool.ToolRouter.get  # TRR14 (patch 25)
  handler.server.router.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add  # TRR15 (patch 25)
  handler.server.router.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign  # TRR16 (patch 25)
  handler.server.router.tool.ToolRoute.name  # TRR17 (patch 25)
  # PromptRouter registration (PRR01-PRR12, human decisions PRRD1-PRRD3 of 2026-12-15); PRR01,
  # PRR02, PRR05, PRR06 and PRR12 translate unmodified, the others need translation patch 26
  handler.server.router.prompt.PromptRouter.new  # PRR01
  handler.server.router.prompt.PromptRouter.Insts.CoreDefaultDefault.default  # PRR02
  handler.server.router.prompt.PromptRouter.add_route  # PRR03 (patch 26)
  handler.server.router.prompt.PromptRouter.merge  # PRR04 (patch 26)
  handler.server.router.prompt.PromptRouter.remove_route  # PRR05
  handler.server.router.prompt.PromptRouter.has_route  # PRR06
  handler.server.router.prompt.PromptRouter.list_all  # PRR07 (patch 26)
  handler.server.router.prompt.PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add  # PRR08 (patch 26)
  handler.server.router.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign  # PRR09 (patch 26)
  handler.server.router.prompt.PromptRoute.name  # PRR10 (patch 26)
  handler.server.router.prompt.PromptRouter.with_route  # PRR11 (patch 26)
  handler.server.router.prompt.PromptRoute.Insts.RmcpHandlerServerRouterPromptIntoPromptRouteSTuple.into_prompt_route  # PRR12
  # Host and Origin checks of the Streamable HTTP server (HV01-HV11, human decision HVD1 of
  # 2026-12-17); all need translation patch 27
  transport.streamable_http_server.tower.bad_request_response  # HV01 (patch 27)
  transport.streamable_http_server.tower.forbidden_response  # HV02 (patch 27)
  transport.streamable_http_server.tower.parse_host_header  # HV03 (patch 27)
  transport.streamable_http_server.tower.validate_origin_header  # HV04 (patch 27)
  transport.streamable_http_server.tower.validate_dns_rebinding_headers  # HV05 (patch 27)
  transport.streamable_http_server.tower.StreamableHttpServerConfig.Insts.CoreDefaultDefault.default  # HV06 (patch 27)
  transport.streamable_http_server.tower.StreamableHttpServerConfig.with_allowed_hosts  # HV07 (patch 27)
  transport.streamable_http_server.tower.StreamableHttpServerConfig.disable_allowed_hosts  # HV08 (patch 27)
  transport.streamable_http_server.tower.StreamableHttpServerConfig.with_allowed_origins  # HV09 (patch 27)
  transport.streamable_http_server.tower.StreamableHttpServerConfig.enforce_origin_validation  # HV10 (patch 27)
  transport.streamable_http_server.tower.StreamableHttpServerConfig.disable_allowed_origins  # HV11 (patch 27)
  # Protocol-header checks of the Streamable HTTP server (PH01-PH11, human decision PHD1 of
  # 2026-12-18); all need translation patch 27
  transport.streamable_http_server.tower.validate_header_matches_init_body  # PH01 (patch 27)
  transport.streamable_http_server.tower.validate_request_protocol_version_meta  # PH02 (patch 27)
  transport.streamable_http_server.tower.validate_required_protocol_header  # PH03 (patch 27)
  transport.streamable_http_server.tower.validate_required_protocol_meta  # PH04 (patch 27)
  transport.streamable_http_server.tower.invalid_request_jsonrpc_response  # PH05 (patch 27)
  transport.streamable_http_server.tower.invalid_params_jsonrpc_response  # PH06 (patch 27)
  transport.streamable_http_server.tower.header_mismatch_jsonrpc_response  # PH07 (patch 27)
  transport.streamable_http_server.tower.is_legacy_request  # PH08 (patch 27)
  transport.streamable_http_server.tower.message_has_per_request_protocol_version  # PH09 (patch 27)
  transport.streamable_http_server.tower.method_not_allowed_response  # PH10 (patch 27)
  transport.streamable_http_server.tower.validate_standard_headers  # PH11 (patch 27)
  transport.auth.enterprise.validate_endpoint  # EM01 (patch 28)
  transport.auth.enterprise.is_scope_token  # EM02
  transport.auth.enterprise.parse_scope  # EM03 (patch 28)
  transport.auth.enterprise.Resource.is_exact  # EM04
  handler.server.skill_catalog.parent  # SC01 (patch 29)
  handler.server.skill_catalog.file_name  # SC02 (patch 29)
  handler.server.skill_catalog.uri_of  # SC03 (patch 29)
  handler.server.skill_catalog.is_textual  # SC04 (patch 29)
  handler.server.skill_catalog.mime_type_of  # SC05 (patch 29)
  handler.server.skill_catalog.is_manifest  # SC06 (patch 29)
  handler.server.skill_catalog.check_walked  # SC07 (patch 29)
  handler.server.skill_catalog.directory_child  # SC08 (patch 29)
)


# RMCP_TARGET_SET=phase2 (used only by scripts/check-original-linkage.sh, plan Section 19): check
# only the targets of ORIGINAL linkage: the Phase 1 targets (model.request_state*) exist only with
# patch 01, and the skills targets K05-K07, K13-K16 (with the private helpers of K13) only with
# patch 04 (human decision 2026-11-25: the other 13 skills targets are ORIGINAL).
PATCH04_TARGETS=" model.skill.SkillResource.from_bytes model.skill.SkillResource.verify
  model.skill.sha256_digest model.skill.Skill.validate model.skill.is_valid_skill_name
  model.skill.manifest_resource_key model.skill.normalize_percent_encoding
  model.skill.skill_name_from_uri model.skill.is_sha256_digest model.skill.validate_skills "
# Likewise the metadata_resolver.rs targets and helpers that need translation patch 05 (N01 and
# N08 are ORIGINAL).
PATCH05_TARGETS=" transport.auth.metadata_resolver.MetadataAddressResolver.new
  transport.auth.metadata_resolver.MetadataAddressResolver.with_base_url
  transport.auth.AuthorizationManager.is_loopback_metadata_host
  transport.auth.metadata_resolver.MetadataAddressResolver.with_proxy_hosts
  transport.auth.metadata_resolver.proxy_host
  transport.auth.metadata_resolver.MetadataAddressResolver.allowing_private_addresses
  transport.auth.metadata_resolver.MetadataAddressResolver.allows_url
  transport.auth.metadata_resolver.MetadataAddressResolver.allowed_addresses
  transport.auth.metadata_resolver.literal_ip transport.auth.metadata_resolver.normalize_host "
# Likewise the auth.rs targets and helpers of translation patch 06 (all of A04-A10; is_same_origin
# translates unmodified but is reached only from A07).
PATCH06_TARGETS=" transport.auth.AuthorizationManager.is_http_url
  transport.auth.AuthorizationManager.is_disallowed_metadata_host
  transport.auth.AuthorizationManager.is_disallowed_metadata_hostname
  transport.auth.AuthorizationManager.is_allowed_metadata_url
  transport.auth.AuthorizationManager.is_allowed_disallowed_host
  transport.auth.AuthorizationManager.resolve_resource_metadata_url
  transport.auth.AuthorizationManager.is_same_origin
  transport.auth.AuthorizationManager.check_authorization_response_issuer
  transport.auth.AuthorizationManager.check_authorization_metadata_issuer
  transport.auth.AuthorizationManager.expected_issuer_for_authorization_metadata_url
  transport.auth.AuthorizationManager.issuer_identifiers_match
  transport.auth.AuthorizationManager.trim_root_slash transport.auth.AuthorizationManager.is_root_url
  transport.auth.AuthorizationManager.check_resource_metadata_resource
  transport.auth.AuthorizationManager.is_resource_identifier_valid "
# Likewise the mcp_headers.rs targets of translation patch 07 (all of G01-G04).
PATCH07_TARGETS=" transport.common.mcp_headers.requires_base64
  transport.common.mcp_headers.is_tchar transport.common.mcp_headers.encode_header_value
  transport.common.mcp_headers.decode_header_value "
# Likewise the elicitation_schema.rs targets of translation patch 08 (X29, X32, X33, X35-X38,
# X40, X74, X75; the other 65 of X01-X75 are ORIGINAL).
PATCH08_TARGETS=" model.elicitation_schema.EnumSchemaBuilder.impl.enum_titles
  model.elicitation_schema.EnumSchemaBuilderSingleSelect.with_default
  model.elicitation_schema.EnumSchemaBuilderSingleSelect.build
  model.elicitation_schema.EnumSchemaBuilderMultiSelect.with_default
  model.elicitation_schema.EnumSchemaBuilderMultiSelect.min_items
  model.elicitation_schema.EnumSchemaBuilderMultiSelect.max_items
  model.elicitation_schema.EnumSchemaBuilderMultiSelect.build
  model.elicitation_schema.ElicitationSchema.new
  model.elicitation_schema.ElicitationSchemaBuilder.build
  model.elicitation_schema.ElicitationSchemaBuilder.build_unchecked "
# Likewise the meta.rs targets of translation patch 09 (Y02-Y08, Y10-Y23, Y25-Y27; Y01, Y09 and
# Y24 are ORIGINAL).
PATCH09_TARGETS=" model.meta.MetaObject.get_traceparent model.meta.MetaObject.set_traceparent
  model.meta.MetaObject.get_tracestate model.meta.MetaObject.set_tracestate
  model.meta.MetaObject.get_baggage model.meta.MetaObject.set_baggage model.meta.MetaObject.extend
  model.meta.RequestMetaObject.with_progress_token model.meta.RequestMetaObject.with_client_context
  model.meta.RequestMetaObject.get_progress_token model.meta.RequestMetaObject.set_progress_token
  model.meta.RequestMetaObject.protocol_version model.meta.RequestMetaObject.set_protocol_version
  model.meta.RequestMetaObject.client_info model.meta.RequestMetaObject.set_client_info
  model.meta.RequestMetaObject.client_capabilities
  model.meta.RequestMetaObject.set_client_capabilities model.meta.RequestMetaObject.log_level
  model.meta.RequestMetaObject.set_log_level model.meta.RequestMetaObject.missing_required_keys
  model.meta.RequestMetaObject.extend model.meta.NotificationMetaObject.subscription_id
  model.meta.NotificationMetaObject.set_subscription_id model.meta.NotificationMetaObject.extend "
# Likewise the task.rs target of translation patch 10 (Q09; the other Q targets are ORIGINAL).
PATCH10_TARGETS=" model.task.DetailedTask.Insts.CoreConvertTryFromDetailedTaskWireString.try_from "
# Likewise the tool.rs target of translation patch 11 (L18; L01-L17 are ORIGINAL).
PATCH11_TARGETS=" model.tool.Tool.schema_as_json_value "
# Likewise the content.rs target of translation patch 12 (B21; the other B targets are ORIGINAL).
PATCH12_TARGETS=" model.content.ContentBlock.embedded_text "
# Likewise the prompt.rs targets of translation patch 13 (P01, P02; P03-P14 are ORIGINAL).
PATCH13_TARGETS=" model.prompt.Prompt.new model.prompt.Prompt.from_raw "
# Likewise the capabilities.rs targets of translation patch 14 (J30, J44; the other J targets are
# ORIGINAL).
PATCH14_TARGETS=" model.capabilities.ServerCapabilitiesBuilder.enable_tasks
  model.capabilities.ClientCapabilitiesBuilder.enable_tasks "
# Likewise the model.rs completion targets of translation patch 15 (F07-F09, F12; F08 and F09 call
# F07; the other F targets are ORIGINAL).
PATCH15_TARGETS=" model.CompletionInfo.new model.CompletionInfo.with_all_values
  model.CompletionInfo.with_pagination model.CompletionInfo.validate "
# Likewise the model.rs subscription targets of translation patch 16 (Z03, Z04, Z09; the other Z
# targets are ORIGINAL).
PATCH16_TARGETS=" model.SubscriptionFilter.intersection model.SubscriptionFilter.is_subset_of
  model.SubscriptionFilterBuilder.resource_subscriptions "
# Likewise the model.rs initialization and discovery targets of translation patch 17 (I04, I16-I19,
# I22; the other I targets are ORIGINAL).
PATCH17_TARGETS=" model.ProtocolVersion.known_up_to model.DiscoverResult.server_info
  model.DiscoverResult.set_server_info model.DiscoverResult.with_server_info
  model.DiscoverResult.from_server_info model.ServerPeerInfo.from_discover_result
  model.SubscriptionsListenResultMeta.server_info model.SubscriptionsListenResultMeta.set_server_info "
# Likewise the model.rs sampling targets of translation patch 18 (O05, O34 with its private helper,
# O42-O45; the other O targets are ORIGINAL), and MH33 ClientResult::empty, which reaches the type
# of hunk R1 (lead decision MHD5).
PATCH18_TARGETS=" model.SamplingContent.iter model.CreateMessageRequestParams.validate
  model.CreateMessageRequestParams.validate_tool_use_result_balance model.CreateMessageResult.new
  model.CreateMessageResult.with_stop_reason model.CreateMessageResult.with_model
  model.CreateMessageResult.validate model.ClientResult.empty "
# Likewise the model.rs tool-call targets of translation patch 19 (D04, D05, D07; the other D
# targets are ORIGINAL).
PATCH19_TARGETS=" model.CallToolResult.structured model.CallToolResult.structured_error
  model.CallToolResult.into_typed "
# Likewise the model.rs request/notification parameter targets of translation patch 20 (RP23-RP25,
# RP29; RP26, RP27 are in PATCH17_TARGETS, the other RP targets are ORIGINAL).
PATCH20_TARGETS=" model.SubscriptionsListenResultMeta.new model.SubscriptionsListenResultMeta.subscription_id
  model.SubscriptionsListenResultMeta.set_subscription_id model.SubscriptionsListenResult.complete "
# Likewise the model.rs second-half target of translation patch 21 (MH36; MH33 is in
# PATCH18_TARGETS, lead decision MHD5; the other MH targets are ORIGINAL).
PATCH21_TARGETS=" model.ServerResult.strip_result_type_for_legacy_peer "
# Likewise the handler/server and negotiation targets of translation patch 22 (HS01, HS02, HS04 with
# its helpers HS04a-d, HS05, HS15; HS03 and HS06-HS14 are ORIGINAL).
PATCH22_TARGETS=" handler.server.tool_name_validation.validate_and_warn_tool_name
  handler.server.tool_name_validation.validate_tool_name service.server.negotiate_protocol_version
  service.server.fallback_version service.server.newest_version_with_initialize
  service.server.newest_index_with_initialize service.server.is_newer_with_initialize
  model.ErrorData.unsupported_protocol_version handler.server.router.tool.into_tool_argument_error "
# Likewise the transport/ targets of translation patch 23 (TR01-TR03, TR08, TR11-TR14 with the
# helpers TR12a, TR12b, TR13a-TR13c, TR20-TR26; the other TR targets are ORIGINAL).
PATCH23_TARGETS=" transport.common.http_header.validate_custom_header
  transport.common.http_header.extract_scope_from_header transport.common.server_side_http.session_id
  transport.streamable_http_server.session.local.EventId.Insts.CoreStrTraitsFromStrEventIdParseError.from_str
  transport.streamable_http_server.tower.quality_is_acceptable
  transport.streamable_http_server.tower.split_unquoted
  transport.streamable_http_server.tower.split_unquoted_ranges
  transport.streamable_http_server.tower.unquoted_step
  transport.streamable_http_server.tower.accepted_media_types
  transport.streamable_http_server.tower.push_accepted_essences
  transport.streamable_http_server.tower.accepted_essence_range
  transport.streamable_http_server.tower.parameter_is_acceptable
  transport.streamable_http_server.tower.validate_protocol_version_header
  transport.streamable_http_server.tower.normalize_host
  transport.streamable_http_server.tower.normalize_authority
  transport.streamable_http_server.tower.parse_allowed_authority
  transport.streamable_http_server.tower.host_is_allowed
  transport.streamable_http_server.tower.parse_origin_value
  transport.streamable_http_server.tower.parse_allowed_origin
  transport.streamable_http_server.tower.origin_is_allowed "
# Likewise the Router targets of translation patch 24 (RT01-RT03, helpers the patch creates).
PATCH24_TARGETS=" handler.server.router.list_tools_result handler.server.router.list_prompts_result
  handler.server.router.mark_tools_list_changed "
# The ToolRouter targets of translation patch 25 (TRR01-TRR17, TRR07a; human decision TRRD1).
PATCH25_TARGETS=" handler.server.router.tool.ToolRouter.new
  handler.server.router.tool.ToolRouter.Insts.CoreDefaultDefault.default
  handler.server.router.tool.ToolRouter.add_route
  handler.server.router.tool.ToolRouter.merge
  handler.server.router.tool.ToolRouter.remove_route
  handler.server.router.tool.ToolRouter.has_route
  handler.server.router.tool.ToolRouter.disable_route
  handler.server.router.tool.ToolRouter.notify_if_visible
  handler.server.router.tool.ToolRouter.enable_route
  handler.server.router.tool.ToolRouter.is_disabled
  handler.server.router.tool.ToolRouter.with_disabled
  handler.server.router.tool.ToolRouter.set_notifier
  handler.server.router.tool.ToolRouter.clear_notifier
  handler.server.router.tool.ToolRouter.list_all
  handler.server.router.tool.ToolRouter.get
  handler.server.router.tool.ToolRouter.Insts.CoreOpsArithAddToolRouterToolRouter.add
  handler.server.router.tool.ToolRouter.Insts.CoreOpsArithAddAssignToolRouter.add_assign
  handler.server.router.tool.ToolRoute.name "
# The PromptRouter targets of translation patch 26 (PRR03, PRR04, PRR07-PRR11; PRRD1, PRRD3).
PATCH26_TARGETS=" handler.server.router.prompt.PromptRouter.add_route
  handler.server.router.prompt.PromptRouter.merge
  handler.server.router.prompt.PromptRouter.list_all
  handler.server.router.prompt.PromptRouter.Insts.CoreOpsArithAddPromptRouterPromptRouter.add
  handler.server.router.prompt.PromptRouter.Insts.CoreOpsArithAddAssignPromptRouter.add_assign
  handler.server.router.prompt.PromptRoute.name
  handler.server.router.prompt.PromptRouter.with_route "
# The Host and Origin checks of translation patch 27 (HV01-HV11; HVD1, HVD2) and the protocol-header
# checks PH01-PH11 (PHD1, PHD3).
PATCH27_TARGETS=" transport.streamable_http_server.tower.bad_request_response
  transport.streamable_http_server.tower.forbidden_response
  transport.streamable_http_server.tower.parse_host_header
  transport.streamable_http_server.tower.validate_origin_header
  transport.streamable_http_server.tower.validate_dns_rebinding_headers
  transport.streamable_http_server.tower.StreamableHttpServerConfig.Insts.CoreDefaultDefault.default
  transport.streamable_http_server.tower.StreamableHttpServerConfig.with_allowed_hosts
  transport.streamable_http_server.tower.StreamableHttpServerConfig.disable_allowed_hosts
  transport.streamable_http_server.tower.StreamableHttpServerConfig.with_allowed_origins
  transport.streamable_http_server.tower.StreamableHttpServerConfig.enforce_origin_validation
  transport.streamable_http_server.tower.StreamableHttpServerConfig.disable_allowed_origins
  transport.streamable_http_server.tower.validate_header_matches_init_body
  transport.streamable_http_server.tower.validate_request_protocol_version_meta
  transport.streamable_http_server.tower.validate_required_protocol_header
  transport.streamable_http_server.tower.validate_required_protocol_meta
  transport.streamable_http_server.tower.invalid_request_jsonrpc_response
  transport.streamable_http_server.tower.invalid_params_jsonrpc_response
  transport.streamable_http_server.tower.header_mismatch_jsonrpc_response
  transport.streamable_http_server.tower.is_legacy_request
  transport.streamable_http_server.tower.message_has_per_request_protocol_version
  transport.streamable_http_server.tower.method_not_allowed_response
  transport.streamable_http_server.tower.validate_standard_headers "
# The synchronous checks of transport/auth/enterprise.rs that need translation patch 28 (human
# decisions EMD1 and EMD3, 2026-12-21, in review): EM01 (hunk E1) and EM03 (hunk S1).
PATCH28_TARGETS=" transport.auth.enterprise.validate_endpoint
  transport.auth.enterprise.parse_scope "
# The synchronous helpers of handler/server/skill_catalog.rs that need translation patch 29 (human
# decisions SCD1 and SCD4, 2026-12-23, in review): SC01-SC08, none of them ORIGINAL.
PATCH29_TARGETS=" handler.server.skill_catalog.parent
  handler.server.skill_catalog.file_name
  handler.server.skill_catalog.uri_of
  handler.server.skill_catalog.is_textual
  handler.server.skill_catalog.mime_type_of
  handler.server.skill_catalog.is_manifest
  handler.server.skill_catalog.check_walked
  handler.server.skill_catalog.directory_child "
# The x-mcp-header annotation checks and request name and argument helpers of mcp_headers.rs that
# need translation patch 30 (human decisions PAD1, PAD2, 2026-12-25, signed off by PAD12):
# PA01-PA10, none of them ORIGINAL (PA02's body is unchanged, but its callee PA03 does not translate
# unmodified).
PATCH30_TARGETS=" transport.common.mcp_headers.validate_param_header_annotations
  transport.common.mcp_headers.property_annotations
  transport.common.mcp_headers.collect_property_annotations
  transport.common.mcp_headers.param_header_annotations
  transport.common.mcp_headers.has_off_chain_annotation
  transport.common.mcp_headers.schema_map_has_off_chain_annotation
  transport.common.mcp_headers.subschema_has_off_chain_annotation
  transport.common.mcp_headers.extract_name
  transport.common.mcp_headers.primitive_to_string
  transport.common.mcp_headers.value_at "
case "${RMCP_TARGET_SET:-all}" in
  all) ;;
  phase2)
    phase2=()
    for t in "${TARGETS[@]}"; do
      [[ "$t" == model.request_state* || "$(printf '%s' "$PATCH04_TARGETS$PATCH05_TARGETS$PATCH06_TARGETS$PATCH07_TARGETS$PATCH08_TARGETS$PATCH09_TARGETS$PATCH10_TARGETS$PATCH11_TARGETS$PATCH12_TARGETS$PATCH13_TARGETS$PATCH14_TARGETS$PATCH15_TARGETS$PATCH16_TARGETS$PATCH17_TARGETS$PATCH18_TARGETS$PATCH19_TARGETS$PATCH20_TARGETS$PATCH21_TARGETS$PATCH22_TARGETS$PATCH23_TARGETS$PATCH24_TARGETS$PATCH25_TARGETS$PATCH26_TARGETS$PATCH27_TARGETS$PATCH28_TARGETS$PATCH29_TARGETS$PATCH30_TARGETS" | tr '\n' ' ')" == *" $t "* ]] \
        || phase2+=("$t")
    done
    TARGETS=("${phase2[@]}")
    ;;
  *) printf '[aeneas-translate] error: RMCP_TARGET_SET must be all or phase2\n' >&2; exit 1 ;;
esac

log() { printf '[aeneas-translate] %s\n' "$*"; }
die() { printf '[aeneas-translate] error: %s\n' "$*" >&2; exit 1; }

# Output checks on a directory holding Rmcp/Funs.lean: every target has a `def`
# (a real body, not an opaque declaration), and no generated file mentions `sorry`.
check_output() {
  local out="$1" funs="$1/Rmcp/Funs.lean" missing=() t pat sorries f rc hit defs
  [[ -f "$funs" ]] || die "no Rmcp/Funs.lean in $out"
  # Aeneas puts a long name on the line after a bare `def` (e.g. allowing_private_addresses, N06);
  # join such a line with the next one before matching.
  defs="$(awk '/^(noncomputable )?(private )?def$/ { d = $0; getline; sub(/^[[:space:]]+/, ""); print d " " $0; next } { print }' "$funs")"
  for t in "${TARGETS[@]}"; do
    pat="^(noncomputable )?(private )?def ${t//./\\.}([[:space:]]|$)"
    grep -Eq "$pat" <<<"$defs" || missing+=("$t")
  done
  if [[ ${#missing[@]} -gt 0 ]]; then
    printf '[aeneas-translate] missing target: %s\n' "${missing[@]}" >&2
    die "${#missing[@]} target(s) have no definition in Funs.lean"
  fi
  # In the linkage run, the patch-04 targets must be absent: the unmodified copy starts from no
  # patch-04 entry point, so a patch-04 target that is still translated is reached from an ORIGINAL
  # target, i.e. PATCH04_TARGETS (here) and `patch04` (scripts/check-original-linkage.sh) disagree
  # with the call graph, and the ORIGINAL claim would silently skip checking it.
  if [[ "${RMCP_TARGET_SET:-all}" == phase2 ]]; then
    for t in $PATCH04_TARGETS $PATCH05_TARGETS $PATCH06_TARGETS $PATCH07_TARGETS $PATCH08_TARGETS $PATCH09_TARGETS $PATCH10_TARGETS $PATCH11_TARGETS $PATCH12_TARGETS $PATCH13_TARGETS $PATCH14_TARGETS $PATCH15_TARGETS $PATCH16_TARGETS $PATCH17_TARGETS $PATCH18_TARGETS $PATCH19_TARGETS $PATCH20_TARGETS $PATCH21_TARGETS $PATCH22_TARGETS $PATCH23_TARGETS $PATCH24_TARGETS $PATCH25_TARGETS $PATCH26_TARGETS $PATCH27_TARGETS $PATCH28_TARGETS $PATCH29_TARGETS $PATCH30_TARGETS; do
      pat="^(noncomputable )?(private )?def ${t//./\\.}([[:space:]]|$)"
      ! grep -Eq "$pat" <<<"$defs" || die "patch-04/05/06/07/08/09/10/11/12/13/14/15/16/17/18/19/20/21/22/23/24/25/26/27/28/29/30 target $t is translated from the unmodified source; update PATCH04_TARGETS/PATCH05_TARGETS/PATCH06_TARGETS/PATCH07_TARGETS/PATCH08_TARGETS/PATCH09_TARGETS/PATCH10_TARGETS/PATCH11_TARGETS/PATCH12_TARGETS/PATCH13_TARGETS/PATCH14_TARGETS/PATCH15_TARGETS/PATCH16_TARGETS/PATCH17_TARGETS/PATCH18_TARGETS/PATCH19_TARGETS/PATCH20_TARGETS/PATCH21_TARGETS/PATCH22_TARGETS/PATCH23_TARGETS/PATCH24_TARGETS/PATCH25_TARGETS/PATCH26_TARGETS/PATCH27_TARGETS/PATCH28_TARGETS/PATCH29_TARGETS/PATCH30_TARGETS and check-original-linkage.sh"
    done
  fi
  # Each `_` glob in [package.metadata.charon].start_from matches exactly one Rust item (plan
  # Section 15, rule 3): counted as distinct local `rust_name`s in translation.json that match the
  # glob segment by segment (`_` = any one path element; `{...}`, `<...>` nest). More than one means
  # the glob also caught another (e.g. a new upstream) item; none means it caught nothing.
  local manifest="${2:-$ROOT/crates/rmcp/Cargo.toml}" globs
  [[ -f "$out/translation.json" ]] || die "no translation.json in $out"
  globs="$(python3 -I - "$manifest" "$out/translation.json" <<'PY'
import json, sys, tomllib
manifest, tj = sys.argv[1], sys.argv[2]
start = tomllib.load(open(manifest, "rb"))["package"]["metadata"]["charon"]["start_from"]
def segs(path):
    out, depth, cur, i = [], 0, "", 0
    while i < len(path):
        c = path[i]
        if c == ">" and i > 0 and path[i - 1] == "-":
            pass  # the `->` of a fn type is no closing bracket
        elif c in "{<([":
            depth += 1
        elif c in "}>)]":
            depth -= 1
        if depth == 0 and path.startswith("::", i):
            out.append(cur); cur = ""; i += 2; continue
        cur += c; i += 1
    return out + [cur]
def canon(name):
    # An inherent impl written in another module than its type (`impl Resource` in
    # rmcp::model::skill) is named by Charon after the module of the impl, but its `start_from`
    # glob resolves through the module of the type: compare with the impl element moved under
    # the module of the type (identity when both modules agree). Only a braced element that is an rmcp
    # type path (`{rmcp::…}`) is moved; `{closure}`, `{[T]}`, `{dyn …}` and `{impl …}` elements are kept.
    s = segs(name)
    for i, e in enumerate(s):
        if e.startswith("{rmcp::"):
            ty = segs(e[1:-1].split("<", 1)[0])
            return "::".join(ty[:-1] + s[i:])
    return name
# `_` globs that are meant to reach several inherent methods of the same name, each listed.
MULTI = {
    "rmcp::model::skill::_::new": [
        "rmcp::model::skill::{rmcp::model::skill::GetSkillResult}::new",
        "rmcp::model::skill::{rmcp::model::skill::SkillFrontmatter}::new",
        "rmcp::model::skill::{rmcp::model::skill::SkillResource}::new",
        "rmcp::model::skill::{rmcp::model::skill::SkillsCapability}::new",
        "rmcp::model::skill::{rmcp::model::skill::Skill}::new"],
    "rmcp::model::skill::_::with_meta": [
        "rmcp::model::skill::{rmcp::model::skill::GetSkillResult}::with_meta",
        "rmcp::model::skill::{rmcp::model::skill::Skill}::with_meta"],
}
names = {f["rust_name"] for f in json.load(open(tj))["functions"] if f.get("is_local")}
bad = 0
for g in start:
    gs = segs(g)
    if "_" not in gs:
        continue
    hits = sorted(n for n in names
                  if len(segs(canon(n))) == len(gs)
                  and all(a == "_" or a == b for a, b in zip(gs, segs(canon(n)))))
    if g in MULTI:
        if hits != sorted(MULTI[g]):
            bad += 1
            print(f"BAD {g}: {hits}, expected {sorted(MULTI[g])}")
        else:
            print(f"OK {g}")
        continue
    if len(hits) != 1:
        bad += 1
        print(f"BAD {g}: {len(hits)} Rust items: {hits}")
    else:
        print(f"OK {g}")
sys.exit(1 if bad else 0)
PY
)" || { printf '%s\n' "$globs" | grep '^BAD' >&2; die "a Phase 2 \`_\` glob does not match exactly one Rust item (plan Section 15)"; }
  log "$(grep -c '^OK' <<<"$globs") \`_\` globs of start_from match their expected Rust items (exactly one each, or the MULTI list)"
  # grep: exit 0 = match, 1 = no match, anything else = error (not swallowed).
  sorries=""
  while IFS= read -r -d '' f; do
    rc=0
    hit="$(grep -HnwE 'sorry|sorryAx' "$f")" || rc=$?
    case $rc in
      0) sorries+="$hit"$'\n' ;;
      1) ;;
      *) die "grep failed on $f (exit $rc)" ;;
    esac
  done < <(find "$out" -name '*.lean' -print0)
  if [[ -n "$sorries" ]]; then
    printf '%s' "$sorries" >&2
    die "generated files contain sorry"
  fi
  log "all ${#TARGETS[@]} targets defined in Funs.lean; no sorry"
}

# The linkage-check switches are for a full scratch translation only (see below); in --check
# mode RMCP_TARGET_SET would silently shrink the target list.
if [[ "${1:-}" == "--check" && ( -n "${RMCP_NO_PATCHES:-}" || "${RMCP_TARGET_SET:-all}" != all ) ]]; then
  die "RMCP_NO_PATCHES / RMCP_TARGET_SET are for a full scratch translation only"
fi
MODE=full
if [[ "${1:-}" == "--check" ]]; then
  [[ $# -eq 2 ]] || die "usage: $0 --check <output-dir>"
  check_output "$2"
  exit 0
elif [[ "${1:-}" == "--check-deps" ]]; then
  [[ $# -eq 1 ]] || die "usage: $0 --check-deps"
  MODE=deps
else
  [[ $# -eq 0 ]] || die "usage: $0 [--check <output-dir> | --check-deps]"
fi

# Environment variables that change what cargo or rustc build are refused (not unset), so
# that a CI log shows why a run stopped. Allowed: CARGO_HOME (its configuration is not used,
# see below), CARGO_TARGET_DIR (overridden), CARGO_TERM_*, CARGO_NET_*, CARGO_HTTP_*,
# CARGO_INCREMENTAL, CARGO_REGISTRIES_CRATES_IO_PROTOCOL (how crates.io is fetched; the
# source check below still requires crates.io). Everything else named CARGO_* (config keys
# such as CARGO_PROFILE_*, CARGO_BUILD_*, CARGO_TARGET_<triple>_*, CARGO_ENCODED_RUSTFLAGS,
# CARGO_UNSTABLE_*), RUSTFLAGS, RUSTC* (RUSTC, RUSTC_WRAPPER, RUSTC_WORKSPACE_WRAPPER,
# RUSTC_BOOTSTRAP, ...), RUSTDOC*, CHARON_*, AENEAS_* and RUSTUP_* other than RUSTUP_TOOLCHAIN
# and RUSTUP_HOME (e.g. RUSTUP_DIST_SERVER, another source of toolchains) is refused.
# RUSTUP_TOOLCHAIN is overridden below. RUSTUP_HOME is allowed (container images set it);
# the toolchain it yields is checked below (`rustc -vV` must report the pinned nightly).
# RUST_LOG and RUST_BACKTRACE only affect logging.
check_environment() {
  local v bad=()
  while IFS= read -r v; do
    case "$v" in
      CARGO_HOME|CARGO_TARGET_DIR|CARGO_INCREMENTAL|CARGO_REGISTRIES_CRATES_IO_PROTOCOL) ;;
      CARGO_TERM_*|CARGO_NET_*|CARGO_HTTP_*) ;;
      RUSTUP_TOOLCHAIN|RUSTUP_HOME) ;;
      CARGO*|__CARGO*|RUSTFLAGS*|RUSTC*|RUSTDOC*|RUSTUP_*|CHARON_*|AENEAS_*) bad+=("$v") ;;
    esac
  done < <(compgen -e)
  if [[ ${#bad[@]} -gt 0 ]]; then
    printf '[aeneas-translate] refused environment variable: %s\n' "${bad[@]}" >&2
    die "unset the variable(s) above: they change how the crate is built (see check_environment)"
  fi
}
check_environment

# canon_path, within, check_llbc_dir.
# shellcheck source=scripts/llbc-dir-guard.sh
. "$ROOT/scripts/llbc-dir-guard.sh"

# The output directory is replaced with rsync --delete. It must never contain the
# repository (e.g. RMCP_TRANSLATION_DEST=<repo>/formal would delete formal/), and with a
# scratch source it must lie outside the repository, so that a scratch translation never
# overwrites formal/translation/ (paths canonicalised: symlinks, `.`, `..`).
# (--check-deps writes no output, so it skips these checks.)
ROOT_C="$(canon_path "$ROOT")"
if [[ "$MODE" == full ]]; then
  DEST_C="$(canon_path "$DEST")"
  REPO_DEST_C="$(canon_path "$ROOT/formal/translation")"
  within "$ROOT_C" "$DEST_C" && die "RMCP_TRANSLATION_DEST ($DEST_C) contains the repository"
  if [[ -n "${RMCP_SOURCE_ROOT:-}" && "$(canon_path "$RMCP_SOURCE_ROOT")" != "$ROOT_C" ]]; then
    within "$DEST_C" "$ROOT_C" \
      && die "RMCP_SOURCE_ROOT is not this repository; set RMCP_TRANSLATION_DEST to a scratch directory outside the repository (got $DEST_C)"
  elif [[ "$DEST_C" != "$REPO_DEST_C" ]] && within "$DEST_C" "$ROOT_C"; then
    die "RMCP_TRANSLATION_DEST ($DEST_C) is inside the repository but is not formal/translation"
  fi
fi
# The linkage-check switches (RMCP_NO_PATCHES, RMCP_TARGET_SET) only ever translate into a
# scratch directory outside the repository; never into formal/translation/.
if [[ -n "${RMCP_NO_PATCHES:-}" || "${RMCP_TARGET_SET:-all}" != all ]]; then
  [[ "$MODE" == full ]] || die "RMCP_NO_PATCHES / RMCP_TARGET_SET are for a full scratch translation only"
  within "$DEST_C" "$ROOT_C" \
    && die "RMCP_NO_PATCHES / RMCP_TARGET_SET need RMCP_TRANSLATION_DEST outside the repository (got $DEST_C)"
fi

# The work directory gets rsync --delete (work/) and rm -rf (out/, cargo-home/); see
# scripts/llbc-dir-guard.sh for what is refused. On success it holds the marker file.
LLBC="$(check_llbc_dir "$ROOT" "$LLBC" "${RMCP_SOURCE_ROOT:-$ROOT}")" || die "refused RMCP_LLBC_DIR (see above)"
export RMCP_LLBC_DIR="$LLBC"
WORK="$LLBC/work"
CRATE_DIR="$WORK/crates/rmcp"

# The pinned bundle (installed by aeneas-install.sh from the rev in formal/lakefile.toml).
# Every table header starts a new block and clears `name`/`rev` (same awk as aeneas-install.sh).
# --check-deps does not use the bundle: its channel is RUSTUP_TOOLCHAIN (default: the pinned
# nightly), checked against the same pin below.
if [[ "$MODE" == full ]]; then
  TAG="$(awk '
    /^[[:space:]]*\[/ { in_req = ($0 ~ /^[[:space:]]*\[\[require\]\]/); is_aeneas = 0; rev = ""; next }
    in_req && /^[[:space:]]*name[[:space:]]*=[[:space:]]*"aeneas"[[:space:]]*(#.*)?$/ { is_aeneas = 1 }
    in_req && /^[[:space:]]*rev[[:space:]]*=/ { rev = $0 }
    in_req && is_aeneas && rev != "" { sub(/^[^"]*"/, "", rev); sub(/".*$/, "", rev); print rev; exit }
  ' "$ROOT/formal/lakefile.toml")"
  BUNDLE="$ROOT/.aeneas/$TAG"
  [[ -n "$TAG" && -f "$BUNDLE/.installed" ]] || die "bundle ${TAG:-?} not installed; run scripts/aeneas-install.sh"
  CHARON="$BUNDLE/charon"
  AENEAS="$BUNDLE/aeneas"
  RUST_CHANNEL="$(sed -n 's/^channel[[:space:]]*=[[:space:]]*"\(.*\)"/\1/p' "$BUNDLE/rust-toolchain")"
  CHANNEL_FROM="bundle channel"
else
  RUST_CHANNEL="${RUSTUP_TOOLCHAIN:-nightly-2026-11-25}"
  CHANNEL_FROM="RUSTUP_TOOLCHAIN"
fi
export RUSTUP_TOOLCHAIN="$RUST_CHANNEL"
# The toolchain actually selected (RUSTUP_HOME may point at any rustup home): the `rustc` on
# PATH, which cargo runs and whose sysroot provides the librustc_driver that charon-driver
# loads, must report the pinned nightly; Charon must have been built for the same channel.
# RUSTC_VV_PINNED is the `rustc -vV` of nightly-2026-11-25 (commit date 2026-11-24); it
# changes with the Aeneas rev (formal/docs/TOOLCHAIN.md, "Pinned toolchain").
[[ "$RUST_CHANNEL" == "nightly-2026-11-25" ]] \
  || die "$CHANNEL_FROM $RUST_CHANNEL, but RUSTC_VV_PINNED is for nightly-2026-11-25 (update it with the Aeneas rev)"
RUSTC_VV_PINNED="commit-hash: 739adecd444342128b4ef32cbbd8352856cb1651 commit-date: 2026-11-24 release: 1.102.0-nightly"
command -v rustc >/dev/null 2>&1 || die "rustc not found"
rustc_vv="$(rustc -vV)" || die "rustc -vV failed for toolchain $RUST_CHANNEL${RUSTUP_HOME:+ (RUSTUP_HOME=$RUSTUP_HOME)}"
got_vv="$(awk -F': ' '$1 == "release" || $1 == "commit-hash" || $1 == "commit-date" { printf "%s%s: %s", (n++ ? " " : ""), $1, $2 }' <<<"$rustc_vv")"
[[ "$got_vv" == "$RUSTC_VV_PINNED" ]] \
  || die "the selected rustc reports '$got_vv', expected '$RUSTC_VV_PINNED' (toolchain $RUST_CHANNEL${RUSTUP_HOME:+, RUSTUP_HOME=$RUSTUP_HOME})"
export CARGO_TARGET_DIR="$LLBC/target"
command -v jq >/dev/null 2>&1 || die "jq not found"
if [[ "$MODE" == full ]]; then
  # The bundle's macOS binaries reference libiconv/zlib under /nix/store; the same
  # libraries exist in /usr/lib (see aeneas-install.sh).
  if [[ "$(uname -s)" == "Darwin" ]]; then
    export DYLD_FALLBACK_LIBRARY_PATH="/usr/lib${DYLD_FALLBACK_LIBRARY_PATH:+:$DYLD_FALLBACK_LIBRARY_PATH}"
  fi
  charon_tc="$("$CHARON" toolchain-version)" || die "charon toolchain-version failed"
  [[ "$charon_tc" == "$RUST_CHANNEL" ]] || die "charon was built for $charon_tc, the bundle pins $RUST_CHANNEL"
  log "aeneas $TAG, charon $("$CHARON" version), rust $RUST_CHANNEL (rustc $got_vv)"
else
  log "dependency check only (--check-deps), rust $RUST_CHANNEL (rustc $got_vv)"
fi

# 1. Fresh copy of the workspace with the translation patches applied (apply-patches.sh
# refuses a source with a .cargo/config* file and never copies .cargo/).
"$ROOT/scripts/apply-patches.sh"
cd "$CRATE_DIR"

# Cargo configuration. Cargo reads .cargo/config{,.toml} in the working directory and every
# ancestor, then $CARGO_HOME/config{,.toml}. Any such file in the work copy or an ancestor of
# the crate directory is refused; $CARGO_HOME is replaced by an isolated directory that
# holds only symlinks to the registry and git caches of the real one (no configuration, no
# credentials), so a ~/.cargo/config.toml is not read either.
cfg_hits="$(find "$WORK" -type d -name .cargo -print)"
[[ -z "$cfg_hits" ]] || die "cargo configuration directory in the work copy: $cfg_hits"
d="$(pwd -P)"
while :; do
  for f in "$d/.cargo/config" "$d/.cargo/config.toml"; do
    [[ ! -e "$f" ]] || die "cargo configuration file $f would apply to the translation; remove it or move the work directory (RMCP_LLBC_DIR)"
  done
  [[ "$d" != "/" ]] || break
  d="$(dirname "$d")"
done
REAL_CARGO_HOME="${CARGO_HOME:-$HOME/.cargo}"
ISO_CARGO_HOME="$LLBC/cargo-home"
rm -rf "$ISO_CARGO_HOME"
mkdir -p "$ISO_CARGO_HOME" "$REAL_CARGO_HOME/registry" "$REAL_CARGO_HOME/git"
ln -s "$REAL_CARGO_HOME/registry" "$ISO_CARGO_HOME/registry"
ln -s "$REAL_CARGO_HOME/git" "$ISO_CARGO_HOME/git"
export CARGO_HOME="$ISO_CARGO_HOME"
log "cargo: no configuration file in the work copy or its ancestors; isolated CARGO_HOME $ISO_CARGO_HOME"

# Manifests: no [profile] (it could change overflow-checks for rmcp through a package
# override), no [patch]/[replace] (dependency sources) and no cargo-features (unstable
# manifest keys such as profile rustflags), in the workspace and the rmcp manifest.
command -v python3 >/dev/null 2>&1 || die "python3 not found"
python3 -I -c '
import sys
if sys.version_info < (3, 11): sys.exit("python3 >= 3.11 needed (tomllib)")
import tomllib
bad = []
for path in sys.argv[1:]:
    with open(path, "rb") as f: m = tomllib.load(f)
    bad += [f"{path}: [{k}]" for k in ("profile", "patch", "replace", "cargo-features") if k in m]
if bad: sys.exit("refused manifest key(s): " + ", ".join(bad))
' "$WORK/Cargo.toml" "$CRATE_DIR/Cargo.toml" || die "manifest check failed"
log "manifests: no [profile], [patch], [replace] or cargo-features"

# 2. Dependencies, resolved for the translated configuration: every dependency of rmcp
# must come from crates.io (`cargo tree` prints a source only for a path, git or
# other-registry package), and the pinned crates must have the pinned versions. This
# `cargo tree` writes <work>/Cargo.lock (the copy has none); every later cargo call uses it
# with --locked.
[[ ! -e "$WORK/Cargo.lock" ]] || die "$WORK/Cargo.lock exists before resolution (apply-patches.sh never copies one)"
tree="$(cargo tree --color never "${CONFIG_ARGS[@]}" "${FEATURE_ARGS[@]}" -e normal --prefix none --format '{p}' \
  | sed -e 's/ (\*)$//' -e 's/ (proc-macro)$//' | sort -u)"
foreign="$(awk -v root="rmcp" '$1 != root && / \(/' <<<"$tree")"
if [[ -n "$foreign" ]]; then
  printf '%s\n' "$foreign" >&2
  die "dependencies not from crates.io (path, git or other registry)"
fi
# The same source check over build and dev dependencies too: cargo test (patched-tests.yml)
# also builds the dev-dependencies, so none of them may come from a path, git or other
# registry either (review of PR #9).
alltree="$(cargo tree --color never "${CONFIG_ARGS[@]}" "${FEATURE_ARGS[@]}" -e normal,build,dev --prefix none \
  --format '{p}' | sed -e 's/ (\*)$//' -e 's/ (proc-macro)$//' | sort -u)"
foreign="$(awk -v root="rmcp" '$1 != root && / \(/' <<<"$alltree")"
if [[ -n "$foreign" ]]; then
  printf '%s\n' "$foreign" >&2
  die "build or dev dependencies not from crates.io (path, git or other registry)"
fi
rootline="$(awk '$1 == "rmcp"' <<<"$tree")"
[[ "$rootline" == "rmcp v"*" ($(pwd -P))" ]] || die "unexpected rmcp package(s) in the tree: $rootline"
# Pinned versions are checked on rmcp's own edges (human decision 2026-11-23, S21), in the
# translated configuration: the graph is the normal-edge dependency tree of rmcp for
# FEATURE_ARGS (`cargo tree --prefix depth`, the configuration Charon builds; `cargo metadata` would
# give the workspace-unified graph, with features only other members enable). The version that
# counts is one rmcp reaches through edges whose intermediate packages are all pinned crates
# (rmcp -> hmac -> digest counts; rmcp -> oauth2 -> sha2 does not). Each pinned crate must have
# exactly one such version, equal to the pin (so it must be present). Other versions used only by
# other crates (the Phase 2 features bring oauth2 with sha2 0.10, digest 0.10, base64 0.22) are
# logged and allowed: no translated target calls them, and the models describe only the versions
# rmcp uses.
deptree="$(cargo tree --color never --locked "${CONFIG_ARGS[@]}" "${FEATURE_ARGS[@]}" -e normal \
  --prefix depth --format '{p}')" || die "cargo tree (depth) failed"
pin_report="$(PINS="${PINNED_DEPS[*]}" python3 -I -c '
import os, re, sys
words = os.environ["PINS"].split(" ")
pins = {words[i]: words[i + 1] for i in range(0, len(words), 2)}
line_rx = re.compile(r"^(\d+)(\S+) v(\S+)")
children, stack, root, allv = {}, [], None, {}
for line in sys.stdin.read().splitlines():
    m = line_rx.match(line)
    if not m:
        sys.exit("unparsed cargo tree line: " + line)
    depth, node = int(m.group(1)), (m.group(2), m.group(3))
    allv.setdefault(node[0], set()).add(node[1])
    del stack[depth:]
    if depth == 0:
        if root is not None or node[0] != "rmcp":
            sys.exit("unexpected root in cargo tree: " + line)
        root = node
    else:
        children.setdefault(stack[-1], set()).add(node)
    stack.append(node)
reach, todo = set(), [root]
while todo:
    for dep in children.get(todo.pop(), ()):
        if dep[0] in pins and dep not in reach:
            reach.add(dep)
            todo.append(dep)
ownv = {}
for name, ver in reach:
    ownv.setdefault(name, set()).add(ver)
bad, none, sep = 0, ["none"], ", "
for name, want in pins.items():
    own = sorted(ownv.get(name, ()))
    other = sorted(allv.get(name, set()) - set(own))
    if own != [want]:
        print(f"BAD {name} on rmcp edges resolves to {own or none}, pinned {want}")
        bad += 1
    else:
        print(f"OK {name} {want}" + (f" (other versions used only by other crates: {sep.join(other)})" if other else ""))
sys.exit(1 if bad else 0)
' <<<"$deptree")" || { printf '%s\n' "$pin_report" >&2; die "pinned dependency check failed"; }
while IFS= read -r line; do
  log "dependency ${line#OK } from crates.io (pinned, on rmcp's own edges)"
done <<<"$pin_report"

# 3. [package.metadata.charon], checked before Charon runs. It may hold only the four
# documented keys, and the three lists must be present and non-empty. The pinned
# Charon's TomlConfig ignores unknown keys (a misspelt key would be dropped silently)
# and also accepts keys that widen the translation (include, start_from_pub,
# extract_opaque_bodies, start_from_if_exists, start_from_attribute, rustc.flags);
# none of them is allowed here.
pkg="$(cargo metadata "${CONFIG_ARGS[@]}" --locked --format-version 1 --no-deps \
  | jq -c '[.packages[] | select(.name == "rmcp")] | if length == 1 then .[0] else error("rmcp package count \(length)") end')"
# Build script: exactly crates/rmcp/build.rs, with the pinned digest.
builds="$(jq -r '[.targets[] | select(.kind | index("custom-build")) | .src_path] | join(" ")' <<<"$pkg")"
[[ "$builds" == "$(pwd -P)/build.rs" || "$builds" == "$CRATE_DIR/build.rs" ]] \
  || die "rmcp build script(s) '$builds', expected crates/rmcp/build.rs"
if command -v sha256sum >/dev/null 2>&1; then got_sha="$(sha256sum build.rs | awk '{print $1}')"
else got_sha="$(shasum -a 256 build.rs | awk '{print $1}')"; fi
[[ "$got_sha" == "$BUILD_RS_SHA256" ]] \
  || die "crates/rmcp/build.rs has sha256 $got_sha, pinned $BUILD_RS_SHA256 (review it, then update BUILD_RS_SHA256)"
log "build script crates/rmcp/build.rs (pinned sha256)"
if [[ "$MODE" == deps ]]; then
  log "dependency checks passed; checked resolution in $WORK/Cargo.lock (use cargo --locked), CARGO_HOME $ISO_CARGO_HOME"
  exit 0
fi
meta="$(jq -c '.metadata.charon' <<<"$pkg")"
[[ "$meta" != "null" && -n "$meta" ]] || die "no [package.metadata.charon] in crates/rmcp/Cargo.toml"
extra="$(jq -c '(keys - ["start_from", "hide_marker_traits", "exclude", "opaque"])' <<<"$meta")"
[[ "$extra" == "[]" ]] || die "[package.metadata.charon] has unexpected key(s) $extra"
for key in start_from exclude opaque; do
  jq -e --arg k "$key" '(.[$k] | type) == "array" and (.[$k] | length) > 0 and all(.[$k][]; type == "string")' \
    <<<"$meta" >/dev/null || die "[package.metadata.charon].$key is missing, empty or not a list of strings"
done
jq -e '(.hide_marker_traits // true) | type == "boolean"' <<<"$meta" >/dev/null \
  || die "[package.metadata.charon].hide_marker_traits is not a boolean"

# 4. Charon. It reads [package.metadata.charon] from ./Cargo.toml.
mkdir -p "$LLBC"
LLBC_FILE="$LLBC/rmcp.llbc"
rm -f "$LLBC_FILE"
set +e
"$CHARON" cargo --preset=aeneas --dest-file "$LLBC_FILE" -- "${CARGO_ARGS[@]}" --locked
rc=$?
set -e
[[ $rc -eq 0 ]] || die "charon exited with $rc"
# jq refuses JSON nested deeper than its parsing limit (256 levels in jq 1.7.1 as shipped with
# macOS; an object counts twice), which the LLBC of a long `match` on string literals exceeds
# (mime_type_of of handler/server/skill_catalog.rs: 182 levels). The top-level fields checked
# below are read once with Python into a small JSON document; jq reads only that (human decision
# SCD3, 2026-12-23, in review). A missing field becomes null there, so the checks below fail on it
# as they did when jq read the LLBC. The file is read as bytes (json.load detects the UTF
# encoding, so the locale does not matter); a file that is not JSON, or whose top level or
# `translated` is not an object, stops the script here.
LLBC_HEAD="$(python3 -I -c 'import json, sys
with open(sys.argv[1], "rb") as f:
    d = json.load(f)
t = d.get("translated", {})
print(json.dumps({"has_errors": d.get("has_errors"), "translated": {k: t.get(k) for k in ("preset", "runtime_checks", "target_information")}}))' "$LLBC_FILE")" \
  || die "cannot read the top-level fields of $LLBC_FILE"
[[ "$(jq -r '.has_errors' <<<"$LLBC_HEAD")" == "false" ]] || die "charon reported errors in $LLBC_FILE"
# The build script ran for the target and printed nothing (no cfg, flag or env directive).
# Old cargo layout: build/rmcp-<hash>/output; the build-dir layout of cargo 1.100
# (since nightly-2026-09-17): build/rmcp/<hash>/run/stdout.
outs=()
while IFS= read -r f; do outs+=("$f"); done \
  < <(find "$CARGO_TARGET_DIR/$TARGET_TRIPLE" \( -path '*/build/rmcp-*/output' -o -path '*/build/rmcp/*/run/stdout' \) -type f 2>/dev/null | sort)
[[ ${#outs[@]} -gt 0 ]] || die "no build-script output of rmcp under $CARGO_TARGET_DIR/$TARGET_TRIPLE"
for f in "${outs[@]}"; do
  [[ ! -s "$f" ]] || { cat "$f" >&2; die "rmcp build script emitted directives ($f)"; }
done

# Charon >= 0.1.324 no longer records its options in the LLBC (translated.options); it keeps only
# the preset and the runtime checks. Charon reads its options from [package.metadata.charon]
# (whose keys are restricted above to start_from, hide_marker_traits, exclude and opaque, so no
# widening option such as include, start_from_pub or extract_opaque_bodies can be set there),
# from the command line fixed by this script, and from no environment variable (CHARON_* is
# refused). That Charon applied the three lists is checked on the translated items after Aeneas
# (step 6, check_charon_settings, lead decision N1 of the Aeneas upgrade). Here: the preset and
# the overflow checks recorded in the LLBC ...
[[ "$(jq -r '.translated.preset' <<<"$LLBC_HEAD")" == "Aeneas" ]] \
  || die "LLBC preset is $(jq -c '.translated.preset' <<<"$LLBC_HEAD"), expected \"Aeneas\""
jq -e '.translated.runtime_checks.overflow_checks == true' <<<"$LLBC_HEAD" >/dev/null \
  || die "LLBC runtime_checks: overflow_checks is not true ($(jq -c '.translated.runtime_checks' <<<"$LLBC_HEAD"))"
# ... and for the fixed target only.
targets="$(jq -c '[.translated.target_information[].key]' <<<"$LLBC_HEAD")"
[[ "$targets" == "[\"$TARGET_TRIPLE\"]" ]] || die "LLBC target information is $targets, expected [\"$TARGET_TRIPLE\"]"
log "LLBC: preset Aeneas, overflow checks on, target $TARGET_TRIPLE"

# 5. Aeneas, into a scratch directory; formal/translation/ is replaced only on success.
OUT="$LLBC/out"
rm -rf "$OUT"
mkdir -p "$OUT"
set +e
"$AENEAS" -backend lean -split-files -emit-json -no-progress-bar \
  -dest "$OUT" -subdir Rmcp "$LLBC_FILE"
rc=$?
set -e
[[ $rc -eq 0 ]] || die "aeneas exited with $rc"

# 5b. Charon applied [package.metadata.charon] (lead decision N1): checked on every item of the
# translation, by its Rust name in translation.json (Aeneas's record of the LLBC items, in
# Charon's name-pattern syntax). A pattern matches a name with the same leading path elements
# (`_` matches any one element), i.e. the item itself and the items below it, as in Charon.
#  - exclude: no translated item matches an exclude pattern;
#  - opaque: every function matching an opaque pattern has no body (is_opaque), and every local
#    (rmcp) function without a body matches an opaque pattern (no body is silently dropped); the
#    same for types and globals, whose opacity is their file (an *External_Template.lean);
#  - start_from: every pattern matches at least one translated item; a `Type::method` pattern
#    (one that reaches items only through the type path of an inherent impl) names exactly one
#    local function, or exactly the functions listed in TYPE_MULTI (review finding TR9); every
#    `module::Type::method` pattern of start_from is such a pattern and no other is (TR16); an
#    impl pattern `{impl Trait for Type}::method` (Charon's form for a trait-impl method: first
#    element, no trait arguments) names exactly one local function, compared with the name's
#    elements from its `{impl ..}` element on, trait arguments dropped (implpath; QD2); an impl
#    pattern `{impl Trait for _}::method` is allowed only when listed in IMPL_MULTI, and names
#    exactly the local functions listed there (implglob: implpath with the type replaced by `_`;
#    B30, the impl for `()`, which no Charon pattern can name otherwise); an impl pattern
#    `{impl Trait for Type}::method` listed in IMPL_MULTI names exactly the local functions listed
#    there (implpath; the several impls of one trait for one type with different trait arguments,
#    which Charon's --start-from cannot tell apart: "does not support trait generics"; V01-V10).
python3 -I - "$OUT/translation.json" "$meta" <<'PY' || die "Charon settings check on the translation failed"
import json, sys
meta = json.loads(sys.argv[2])
tr = json.load(open(sys.argv[1], encoding="utf-8"))
def closes(name, i):
    # A closing bracket at name[i]; the `>` of a fn type's `->` closes nothing (review QR1).
    return name[i] in "}>])" and not (name[i] == ">" and i > 0 and name[i - 1] == "-")
def elems(name):
    out, depth, cur, i = [], 0, "", 0
    while i < len(name):
        if name.startswith("::", i) and depth == 0:
            out.append(cur); cur = ""; i += 2; continue
        c = name[i]
        depth += (c in "{<[(") - closes(name, i)
        cur += c; i += 1
    out.append(cur)
    return out
def matches(pat, name):
    p, n = elems(pat), elems(name)
    return len(n) >= len(p) and all(a == "_" or a == b for a, b in zip(p, n))
items = [(k, d) for k in ("functions", "types", "globals", "trait_decls", "trait_impls") for d in tr.get(k, [])]
errs = []
for d_kind, d in items:
    for pat in meta["exclude"]:
        if matches(pat, d["rust_name"]):
            errs.append(f"excluded by {pat!r} but translated: {d['rust_name']}")
for d in tr.get("functions", []):
    op = [p for p in meta["opaque"] if matches(p, d["rust_name"])]
    if op and not d.get("is_opaque"):
        errs.append(f"opaque by {op[0]!r} but has a body: {d['rust_name']}")
    if d.get("is_local") and d.get("is_opaque") and not op:
        errs.append(f"local function without a body, not in opaque: {d['rust_name']}")
# Types and globals carry no is_opaque: Aeneas emits an opaque one into an External template.
for k in ("types", "globals"):
    for d in tr.get(k, []):
        op = [p for p in meta["opaque"] if matches(p, d["rust_name"])]
        ext = d.get("lean_file", "").endswith("External_Template.lean")
        if op and not ext:
            errs.append(f"opaque by {op[0]!r} but translated with a definition: {d['rust_name']}")
        if d.get("is_local") and ext and not op:
            errs.append(f"local {k[:-1]} emitted as external, not in opaque: {d['rust_name']}")
def canon(name):
    # As in check_output: an inherent impl written in another module than its type.
    e = elems(name)
    for i, x in enumerate(e):
        if x.startswith("{rmcp::"):
            ty = elems(x[1:-1].split("<", 1)[0])
            return "::".join(ty[:-1] + e[i:])
    return name
def typepath(name):
    # `module::Type::method` form of an inherent method `module::{module::Type<..>}::method` of a
    # local type (Charon resolves such a start_from pattern through the type; X01-X75).
    e = elems(name)
    for i, x in enumerate(e):
        if x.startswith("{rmcp::"):
            return "::".join(elems(x[1:-1].split("<", 1)[0]) + e[i + 1:])
    return name
def implpath(name):
    # `{impl Trait for Type}::method` form of a trait-impl method `module::{impl Trait<..> for
    # Type}::method` (Charon accepts an impl pattern only as the first path element and without the
    # trait's generic arguments; Q08, Q09, Q13; human decision QD2): the elements from the first
    # `{impl ..}` element on, with the generic arguments of the trait (before the first ` for `
    # outside brackets) dropped. Brackets are counted as in elems, so the `>` of a fn type's `->`
    # inside a trait argument (`From<fn(u8) -> u8>`) closes nothing (review QR1). The module of
    # the impl is not compared: an impl pattern is module-agnostic, as Charon resolves it, and the
    # exactly-one-local-function check below bounds it (a second impl of the trait for the type
    # anywhere in rmcp fails). Identity when the name has no `{impl ..}` element.
    e = elems(name)
    for i, x in enumerate(e):
        if x.startswith("{impl ") and x.endswith("}"):
            body, out, depth, k = x[6:-1], "", 0, -1
            for j in range(len(body)):
                if depth == 0 and body.startswith(" for ", j):
                    k = j   # the first ` for ` outside brackets
                    break
                if body[j] in "{<[(":
                    depth += 1
                elif closes(body, j):
                    depth -= 1
                elif depth == 0:
                    out += body[j]
            if k < 0:
                return name
            return "::".join(["{impl " + out + body[k:] + "}"] + e[i + 1:])
    return name
def is_impl_first(pat):
    return elems(pat)[0].startswith("{impl ")
def implglob(name):
    # implpath with the implementing type replaced by `_`: the form of an IMPL_MULTI pattern
    # `{impl Trait for _}::method` (Charon's name patterns cannot write the unit type `()`, and
    # the `_` glob of Charon matches no `{impl ..}` element; B30). implpath has dropped the
    # trait's generic arguments, so the first ` for ` of its first element is the one that
    # separates the trait from the type. Identity when the name has no `{impl ..}` element.
    e = elems(implpath(name))
    if not (e[0].startswith("{impl ") and " for " in e[0]):
        return name
    return "::".join([e[0][:e[0].index(" for ")] + " for _}"] + e[1:])
# Impl patterns `{impl Trait for _}::method` that are meant to reach the method of several impls of
# the trait, each listed (as TYPE_MULTI; decision BD2): B30, the impl of IntoContents for `()`, has
# no other Charon pattern; the impls for ContentBlock (B28) and String (B29) have their own entries
# too. Impl patterns `{impl Trait for Type}::method` that reach the impls of one trait for one type
# with different trait arguments, each listed (V01-V10 of mrtr.rs: Charon's --start-from refuses
# trait arguments). The pattern for ServerResult also reaches its twenty `From` impls generated by
# ts_union! in model.rs, which are translated but are not targets.
def _from(arg, ty, mod="rmcp::model::mrtr"):
    return f"{mod}::{{impl core::convert::From<{arg}> for {ty}}}::from"
_m, _sr = "rmcp::model::mrtr::", "rmcp::model::ServerResult"
IMPL_MULTI = {
    "{impl rmcp::model::content::IntoContents for _}::into_contents": [
        "rmcp::model::content::{impl rmcp::model::content::IntoContents for ()}::into_contents",
        "rmcp::model::content::{impl rmcp::model::content::IntoContents for alloc::string::String}::into_contents",
        "rmcp::model::content::{impl rmcp::model::content::IntoContents for rmcp::model::content::ContentBlock}::into_contents"],
    "{impl core::convert::From for rmcp::model::mrtr::CallToolResponse}::from": [
        _from("rmcp::model::CallToolResult", _m + "CallToolResponse"),  # V01
        _from(_m + "InputRequiredResult", _m + "CallToolResponse"),  # V02
        _from("rmcp::model::task::CreateTaskResult", _m + "CallToolResponse")],  # V04
    "{impl core::convert::From for rmcp::model::mrtr::GetPromptResponse}::from": [
        _from("rmcp::model::GetPromptResult", _m + "GetPromptResponse"),  # V05
        _from(_m + "InputRequiredResult", _m + "GetPromptResponse")],  # V06
    "{impl core::convert::From for rmcp::model::mrtr::ReadResourceResponse}::from": [
        _from("rmcp::model::ReadResourceResult", _m + "ReadResourceResponse"),  # V08
        _from(_m + "InputRequiredResult", _m + "ReadResourceResponse")],  # V09
    "{impl core::convert::From for rmcp::model::ServerResult}::from": [
        _from(_m + "CallToolResponse", _sr),  # V03
        _from(_m + "GetPromptResponse", _sr),  # V07
        _from(_m + "ReadResourceResponse", _sr)]  # V10
        + [_from(a, _sr, "rmcp::model") for a in (  # ts_union! in model.rs, not targets
            "rmcp::model::DiscoverResult", "rmcp::model::InitializeResult",
            "rmcp::model::CompleteResult", "rmcp::model::GetPromptResult",
            "rmcp::model::ListPromptsResult", "rmcp::model::ListResourcesResult",
            "rmcp::model::ListResourceTemplatesResult", "rmcp::model::ReadResourceResult",
            "rmcp::model::SubscriptionsListenResult", "rmcp::model::ListToolsResult",
            "rmcp::model::ListSkillsResult", "rmcp::model::skill::GetSkillResult",
            "rmcp::model::ElicitResult", "rmcp::model::task::CreateTaskResult",
            "rmcp::model::task::GetTaskResult", "rmcp::model::CallToolResult",
            _m + "InputRequiredResult", "rmcp::model::task::TaskAckResult",
            "rmcp::model::EmptyObject", "rmcp::model::CustomResult")],
    # The two `From` impls of SamplingContent<T> (O09 From<T>, O10 From<Vec<T>>) and the three of
    # SamplingMessageContentBlock (O20 From<TextContent>, O21 From<String>, O22 From<&str>).
    "{impl core::convert::From for rmcp::model::SamplingContent<T>}::from": [
        "rmcp::model::{impl core::convert::From<T> for rmcp::model::SamplingContent<T>}::from",  # O09
        "rmcp::model::{impl core::convert::From<alloc::vec::Vec<T>> for rmcp::model::SamplingContent<T>}::from"],  # O10
    "{impl core::convert::From for rmcp::model::SamplingMessageContentBlock}::from": [
        _from("rmcp::model::content::TextContent", "rmcp::model::SamplingMessageContentBlock", "rmcp::model"),  # O20
        _from("alloc::string::String", "rmcp::model::SamplingMessageContentBlock", "rmcp::model"),  # O21
        _from("&'_0 str", "rmcp::model::SamplingMessageContentBlock", "rmcp::model")],  # O22
}
def is_impl_glob(pat):
    return elems(pat)[0].endswith(" for _}")
for pat in meta["start_from"]:
    if not any(matches(pat, d["rust_name"]) or matches(pat, canon(d["rust_name"]))
               or matches(pat, typepath(d["rust_name"])) or matches(pat, implpath(d["rust_name"]))
               or (pat in IMPL_MULTI and matches(pat, implglob(d["rust_name"])))
               for _, d in items):
        errs.append(f"start_from {pat!r} matches no translated item")
# An impl pattern (`{impl Trait for Type}::method`, QD2) must name exactly one local function: two
# impls of the same trait for the same type with different trait arguments, or a function of
# another crate only, fail. An IMPL_MULTI pattern must name exactly its listed local functions;
# only local functions are counted, so an impl of another crate is not seen here, but no crate in
# the translation (rmcp and its dependencies) can name an rmcp type, and a dependency's blanket impl
# has a type parameter, not the rmcp type, as its implementing type (review finding VT1c-1).
for pat in meta["start_from"]:
    if is_impl_first(pat):
        key = implglob if pat in IMPL_MULTI and is_impl_glob(pat) else implpath
        hits = sorted({d["rust_name"] for d in tr.get("functions", [])
                       if d.get("is_local") and elems(key(d["rust_name"])) == elems(pat)})
        if pat in IMPL_MULTI:
            if hits != sorted(IMPL_MULTI[pat]):
                errs.append(f"start_from {pat!r} (impl pattern) matches {hits}, "
                            f"expected {sorted(IMPL_MULTI[pat])}")
        elif len(hits) != 1:
            errs.append(f"start_from {pat!r} (impl pattern) matches {len(hits)} local "
                        f"functions, expected exactly one: {hits}")
# `Type::method` start points (review finding TR9): a pattern that reaches items only through
# typepath must name exactly the expected inherent methods: as many local functions whose typepath
# is the pattern itself as listed in TYPE_MULTI (the methods of the same name of several
# instantiations of a generic type, each listed), else exactly one. Another count means the
# pattern also caught another (e.g. a new upstream) method, or none.
es = "rmcp::model::elicitation_schema::"
TYPE_MULTI = {
    es + "EnumSchemaBuilder::with_default": [
        es + "{" + es + "EnumSchemaBuilder<" + es + "SingleSelect>}::with_default",
        es + "{" + es + "EnumSchemaBuilder<" + es + "MultiSelect>}::with_default"],
    es + "EnumSchemaBuilder::build": [
        es + "{" + es + "EnumSchemaBuilder<" + es + "SingleSelect>}::build",
        es + "{" + es + "EnumSchemaBuilder<" + es + "MultiSelect>}::build"],
}
# The `Type::method` patterns are derived from the start_from list itself (review finding TR16):
# no `_` element and a path element before the last that starts with an upper-case ASCII letter
# (a Rust type; modules are lower case). Each must reach items only through typepath: a pattern
# that also matches an item name directly (e.g. a new upstream item of that path) is an error, not
# silently skipped, and so is a pattern that reaches items through typepath only without having
# this form. The count is logged.
def is_type_method(pat):
    e = elems(pat)
    return "_" not in e and len(e) >= 3 and e[-2][:1].isascii() and e[-2][:1].isupper()
expected_type = [p for p in meta["start_from"] if is_type_method(p)]
local_fns = sorted({d["rust_name"] for d in tr.get("functions", []) if d.get("is_local")})
n_type = 0
for pat in meta["start_from"]:
    direct = any(matches(pat, d["rust_name"]) or matches(pat, canon(d["rust_name"])) for _, d in items)
    if is_impl_first(pat):
        continue   # an impl pattern: checked above, never a Type::method pattern
    if direct and is_type_method(pat):
        errs.append(f"start_from {pat!r} (Type::method) also matches a translated item by its own path")
        continue
    if direct:
        continue
    if not any(matches(pat, typepath(d["rust_name"])) for _, d in items):
        continue   # reported above
    if not is_type_method(pat):
        errs.append(f"start_from {pat!r} reaches items only through the type of an inherent impl "
                    "but is not of the `module::Type::method` form")
        continue
    n_type += 1
    hits = [n for n in local_fns if elems(typepath(n)) == elems(pat) and n != pat]
    if pat in TYPE_MULTI:
        if hits != sorted(TYPE_MULTI[pat]):
            errs.append(f"start_from {pat!r} (Type::method) matches {hits}, expected {sorted(TYPE_MULTI[pat])}")
    elif len(hits) != 1:
        errs.append(f"start_from {pat!r} (Type::method) matches {len(hits)} local functions, expected exactly one: {hits}")
for pat in TYPE_MULTI:
    if pat in meta["start_from"] and not any(matches(pat, typepath(d["rust_name"])) for _, d in items):
        errs.append(f"start_from {pat!r} is listed in TYPE_MULTI but matches no translated item")
if n_type != len(expected_type):
    errs.append(f"{n_type} start_from patterns reach their methods through the type path, expected "
                f"{len(expected_type)} (the `module::Type::method` patterns of start_from)")
for e in errs:
    print(f"[aeneas-translate] {e}", file=sys.stderr)
if errs:
    sys.exit(1)
print(f"[aeneas-translate] charon settings applied: {len(items)} translated items; none excluded, "
      f"opaque items bodiless, {len(meta['start_from'])} start_from patterns matched; {n_type} of "
      f"{len(expected_type)} Type::method patterns of start_from name their expected methods "
      "(exactly one each, or the TYPE_MULTI list)")
PY

# 6. Output checks, then install. rsync --delete replaces DEST; as a second guard (besides the
# path checks at the top) DEST must be absent, empty, or hold only an earlier output
# (Rmcp/ and translation.json), so that a wrong path can never delete anything else.
check_output "$OUT" "$CRATE_DIR/Cargo.toml"
if [[ -d "$DEST_C" ]]; then
  others="$(find "$DEST_C" -mindepth 1 -maxdepth 1 ! -name Rmcp ! -name translation.json -print | head -5)"
  [[ -z "$others" ]] || die "RMCP_TRANSLATION_DEST ($DEST_C) holds files that are not a translation output: $others"
elif [[ -e "$DEST_C" ]]; then
  die "RMCP_TRANSLATION_DEST ($DEST_C) is not a directory"
fi
mkdir -p "$DEST_C"
rsync -a --delete --checksum "$OUT/" "$DEST_C/"
log "translation written to $DEST"
# The metaprogramming-word pin of lean_guard.py (formal/trusted/translation-pins.txt; S21) is tied
# to the sha256 of Funs.lean. Report whether the new output still matches it: a mismatch is not an
# error here, but lean-guard.sh sources will apply the strict rule until the pin is updated in a
# reviewed PR.
pins="$ROOT/formal/trusted/translation-pins.txt"
[[ -z "${RMCP_NO_PATCHES:-}" && "${RMCP_TARGET_SET:-all}" == all ]] || pins=/dev/null/none  # linkage run: no pin note
dest_c="$(canon_path "$DEST")"
if [[ -f "$pins" && -f "$dest_c/Rmcp/Funs.lean" ]]; then
  want="$(awk '$1 == "file" && $2 == "translation/Rmcp/Funs.lean" { print $4 }' "$pins")"
  got="$(sha256sum "$dest_c/Rmcp/Funs.lean" 2>/dev/null || shasum -a 256 "$dest_c/Rmcp/Funs.lean")"
  got="${got%% *}"
  if [[ "$want" == "$got" ]]; then
    log "Funs.lean matches its pin in formal/trusted/translation-pins.txt"
  else
    log "note: Funs.lean sha256 $got differs from the pin ($want); update formal/trusted/translation-pins.txt in a reviewed PR"
  fi
fi
