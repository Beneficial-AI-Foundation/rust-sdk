# Decisions and archive

The human and lead decisions that other files cite by ID, and where the archived history
documents are. The review rules that bound what a statement may say about the `opaque`
constants (the clock rule, T4, P1, R1, T1, the UTF-8 premise, the float rule, the serde
outcomes) are in [`TRUSTED_BASE.md`, "Review rules"](TRUSTED_BASE.md#review-rules).

## Human decisions cited elsewhere

| ID | Decision |
|---|---|
| D2 | The `request_state_wire` refactor is translation patch 01 on upstream, not a change of the SDK source; Phase 1 linkage is `patch-01`. |
| H1 | One translated configuration with the widened feature list. |
| H2 | Aeneas `toStr` native-code axioms allowed when locked (none remain since the Aeneas upgrade). |
| H3 | Boundary tests from upstream tests; a test-only patch 02 for uncovered cases. |
| H4 | `opaque` entry for the type `rmcp::transport::auth::AuthorizationManager`. |
| H5 | Project owner and budget: **open**. |
| H6 | The T05/T06 method lists are the union of the method names in the official MCP `schema.ts` of the five known versions; core protocol only (extensions out of scope). |
| H7 | T05/T06 are stated as "in the core list and not in `codeOmits`"; the gap is a bug. |
| H8 | A01–A03: blocking all of `64:ff9b:1::/48` is intended; `240.0.0.0/4` not blocked is a bug; other special-purpose ranges were a scope note, now partly recorded as H11. |
| H9–H16 | Bugs recorded in the A04–A10 specification cycle (2026-11-27), see [`FINDINGS.md`](FINDINGS.md) "Bugs found"; H9 to be reported privately before publication. |
| H17–H18 | Bugs recorded in the G01–G04 specification cycle (2026-11-27), see [`FINDINGS.md`](FINDINGS.md) "Bugs found"; low severity, may be public. |
| T4, P1, R1, T1 | The `proxyEnvValues` rules under [`TRUSTED_BASE.md`](TRUSTED_BASE.md) "Review rules". |
| AD1–AD8 | Translation patch 06 (`auth.rs` A04–A10, 2026-11-26 and 2026-11-27): the `check_*` helpers and the private `IssuerError` mirror are the verified targets, the `validate_*` wrappers unverified glue, A04 linkage `patch-06` (AD1); the moved tracing events keep `target: "rmcp::transport::auth"` (AD2); `#[allow(clippy::nonminimal_bool)]` for `!(a == b)` (AD3); seven new `opaque` constants, `str::trim` exact (AD4); boundary tests for the rewritten paths in patch 02 (AD5); `#[allow(clippy::enum_variant_names)]` on `IssuerError` (AD6); the `issuer_url` panic above `u32::MAX` bytes stays a stated exception, with a premise in A09 (AD7); the `Url::join` drive-letter panic likewise, with an `http`/`https` base premise in A07 (AD8). |
| GD1–GD3 | Translation patch 07 (`mcp_headers.rs` G01–G04, 2026-11-27): adopted as drafted with an opaque `prim` module and the quote workaround (GD1); exact models: byte-level control test, Base64 by alphabet renaming, buffer guard kept (GD2); boundary tests in patch 02 (GD3); lead decision: the identity model of `Option::copied` is allowed although its Lean type merges `Option<&T>` and `Option<T>` (its value does not depend on which). |
| XD1–XD8 | Translation patch 08 (`elicitation_schema.rs` X01–X75, 2026-11-28): adopted as drafted with an opaque `prim` module, the `BTreeMap`, `String` order, `Vec` default and `Iter::all` models, and `<str as Debug>::fmt` as a total model (XD1); the linkage check extended so that targets no hunk touches are `ORIGINAL` (XD2, XD5–XD7; see [`TOOLCHAIN.md`](TOOLCHAIN.md) "The linkage check"); `F64`/`F32` as opaque carriers and `autoImplicit = false` for `Rmcp` (XD3); the suspected Rust bugs recorded as H19–H23 (XD4); 7 boundary tests in patch 02 (XD8). |
| XD9 | `autoImplicit = false` also for `RmcpExternal`, the hand-written trusted models (2026-11-28), raised by the final translation review. |
| YD1–YD6 | Translation patch 09 (`meta.rs` Y01–Y27, 2026-11-29): serde models as drafted — `Value`/`Number` mirrors, exact models for `NumberOrString`, `LoggingLevel`, `ProtocolVersion`, 5 opaque outcomes with round trips only as premises under the "Serde outcomes" rule (YD1); patch 09 adopted with a token-wise instance-head comparison in the linkage check (lexer tokens, comments dropped, string literals exact; YD2); `insert_extension` and `static_empty` not targets (YD3); suspected behaviours S1–S4 classified after the proofs (YD4; S5 added at the specification stage, all five classified by YS2); String Ord's `min` accepted through the "projected by nothing" linkage branch (YD5); the translated-configuration probe committed and run in CI (YD6). |
| YS1–YS2 | Specification of the `_meta` helpers (2026-11-29): the 44 statements and `Defs/Meta.lean` signed off after 4 review rounds (YS1; weakest map form as XS1, `knownVersions`/`ProtocolVersionDecodes` in `proofs/Proofs/Defs/Meta.lean` as XS3); S1–S5 (byte-order version comparison, a stored `""` version present, the opaque capabilities check, the `{"debug": null}` log level, floats through `f64IntegralToI64`) are recorded behaviours, not bugs (YS2). |
| QD1–QD3 | Translation patch 10 (`task.rs` Q01–Q16, 2026-11-29): `rmcp::model::mrtr::InputRequest` as an opaque type over an opaque carrier, with the linkage check allowing exactly that SDK type (QD1); patch 10 for the unescaped-quote Aeneas bug, with `#[allow(clippy::redundant_closure)]`, and trait-impl start points `{impl Trait for Type}::method` checked to name one local function (QD2); scope Q01–Q16, the `Deserialize` `resultType` checks and the small `ResultType` extras not covered (QD3); lead decision QR4: the Q01/Q02 statements quantify over the caller's `Into` instance (caller-code premises, no `From<&str>` model). |
| QS1–QS2 | Specification of the task model (2026-11-29): the 28 statements and `Defs/Task.lean` signed off after 4 review rounds, the internal-only definitions moved to `proofs/Proofs/Defs/Task.lean`, bodies unchanged and docstrings updated to the post-move wording (QS1; restatement layout variant of formal/CONTRIBUTING.md "Spec files"; Q08/Q09, on the private `DetailedTaskWire`, internal by the private-function rule); S1 is bug H24 and S5 bug H25 (low severity), S2, S3, S6 recorded behaviours, S4, S7 serde, not covered (QS2). |
| XS1–XS5 | Specification of the elicitation schema builders (2026-11-28): no sortedness premise on caller-supplied maps, sortedness carried as an implication, exact-entry corollaries for `property`/`required_property` (XS1); a statement may say a value holding floats is moved unchanged (XS2, see [`TRUSTED_BASE.md`](TRUSTED_BASE.md) "Review rules", "The float rule"); definitions used only by internal statements in `proofs/Proofs/Defs/ElicitationSchema.lean` (XS3); `with_required` and the enum-schema property helpers are recorded behaviours, not bugs (XS4); H20 also covers `mark_required` with a name that is not (yet) a property, which fails only if no property of that name exists when `build` runs (XS5). |
| XS6 | Sign-off of the elicitation schema builders (2026-11-28): the spec owner (Hoang Le Truong) signed off the 109 statements X01–X75 (86 top-level in `specs/Specs/Model/ElicitationSchema.lean`, 23 in `proofs/Proofs/Internal/Model/ElicitationSchema.lean`) and both definition files (`specs/Defs/ElicitationSchema.lean`, `proofs/Proofs/Defs/ElicitationSchema.lean`); proofs and restatements completed 2026-11-28. |
| XS7 | Elicitation bugs (2026-11-29): H19, H20, H22 and H23 are confirmed bugs; H21 (the single setters `min_length`, `max_length`, `minimum`, `maximum` and the defaults accept `min > max` and a default outside the range, while `with_length`/`with_range` reject the bounds) is a recorded behaviour, not a bug, as it does not contradict the "Set …" documentation; its number is not reused. The signed-off theorem docstrings keep their H21 wording. |
| G spec | G01–G04 specification cycle (2026-11-27 and 2026-11-28): the main specs keep the exact premises (E), (U), (D) with plain corollaries, and the conditional UTF-8 premise (U) of G04 is an approved exception to the UTF-8 rule (i) (see [`TRUSTED_BASE.md`](TRUSTED_BASE.md) "Review rules"); CD1 (unneeded wrap accepted) is H17, CD7 (list characters bare) is H18; CD2 (bare value the encoder would wrap accepted) is a note, recorded in H17 as its second cause; CD3 (encoder stricter than RFC 9110) and CD4 (case-sensitive sentinel, strict padded standard Base64) are intended, matching SEP-2243; CD5 (error text "not valid Base64" for a non-UTF-8 payload) and CD6 (empty value sent as an empty header) are notes. Signed off 2026-11-28. |
| AU1–AU4 | Aeneas upgrade of 2026-11-29: pin `nightly-2026.11.28-b434e6e`, the first of the two release tags of commit `b434e6e8`, whose Lean-library archive Lake downloads, with its digests in `trusted/aeneas-bundle.sha256` (AU1); accept Charon `0.1.329` and Rust `nightly-2026-11-25` with a full re-check of every `rust-src` citation of the external models and of the modelled behaviour behind it, which found no behaviour change (AU2, record in `trusted/evidence/README.md`); the renames forced by the new standard library (`alloc::sync::Arc` moved to `alloc::rcs::arc::Arc`, the allocator bound `AllocatorNightly` of `From<Vec<T>> for Arc<[T]>`, and the generated names of nine closure instances) are meaning-preserving and re-signed as a batch (AU3); clippy on `nightly-2026-11-25` flags one `redundant_closure` from patch 05, allowed there with `#[allow(clippy::redundant_closure)]` on `proxy_host` (a function item breaks Aeneas; translation unchanged) (AU4). |
| N1, N5, N8, N9, N10, N11 | Lead decisions of the Aeneas upgrade of 2026-11-24: Charon options checked through `translation.json` (N1), native lock empty (N5), four std models moved to the Aeneas library (N8), model citations re-checked (N9), `--wfail` build gate with an empty allowlist (N10), kernel replay with `Lean.Kernel.Environment.replay` (N11). |

## Archive

The project's history documents were removed from the tree and remain in git history at commit
`9047c72`. Read one with `git show 9047c72:<path>` (or list a directory with
`git ls-tree -r --name-only 9047c72 <path>`):

- `docs/MCP_SDK_Verification_Master_Plan_EN.md`: the master plan;
- `formal/docs/STATUS.md`: the dated status log (per-step results, review rounds, decisions);
- `formal/docs/board.yaml`: the task board;
- `formal/docs/functions/*.yaml`: the per-function records (translation, spec, linkage, proof);
- `formal/trusted/evidence/differential/`: the differential checks (`rdiff`, `metadata-resolver`);
- `formal/trusted/evidence/linkage-scan/` and `formal/trusted/evidence/linkage-elab/`: the
  negative controls of the linkage check (steps 4 and 5);
- `formal/trusted/issues/`: issue notes (e.g. `aeneas-serde-ser-mutual-traits.md`, the R16–R17
  blocker).

The contributor guides formerly in `docs/` (`VERIFICATION.md`, `WORKFLOW_AND_PR_GUIDE.md`,
`STYLE_GUIDE.md`, `REVIEWER_GUIDE.md`, `AI_PR_REVIEW_QUESTIONS.md`) are merged into
[`CONTRIBUTING.md`](../CONTRIBUTING.md) and the files of this directory; the originals are at the
same commit. Citations elsewhere of the form "plan Section N", "STATUS.md "…"", a step ID (S01–S37)
or an evidence file "(git history at 223ff12)" refer to these archived documents (older evidence is
at commit `223ff12`).
