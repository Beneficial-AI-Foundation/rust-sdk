/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Model.Annotated

@[expose] public section

/-!
# Public API of `crates/rmcp/src/model/annotated.rs`: annotations (AN01–AN05)

The 9 top-level statements of `annotated.rs`, signed off by the spec owner (Hoang Le Truong) on
2026-12-06 and proved in `formal/proofs/Proofs/Model/Annotated.lean`; the 3 that name the
intermediate AN03 `Annotations::with_timestamp` are restated in
`formal/proofs/Proofs/Internal/Model/Annotated.lean`, and the 10 model lemmas are proved, not
restated, in `formal/proofs/Proofs/External/Chrono.lean`. The theorem docstrings are the signed-off
text, except that the chrono version of the citations in AN04's and AN03's became 0.4.46 (decision
CP1, 2026-12-11; the cited lines are the same in 0.4.45 and 0.4.46) and that AN03's call by AN04 is
cited by function name (owner decision CP1F-6 of 2026-12-11), and keep their pre-classification
labels: AN02's, in this file, "recorded behaviours ANR1, ANR2" (ANR1 is now bug H65), and AN03's, in
`formal/proofs/Proofs/Internal/Model/Annotated.lean`, "recorded behaviour ANR4" (ANR4 is now bug
H66). This module docstring is the signed-off one (decision ANS1), brought up to date at
incorporation: the title, this status paragraph, the pointer to `formal/docs/DECISIONS.md` in the
decisions paragraph, the word "draft" removed after the `Defs` path, "drafted" changed to "stated"
in the clock rule, the classification of ANR1–ANR7 (decision ANS2; with the bug labels in the ANR1,
ANR2 and ANR4 bullets and in "Not covered"), the wording of the count of model lemmas, the place
where (K) is defined and the Provenance section (replacing the draft's closing note); then, by the
spec owner's decision of 2026-12-06, the `:60` text of ANR4 (in its bullet, the list of
Rust-evidenced facts and "Not covered"); then the dependency pins SJ1 (citations; the probe re-run
of 2026-12-07) and CP1 (citations; CP1b, the wasm branch; the probe re-check of 2026-12-11); then
the call of AN03 cited by function name instead of a line of `Rmcp/Funs.lean` (owner decision CP1F-6
of 2026-12-11), here and in AN03's theorem docstrings, and the bodies and the `serde_json`
dev-dependency cited by name instead of lines of `Rmcp/Funs.lean` and of this repository's
`crates/rmcp/Cargo.toml` (owner decision CP1F-6 of 2026-12-11, which covers these citation-only
edits); then the dependency pin SJ2 (citations, 2026-12-31).

The five targets of `crates/rmcp/src/model/annotated.rs` at upstream `7caec76` (human decisions
AND1–AND7c of 2026-12-06, `formal/docs/DECISIONS.md`), in Rust source order: AN05 the derived
`Default for Annotations` (line 13), AN01 `Annotations::with_audience` (lines 48–51), AN02
`with_priority` (53–56), AN03 `with_timestamp` (59–62, doc comment line 58) and AN04
`with_timestamp_now` (65–67, doc comment line 64). Line ranges are those of the `Source:` lines of
`Rmcp/Funs.lean`; all five are `ORIGINAL` (no translation patch), so these are the upstream lines.
Translated configuration: `x86_64-unknown-linux-gnu`, the feature list of plan Section 15 (human
decision H1). Not targets: `Annotations::for_resource` (lines 36–46; its assertion compares an
`f32`, float rule, AND2), the derived `Debug`, `Clone`, `PartialEq`, `Serialize` and `Deserialize`
(line 13) with their serde attributes (lines 14, 18, 20–24, 26), the `schemars::JsonSchema` derive
(line 15), upstream's `mod tests` (lines 70–123), and `model/extension.rs` (AND1).

Decisions of this specification stage (`formal/docs/DECISIONS.md`): ANSD1 (lead: keep the
corollary `with_audience_vec_new`; the model lemmas go to
`formal/proofs/Proofs/External/Chrono.lean`; the `Defs` value is named `utcNow`; no compositions
beyond those listed), ANSD2 (human: a `_spec` for each of the nine other chrono externals), ANSD3
(lead: the setters-on-`Default` compositions, recorded behaviour ANR7, `Source:`-line citations),
ANSD4 (lead: `to_rfc3339_spec` generic over the instance, with an equation premise on `fix`), ANSD5
(lead: that premise kept), ANSD6 (lead: `to_rfc3339_spec` carries no `@[step]`) and ANSD7 (lead:
binders `_local`, `_utc`, `_state` — the exact Rust parameter names; `local` is a Lean keyword).

Definitions used: `Defs.Annotated.utcNow` (`formal/specs/Defs/Annotated.lean`; name: lead
decision ANSD1), the value of the `Utc::now` model, used only by AN04 and the step lemma
`chrono.offset.utc.Utc.now_spec` (human decision AND7b), and the opaque `ExtModel.rfc3339` of the
trusted base (AND3), of which no statement states a law (AND7).

A statement `f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking and that
its result satisfies `P` (plan Section 3). No target has a failing path in the model (no `fail` in
the bodies of the five `model.annotated.Annotations` definitions in `Rmcp/Funs.lean`; the external
models they reach, `Option::default`, `DateTime::to_rfc3339`, `Offset::fix` of `Utc` and `Utc::now`,
all return `ok`), so there is no `_fail` companion. No restated statement has a premise, so each
premise set is trivially satisfiable; each postcondition is an equality that pins the result.

**(K)** in this file means exception (K) of the `request_state.rs` table of `formal/specs/README.md`
(an inherited exception, not a premise: the system clock is before 1970 or outside chrono's range,
where `Utc::now` panics) together with the stated exception "Clock" of
`formal/docs/TRUSTED_BASE.md`. (Other tables of that index use the letter (K) for other premises;
the `annotated.rs` section of the index, "`Annotations` builders, top-level public API", defines (K)
for these statements.)

## Statements

| ID | Statement | Kind | Guarantee | Premises | Place |
|---|---|---|---|---|---|
| AN05 | `Insts.CoreDefaultDefault.default_spec` | function | every field `None` | none | Specs |
| AN01 | `with_audience_spec` | function | `audience := Some(audience)`, others kept (ANR3, ANR7) | none | Specs |
| AN02 | `with_priority_spec` | function | `priority := Some(priority)`, unchecked (ANR1, ANR2, ANR7) | none | Specs |
| AN03 | `with_timestamp_spec` | function | `last_modified := Some(rfc3339 ts.dtUtc 0)` (ANR4, ANR5, ANR7) | none | Internal |
| AN04 | `with_timestamp_now_spec` | function | `last_modified := Some(rfc3339 utcNow.dtUtc 0)` (ANR6) | none (clock: one reading; (K)) | Specs |
| AN01 | `with_audience_vec_new` | corollary | `with_audience(vec![])` gives `Some([])`, not `None` (ANR3) | none | Specs |
| AN01 ∘ AN01 | `with_audience_with_audience` | composition | later call replaces | none | Specs |
| AN02 ∘ AN02 | `with_priority_with_priority` | composition | later call replaces | none | Specs |
| AN03 ∘ AN03 | `with_timestamp_with_timestamp` | composition | later call replaces | none | Internal |
| AN05 then AN01 | `with_audience_default` | composition | `{Some(audience), None, None}` | none | Specs |
| AN05 then AN02 | `with_priority_default` | composition | `{None, Some(priority), None}` | none | Specs |
| AN05 then AN03 | `with_timestamp_default` | composition | `{None, None, Some(rfc3339 ts.dtUtc 0)}` | none | Internal |
| — | `chrono.offset.utc.Utc.now_spec` | step lemma (model) | the model returns `Defs.Annotated.utcNow` | none | External, not restated |
| — | `chrono.datetime.DateTime.to_rfc3339_spec` | lemma (model), no `@[step]` (ANSD6) | `rfc3339 self.dtUtc off`, `off` the instance's `fix` | `fix` returns `ok off` (ANSD4, ANSD5) | External, not restated |
| — | `chrono.offset.utc.Utc.Insts.ChronoOffsetOffset.fix_spec` | step lemma (model) | the offset `0` | none | External, not restated |
| — | `chrono.offset.utc.Utc.Insts.CoreCloneClone.clone_spec` | step lemma (model) | the value itself | none | External, not restated |
| — | `chrono.offset.utc.Utc.Insts.CoreFmtDebug.fmt_spec` | step lemma (model) | `(Ok(()), f)`; total, not exact (no `Z`) | none | External, not restated |
| — | `chrono.offset.utc.Utc.Insts.ChronoOffsetTimeZoneUtc.from_offset_spec` | step lemma (model) | `Utc` | none | External, not restated |
| — | `….ChronoOffsetTimeZoneUtc.offset_from_local_date_spec` | step lemma (model) | `LocalResult::Single(Utc)` | none | External, not restated |
| — | `….ChronoOffsetTimeZoneUtc.offset_from_local_datetime_spec` | step lemma (model) | `LocalResult::Single(Utc)` | none | External, not restated |
| — | `….ChronoOffsetTimeZoneUtc.offset_from_utc_date_spec` | step lemma (model) | `Utc` | none | External, not restated |
| — | `….ChronoOffsetTimeZoneUtc.offset_from_utc_datetime_spec` | step lemma (model) | `Utc` | none | External, not restated |

12 restated statements (5 function statements, 1 corollary, 6 compositions; 9 top-level, 3 internal)
and 10 unrestated model lemmas, proved in `formal/proofs/Proofs/External/Chrono.lean` (file: lead
decision ANSD1; "External" above; human decisions AND7b for `now_spec` and ANSD2 for the other
nine), nine of them step lemmas (`to_rfc3339_spec` is not one, ANSD6).

## Placement (top-level rule, `formal/CONTRIBUTING.md`, "Spec files"; decision MHD9)

The only call of a target from another translated body is AN03 `with_timestamp` from AN04
`with_timestamp_now` (in the body of `model.annotated.Annotations.with_timestamp_now` in
`Rmcp/Funs.lean`, upstream line 66). AN03 is therefore intermediate: its statement and the two
compositions that name it go to `formal/proofs/Proofs/Internal/Model/Annotated.lean`. AN05, AN01,
AN02 and AN04 are top-level: `formal/specs/Specs/Model/Annotated.lean` (a new spec file, one per
Rust source file), with the four compositions and the corollary that name only them. AN04's
statement names no intermediate function: its conclusion is written through `Defs.Annotated.utcNow`
and `ExtModel.rfc3339` (human decision AND7b), so it stays top-level. Restatement names
`Theorems.annotated.Annotations.<name>`, `<name>` the spec theorem's name without `_spec`
(`Insts.CoreDefaultDefault.default_spec` becomes `Insts.CoreDefaultDefault.default`; the
compositions keep their names, e.g. `Theorems.annotated.Annotations.with_audience_default`).

## Compositions (lead decision ANSD3)

The three later-call-replaces compositions follow decision MHD11 of `model.rs` (each setter gets a
composition stating that a later call replaces an earlier value) as precedent; the three
compositions of a setter on `Default` (`with_*_default`) are this cycle's lead decision ANSD3.

## Clock rule (human decisions AND7, AND7a, AND7b, AND7c)

Only AN04 `with_timestamp_now_spec` (and its restatement) and the step lemma
`chrono.offset.utc.Utc.now_spec` mention `with_timestamp_now`, `Utc::now` or `Defs.Annotated.utcNow`
(a mention of `nowMs` and `nowSubmilliNanos`). None of the other nine model lemmas mentions them.
Hence no composition of AN04 with another setter or with `Default` is stated (and no composition
beyond those listed, lead decision ANSD1), and none relates two calls. No statement states a law of
`ExtModel.rfc3339`; `to_rfc3339_spec` concludes only the model's exact result.

## Recorded behaviours (ANR1–ANR7, classified by the spec owner, decision ANS2)

ANR1 and ANR4 are the low-severity bugs H65 and H66; ANR2, ANR3, ANR5, ANR6 and ANR7 are recorded
behaviours, not bugs (`formal/docs/FINDINGS.md`).

Stated as the code behaves. Four kinds of fact cannot be Lean statements: text facts about `rfc3339`
(no law of `rfc3339`, AND7), serde facts (the serde impls are not targets), facts about code that is
not a target (`for_resource`, AND2; field assignment; `take`) and clock facts beyond the model's one
reading (clock rule, AND7–AND7c; exception (K)). So ANR2, ANR4 (the signed years of H66 and the
`:60` text), part of ANR3, the `Deserialize` part of ANR5 (strings kept verbatim; upstream tests,
`annotated.rs` lines 81–85 and 106–110), the wall-clock reading of ANR6 (a fresh `SystemTime::now()`
per call, not monotonic; chrono `offset/utc.rs` lines 95–99) and its panic, the `for_resource` and
receive-side parts of ANR1 and the other routes of ANR7 except `Default` (AN05), which is a Lean
statement, are Rust-evidenced only: by the pinned sources cited and the patch-02 and upstream tests
named. "Probe" means a scratch binary outside the repository (`serde_json = "=1.0.154"`,
`chrono = "=0.4.45"`, run 2026-12-06, re-run with `serde_json = "=1.0.157"` on 2026-12-07 with the
same results; not a patch-02 test); it only corroborates the sources. Its chrono facts (the
`MIN_UTC`/`MAX_UTC` and signed-year texts, their rejection by `parse_from_rfc3339` and the `:60`
leap text) were checked again with `chrono = "=0.4.46"` on 2026-12-11 with the same results, by a
new scratch probe (review of CP1; the source of the original probe is not kept).

- **ANR1** `with_priority` stores any `f32` with no check. NaN, `±inf` and values outside
  `0.0..=1.0` are stored, where `for_resource` (not a target, AND2; lines 36–46, the `assert!` at
  lines 37–40, documented at 33–35) panics; `-0.0` is accepted by both
  (`(0.0..=1.0).contains(&-0.0)` is true, as `-0.0 == 0.0`). Evidence: AN02 (whole-value equality,
  float rule); patch 02 `an_with_priority` (each of these values, bits kept). The bound: the SDK's
  generated schema (`crates/rmcp/tests/test_message_schema/`
  `server_json_rpc_message_schema_current.json`, `Annotations.priority`, lines 59–65: type `number`
  or `null`, format `float`) states no bound; the inclusive bound `0` to `1` comes from the MCP
  specification, of which no copy is pinned in this repository. Agent safety: the builder gives a
  malicious server no new capability (it can send any JSON); it matters for an honest server that
  passes a computed value unchecked. On the receive side rmcp accepts unchecked any JSON number that
  serde_json reads as a finite `f64` (`json_float::option_f32`, `serde_impl.rs` lines 38–43, no
  range check; ANR2 for numbers too large for `f32`). In the translated configuration (serde_json
  1.0.158 without its `float_roundtrip` and `arbitrary_precision` features) numbers far beyond `f64`
  are rejected by serde_json's parser with `NumberOutOfRange` (`de.rs`: e.g. `1e400` at line 664 and
  `2e308` at line 652, exponents beyond `i32` at line 867; `as_f64` is then total, `number.rs` lines
  163–168, so `to_f64` does not fail). Near `f64::MAX` this parser (`f64_from_parts`, `de.rs` lines
  639–672) is not correctly rounded and errs in both directions. Examples (probe, ANR2):
  `1.7976931348623158e308` (above `f64::MAX`, which a correctly rounded parser rounds to `f64::MAX`)
  and `1.797693134862315649e308` (below `f64::MAX`) are rejected at line 652, while
  `1.79769313486231581e308` (which a correctly rounded parser rounds to infinity) is read as
  `f64::MAX` and narrows to `Some(inf)`. Cargo unifies features: a build in which any crate enables
  `arbitrary_precision` has it on in rmcp too, and rmcp's own test build does (dev-dependencies, the
  `serde_json` entry with `arbitrary_precision` in `crates/rmcp/Cargo.toml`, lines 241–243 at
  upstream `7caec76`). Such a build behaves differently: numbers far beyond `f64` are rejected by
  `to_f64` (`serde_impl.rs` lines 18–24; comment lines 19–20), and the outcomes near `f64::MAX`
  differ (probe built with the feature: the first two examples read as `Some(inf)`, the third is
  rejected). Upstream tests (`serde_impl.rs`, `mod test` at line 501, its `mod json_float` at line
  888): `fields_read_every_spelling` and `decimal_narrows_to_the_nearest_f32` (lines 931–975; a
  number is read and narrowed to the nearest `f32`) and `fields_reject_anything_but_a_finite_number`
  (lines 1025–1045; `1e400` and a string rejected). They build with the dev-dependencies, so
  `arbitrary_precision` is on and the `1e400` case backs only the `to_f64` branch; no repository
  test covers the parser branch of the translated configuration. The received priority is never NaN
  (JSON has no NaN) but can be `±inf` (ANR2). So a host that ranks context by priority must clamp it
  (which also maps the `±inf` of ANR2 to the bounds; unclamped arithmetic can turn an infinite
  priority into NaN, e.g. `inf - inf`) or ignore it: a server can claim e.g. `2.0` or `-1.0` to push
  its content ahead of (or behind) others. The spec owner classified it as bug H65 (ANS2).
- **ANR2** a non-finite priority serializes as `"priority": null` (serde_json 1.0.158 `ser.rs` lines
  155–166, `serialize_f32` writes `null` for NaN and `±inf`; `value/from.rs` lines 42–44, the same
  for `Value`; the field is `Some`, so `skip_serializing_if = "Option::is_none"`, `annotated.rs`
  line 23, does not skip it), and `null` deserializes back to `None`: the field's deserializer
  `json_float::option_f32` (`annotated.rs` line 22; `serde_impl.rs` lines 38–43) reads
  `Option<Number>` through `option_f64` (lines 30–36), `null` giving `None`, and narrows the parsed
  `f64` with `value as f32` (line 42), which rounds to the nearest `f32` (ties to even) and gives
  `±inf` on overflow (the rule of the Rust Reference, "Numeric cast", `f64` to `f32`; the bound
  below follows from IEEE 754 rounding, not from the Reference). The result is `±inf` exactly for an
  `f64` of magnitude at least `2^128 − 2^103` (about `3.4028236e38`, the midpoint between `f32::MAX`
  and `2^128`; the midpoint itself is a tie and rounds away from `f32::MAX`, whose significand is
  odd). The bound is on the parsed `f64`: serde_json first turns the decimal into an `f64` (`de.rs`
  lines 639–672; an integer beyond `u64` through `parse_long_integer`, lines 714–738), so a wire
  number slightly below the midpoint can parse to the midpoint and become infinite, e.g.
  `340282356779733661637539395458142568447` (the midpoint minus 1). So `Some(NaN)` and `Some(±inf)`
  do not round-trip, and a wire number read as an `f64` that large becomes infinite:
  `{"priority": 1e39}` deserializes to `Some(inf)`, which re-serializes as `{"priority":null}` and
  then reads as `None`. An `f64` above `f32::MAX` and below the midpoint narrows to `f32::MAX`.
  Without `arbitrary_precision`, serde_json 1.0.158 writes `f32::MAX` as `3.4028235e+38`
  (`serialize_f32`, `ser.rs` lines 155–166; `write_f32`, lines 1691–1698, through `zmij`), and a
  `Value` built by `to_value` holds `f32::MAX as f64` (`value/ser.rs` lines 151–153, `value/from.rs`
  lines 42–44, `Number::from_f32` at `number.rs` lines 323–339), which is written
  `3.4028234663852886e+38` (`Value`'s `Serialize`, `value/ser.rs` line 20; `Number::serialize`,
  `number.rs` lines 379–389; `serialize_f64`, `ser.rs` lines 169–180; `write_f64`, lines 1716–1723);
  both read back as `f32::MAX`. With `arbitrary_precision` (ANR1) `from_f32` keeps `zmij`'s text of
  the `f32` (`number.rs` lines 330–333), so a `to_value` result is written `3.4028235e+38` (probe).
  The doc comment of `json_float` (`serde_impl.rs` lines 11–13) says its deserializers reject NaN
  and infinities, but line 42 turns a finite `f64` of magnitude at least the midpoint (e.g. `1e39`)
  into `Some(±inf)` (the comment at line 41 describes the narrowing); the spec owner counts this
  narrowing as part of bug H65 (ANS2). The derived `PartialEq` makes annotations with a NaN priority
  unequal to themselves (patch 02 `an_with_priority`, `assert_ne!(a, a.clone())`). Evidence: the
  sources above and patch 02 `an_with_priority` (the stored NaN and `PartialEq`); no patch-02 test
  of the serde path. Upstream test `optional_fields_read_absent_as_none` (`serde_impl.rs`,
  `mod test`, `mod json_float`, lines 977–1017) backs `null` (and an absent field) reading as
  `None`; no repository test, in either configuration, covers the serialization of a non-finite
  priority as `null`, `1e39` reading as `inf`, or the `f32::MAX` texts (rmcp's own tests build with
  `arbitrary_precision`, ANR1). Probe (corroboration): NaN, `inf`, `-inf` each give
  `{"priority":null}` and `None`; `1e39` read as `f64` and narrowed gives `inf`, serialized
  `{"priority":null}`; `f32::MAX` serialized as `3.4028235e+38` and, as a `to_value` result, written
  `3.4028234663852886e+38`, each read back as `f64` and narrowed to `f32::MAX`;
  `340282356779733661637539395458142568447` read as the midpoint `f64` and narrowed to `inf`;
  `1.7976931348623158e308` and `1.797693134862315649e308` rejected as out of range and
  `1.79769313486231581e308` read as `f64::MAX` and narrowed to `inf` (ANR1); built with
  `arbitrary_precision`, `f32::MAX` as a `to_value` result written `3.4028235e+38`, the first two of
  those three numbers narrowed to `inf` and the third rejected (ANR1). Agent safety: low; the sender
  believes it set a priority and the receiver sees none (or an infinite one, before
  re-serialization); equality-based deduplication of content with a NaN priority never matches.
- **ANR3** `with_audience(vec![])` stores `Some([])`, not `None` (AN01, `with_audience_vec_new`;
  patch 02 `an_with_audience`), which serializes as `"audience": []`, distinct from an absent
  audience: `skip_serializing_if = "Option::is_none"` (`annotated.rs` line 18) skips only `None`
  (probe, corroboration: `{"audience":[]}`); duplicates are kept (`[User, Assistant, User]`, patch
  02). Agent safety: an empty audience is ambiguous to a host (intended for nobody, or
  unrestricted); a host that treats it as "nobody" hides the content from both the user and the
  model, one that treats it as "unrestricted" shows content its author meant to restrict.
- **ANR4** the `lastModified` text of `with_timestamp` (chrono `write_rfc3339`, called with
  `SecondsFormat::AutoSi` and `use_z = false` at `datetime/mod.rs` line 639; model docstring of
  `ExtModel.rfc3339`): offset `+00:00`, never `Z` (`allow_zulu: use_z`, `format/formatting.rs` lines
  559–565); 0, 3, 6 or 9 fraction digits, the fewest exact (`AutoSi`, lines 546–555); a leap second
  as second `60` (lines 528–539): whenever the value carries chrono's leap-second representation
  (nanoseconds at least `10^9`, lines 529–533), which chrono allows at second 59 of any minute
  (`NaiveTime::from_hms_nano_opt`, `naive/time/mod.rs` lines 429–431) and which `parse_from_rfc3339`
  produces from `:60` at any minute (`format/parse.rs` lines 229–232), so the text can have `:60` at
  an instant that is not a leap second (e.g. `2025-01-12T15:00:60.500+00:00`), which RFC 3339 allows
  only at a leap second (§5.6, `time-second`; §5.7); `with_timestamp_now` and `From<SystemTime>`
  cannot reach it (their nanoseconds stay below `10^9`, `offset/utc.rs` line 98, `datetime/mod.rs`
  lines 1922–1931), only a value built by the caller or peer text parsed by chrono; a year outside
  `0..=9999` with a sign and at least four digits (`{year:+05}`, lines 513–520;
  `+10000-01-01T00:00:00+00:00`, `-0001-12-31T23:59:59+00:00`), which is not RFC 3339 (§5.6,
  `date-fullyear = 4DIGIT`) and which chrono's own `DateTime::parse_from_rfc3339` (`datetime/mod.rs`
  lines 1071–1073, calling `parse_rfc3339`, `format/parse.rs` line 154) rejects: it reads the year
  as exactly four ASCII digits at bytes 0–3 (`format/parse.rs` lines 197–204) through `digit` (lines
  262–267), which returns `Err(INVALID)` for a non-digit, so a leading `+` or `-` fails. The method
  docs claim RFC 3339 ("serialized as RFC 3339", `annotated.rs` lines 58 and 64), and so does
  chrono's doc of `to_rfc3339` ("Returns an RFC 3339 and ISO 8601 date and time string",
  `datetime/mod.rs` line 631); the claim is false outside the years `0..=9999` (and, inside them,
  for the `:60` text at an instant that is not a leap second), and chrono's own extreme values reach
  it: `DateTime::<Utc>::MIN_UTC` (`datetime/mod.rs` line 711; year −262143, `naive/date/mod.rs` line
  2519) gives `-262143-01-01T00:00:00+00:00` and `MAX_UTC` (line 713; year 262142, line 2514) gives
  `+262142-12-31T23:59:59.999999999+00:00`, both rejected by `parse_from_rfc3339` (same check). The
  spec owner classified the signed years as bug H66 (ANS2; the offset `+00:00` is valid RFC 3339,
  §5.6, and descriptive only, confirmed 2026-12-06); the `:60` text at an instant that is not a leap
  second is recorded behaviour under ANR4, not part of H66 (spec owner, 2026-12-06), and
  Rust-evidenced only (the chrono sources above; a reviewer probe outside the repository; no
  patch-02 test, decision ANS3). Evidence: patch 02 `an_with_timestamp` (all texts listed except the
  `:60` example, including the two signed years `+10000` and `-0001`; no patch-02 test covers
  `MIN_UTC` or `MAX_UTC`), the chrono sources above (the rejection); probe (corroboration: the
  `MAX_UTC` and `MIN_UTC` texts above, reproduced by two reviewers, and `Err(ParseError(Invalid))`
  from `parse_from_rfc3339` for each signed-year text, `MAX_UTC` and `MIN_UTC` included). Agent
  safety: the timestamp passed to `with_timestamp` may be influenced by a third party, e.g. a file
  modification time converted by chrono's `From<SystemTime> for DateTime<Utc>` (`datetime/mod.rs`
  lines 1920–1932), which gives any instant in chrono's range. No SDK code other than
  `with_timestamp_now` (line 66) calls `with_timestamp`; the only other call in the SDK sources is
  upstream's test (line 115); patch 02's `an_with_timestamp` also calls it. An extreme timestamp
  yields a `lastModified` that strict non-rmcp peers may reject (possibly the whole message or
  resource list) and lenient ones may misread (rmcp itself keeps `lastModified` verbatim, ANR5);
  freshness-based ranking or caching can be misled. `with_timestamp_now` cannot reach these years
  with a sane clock.
- **ANR5** `with_timestamp` overwrites any earlier `last_modified`, including a verbatim date-only
  or invalid string kept by `Deserialize` (upstream tests
  `preserves_date_only_last_modified_verbatim`, lines 81–85, and
  `invalid_last_modified_string_is_preserved`, lines 106–110: `"2025-01-12"`, `"not-a-date"` kept as
  is). Evidence: AN03 (for every `self`), `with_timestamp_with_timestamp`; patch 02
  `an_with_timestamp`. Agent safety: a proxy or server that re-stamps forwarded annotations erases
  the origin's freshness claim, leaving no record of it; and `lastModified` read from the wire is
  unvalidated text, never a checked date.
- **ANR6** `with_timestamp_now` reads the wall clock (`Utc::now`, `SystemTime::now()`, not
  monotonic; chrono `offset/utc.rs` lines 95–99) and panics if the clock is before 1970 or outside
  chrono's range (lines 96–98); the panic is not modelled (inherited exception (K): the model of
  `Utc::now` always returns, so AN04 promises a result where Rust panics), and the model has one
  reading for every call. Evidence: patch 02 `an_with_timestamp_now` (between two readings, assuming
  the clock does not step back). Agent safety: `lastModified` is only the server's clock claim
  (skewed, stepped back or forged); hosts must not use it for ordering, expiry or security
  decisions; a server with a pre-1970 clock panics when building annotations (denial of service).
- **ANR7** no setter can clear an existing value of its field: AN01–AN03 always store `some …`
  (`with_audience` `Some(audience)`, line 49; `with_priority` `Some(priority)`, line 54;
  `with_timestamp` `Some(timestamp.to_rfc3339())`, line 60), and AN04 through AN03. Other routes to
  `None` exist, none of them a setter: deserializing an absent or `null` field (upstream tests
  `missing_last_modified_is_none` and `null_last_modified_is_none`, lines 94–104); `for_resource`,
  which sets `audience: None` (line 44; not a target, AND2); assigning the `pub` field
  (`annotations.audience = None`, lines 19, 25, 27; `#[non_exhaustive]`, line 16, forbids a struct
  literal outside the crate but not a field assignment); `Option::take` or `mem::take` on the field;
  and starting from `Default` (AN05). Precedents: decisions ZS2 (ZR11, no builder setter clears a
  flag or the list) and RPS2 (RPR5). Evidence: AN01–AN03 (the field is `some …` for every input);
  patch 02 `an_with_audience`, `an_with_priority`, `an_with_timestamp`. Agent safety: code that
  sanitizes annotations from an untrusted server (to drop a claimed priority, audience restriction
  or freshness) cannot do it with the builder; a setter can only replace, and replacing the audience
  with `vec![]` gives `Some([])`, which is not absence (ANR3). The sanitizer must set the field to
  `None` by another route (assignment or `take`).

## Not covered

- Allocation failure: the `String` of `to_rfc3339` (capacity 32, chrono `datetime/mod.rs` line 636)
  is not modelled (stated exception "Allocation failure", `formal/docs/TRUSTED_BASE.md`).
- Drop glue: the replaced `audience` (a `Vec<Role>`) and `last_modified` (a `String`) are dropped by
  the setters; drops are not modelled.
- The `Utc::now` panic (AN04): inherited exception (K) (system clock before 1970 or outside chrono's
  range; `offset/utc.rs` lines 96–98).
- `Debug` of `Utc`: its model is total, not exact (chrono writes `Z`, `offset/utc.rs` lines
  142–146); `fmt_spec` states the model's result, and no target calls it.
- `Annotations::for_resource` (AND2), `model/extension.rs` (AND1), and the serde and `schemars`
  derives with their attributes (lines 13–15, 18, 20–24, 26).
- The derived `Debug`, `Clone` and `PartialEq` of `Annotations` (line 13): not targets, no
  statement.
- The `lastModified` text itself: `ExtModel.rfc3339` is opaque and no statement says which text a
  timestamp gives (AND7); bug H66 and the `:60` text of ANR4 rest on Rust evidence only.
- Any relation between two clock readings (one-reading model; clock rule, AND7–AND7c): no statement
  says that a later call of `with_timestamp_now` gives a later or different text.
- The wasm branch (`target_family = "wasm"`) of `Utc::now` (`js_sys::Date`, `offset/utc.rs` lines
  102–111): the translated configuration (`x86_64-unknown-linux-gnu`) is not wasm, and the model
  follows the non-wasm branch (lines 95–99).
- The timestamp ranges over the model's superset of chrono values (stated exception "Clock",
  `formal/docs/TRUSTED_BASE.md`; AND5): AN03 and its compositions also hold for model values no Rust
  `DateTime<Utc>` has.

## Provenance

*Proofs.* Each statement is restated as a theorem `Theorems.annotated.Annotations.<name>` (`<name>`
the spec theorem's name without `_spec`; the corollary and the compositions keep their names),
proved by its spec theorem in `formal/proofs/Proofs/Model/Annotated.lean`
(`rmcp.model.annotated.Annotations.<statement>`), and followed by the assumptions its proof depends
on, checked by `#print axioms` under `#guard_msgs`. The restated text is that of the signed-off
statements; the restatements stay in the namespace of the function (`theorem _root_.Theorems.…`), so
that the statement text is unchanged. The ten model lemmas are proved in
`formal/proofs/Proofs/External/Chrono.lean` and not restated.

*Sign-off.* The 12 restated statements (9 here, 3 in
`formal/proofs/Proofs/Internal/Model/Annotated.lean`) and the 10 model lemmas: signed off by the
spec owner (Hoang Le Truong) on 2026-12-06 and proved; drafted by AI (Claude Code `mcp-spec`,
`claude-opus-5-5`), proved by a different AI run (Claude Code `mcp-lean`, `claude-opus-5-5`). ANR1
and ANR4 are bugs H65 and H66, ANR2, ANR3, ANR5, ANR6 and ANR7 recorded behaviours (decision ANS2).

*Definitions:* `Defs.Annotated.utcNow` (`formal/specs/Defs/Annotated.lean`). *External models used:*
`Option::default`, the chrono `Utc::now`, `DateTime::to_rfc3339` and `Offset::fix` of `Utc`
(`formal/trusted/Rmcp/FunsExternal.lean`), with the opaque `ExtModel.rfc3339` and the clock reading
`ExtModel.nowMs`, `ExtModel.nowSubmilliNanos` (clock rule). No statement reaches a native-code
assumption.
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statements; theorems named in full

namespace rmcp.model.annotated.Annotations

/-- **Spec theorem for `rmcp::model::annotated::Annotations::default`** (AN05, derived `Default`)

`Annotations { audience: None, priority: None, last_modified: None }`: the derived `Default`
(`#[derive(..., Default)]`, upstream line 13) sets each field to `Default::default()` of its type,
and each field is an `Option` (lines 17–28: `audience: Option<Vec<Role>>` line 19,
`priority: Option<f32>` line 25, `last_modified: Option<String>` line 27), whose `Default` is `None`
(`core/src/option.rs` lines 2314–2316). No premise. Placement: top-level, `Specs`; restated as
`Theorems.annotated.Annotations.Insts.CoreDefaultDefault.default`. -/
theorem _root_.Theorems.annotated.Annotations.Insts.CoreDefaultDefault.default :
    Insts.CoreDefaultDefault.default ⦃ (result : model.annotated.Annotations) =>
      result = { audience := none, priority := none, last_modified := none } ⦄ :=
  rmcp.model.annotated.Annotations.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.annotated.Annotations.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.annotated.Annotations.Insts.CoreDefaultDefault.default

/-- **Spec theorem for `rmcp::model::annotated::Annotations::with_audience`** (AN01)

`self` with `audience := Some(audience)`, every other field unchanged (upstream lines 48–51:
`self.audience = Some(audience); self`). Any vector: the empty one gives `Some([])`, not `None`
(recorded behaviour ANR3; corollary `with_audience_vec_new`), duplicates are kept, and an earlier
audience is replaced (composition `with_audience_with_audience`); the field is never cleared (ANR7).
No premise. Placement: top-level, `Specs`; restated as
`Theorems.annotated.Annotations.with_audience`. -/
theorem _root_.Theorems.annotated.Annotations.with_audience (self : model.annotated.Annotations)
    (audience : alloc.vec.Vec model.Role) :
    with_audience self audience ⦃ (result : model.annotated.Annotations) =>
      result = { self with audience := some audience } ⦄ :=
  rmcp.model.annotated.Annotations.with_audience_spec self audience

/--
info: 'Theorems.annotated.Annotations.with_audience' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.annotated.Annotations.with_audience

/-- **Spec theorem for `rmcp::model::annotated::Annotations::with_priority`** (AN02)

`self` with `priority := Some(priority)`, the `f32` stored unchanged and unchecked, every other
field unchanged (upstream lines 53–56: `self.priority = Some(priority); self`). Any value: NaN,
`±inf` and values outside `0.0..=1.0` included, which `for_resource` (lines 36–46, the `assert!` at
37–40; not a target, AND2) rejects, and `-0.0`, which both accept (recorded behaviours ANR1, ANR2).
`F32` is abstract (float rule, decision XD3; `formal/docs/TRUSTED_BASE.md`, "Review rules"): the
statement says which field is set to which value, the whole value equality, nothing about the float.
An earlier priority is replaced (composition `with_priority_with_priority`); the field is never
cleared (ANR7). No premise. Placement: top-level, `Specs`; restated as
`Theorems.annotated.Annotations.with_priority`. -/
theorem _root_.Theorems.annotated.Annotations.with_priority
    (self : model.annotated.Annotations) (priority : F32) :
    with_priority self priority ⦃ (result : model.annotated.Annotations) =>
      result = { self with priority := some priority } ⦄ :=
  rmcp.model.annotated.Annotations.with_priority_spec self priority

/--
info: 'Theorems.annotated.Annotations.with_priority' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.annotated.Annotations.with_priority

/-- **Spec theorem for `rmcp::model::annotated::Annotations::with_timestamp_now`** (AN04)

`self` with `last_modified := Some(Utc::now().to_rfc3339())`, every other field unchanged (upstream
lines 65–67: `self.with_timestamp(Utc::now())`): in the model, the RFC 3339 text `ExtModel.rfc3339`
of the date and time of the `Utc::now` model value `Defs.Annotated.utcNow` at the offset `0` (the
value of `with_timestamp` at that value, written through the `Defs` definition so that the statement
names no intermediate function; human decision AND7b).

**One-reading caveat.** In Rust each call of `with_timestamp_now` reads the wall clock anew
(`Utc::now`, `SystemTime::now()`, not monotonic; `chrono-0.4.46/src/offset/utc.rs` lines 95–99). The
model has one clock reading (`ExtModel.nowMs` with `ExtModel.nowSubmilliNanos`), so
`Defs.Annotated.utcNow` stands for every call; no statement relates two calls, and none has a
premise or conclusion about the reading's value (clock rule extended by human decisions AND7, AND7a,
AND7b, AND7c; `formal/docs/TRUSTED_BASE.md`, "Review rules"). **Inherited exception (K)** (not a
premise): `Utc::now` panics if the system clock is before 1970 or outside chrono's range (lines
96–98, `expect("system time before Unix epoch")` and `from_timestamp(..).unwrap()`); the model of
`Utc::now` always returns, so in such an environment this statement promises a result where Rust
panics (exception (K) of the `request_state.rs` table of `formal/specs/README.md`; stated exception
"Clock", `formal/docs/TRUSTED_BASE.md`; recorded behaviour ANR6). No law of `ExtModel.rfc3339` is
stated (AND7). No premise. Placement: top-level, `Specs`; restated as
`Theorems.annotated.Annotations.with_timestamp_now`. -/
theorem _root_.Theorems.annotated.Annotations.with_timestamp_now
    (self : model.annotated.Annotations) :
    with_timestamp_now self ⦃ (result : model.annotated.Annotations) =>
      result =
        { self with
          last_modified :=
            some (ExtModel.rfc3339 Defs.Annotated.utcNow.dtUtc
              { offsetLocalMinusUtc := 0#i32 }) } ⦄ :=
  rmcp.model.annotated.Annotations.with_timestamp_now_spec self

/--
info: 'Theorems.annotated.Annotations.with_timestamp_now' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.annotated.Annotations.with_timestamp_now

/-- **AN01, the empty audience**: `with_audience(vec![])` has `audience: Some([])`, not `None`
(upstream lines 48–51; recorded behaviour ANR3: it serializes as `"audience": []`, distinct from an
absent audience, as `skip_serializing_if` at line 18 skips only `None`; Rust evidence only), every
other field unchanged. The instance of `with_audience_spec` at `Vec::new()`, stated so that the
recorded behaviour is a statement (kept by lead decision ANSD1). No premise. Placement: top-level,
`Specs`; restated as `Theorems.annotated.Annotations.with_audience_vec_new`. -/
theorem _root_.Theorems.annotated.Annotations.with_audience_vec_new
    (self : model.annotated.Annotations) :
    with_audience self (alloc.vec.Vec.new model.Role) ⦃ (result : model.annotated.Annotations) =>
      result = { self with audience := some (alloc.vec.Vec.new model.Role) } ⦄ :=
  rmcp.model.annotated.Annotations.with_audience_vec_new self

/--
info: 'Theorems.annotated.Annotations.with_audience_vec_new' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.annotated.Annotations.with_audience_vec_new

/-- **AN01 ∘ AN01**: `with_audience(a).with_audience(b)` has `audience: Some(b)`, every other field
unchanged (upstream lines 48–51; precedent: decision MHD11 of `model.rs`). No premise. Placement:
top-level, `Specs`; restated as `Theorems.annotated.Annotations.with_audience_with_audience`. -/
theorem _root_.Theorems.annotated.Annotations.with_audience_with_audience
    (self : model.annotated.Annotations)
    (audience₁ audience₂ : alloc.vec.Vec model.Role) :
    (do
      let r ← with_audience self audience₁
      with_audience r audience₂) ⦃ (result : model.annotated.Annotations) =>
      result = { self with audience := some audience₂ } ⦄ :=
  rmcp.model.annotated.Annotations.with_audience_with_audience self audience₁ audience₂

/--
info: 'Theorems.annotated.Annotations.with_audience_with_audience' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.annotated.Annotations.with_audience_with_audience

/-- **AN02 ∘ AN02**: `with_priority(a).with_priority(b)` has `priority: Some(b)`, every other field
unchanged (upstream lines 53–56; precedent: decision MHD11 of `model.rs`). `F32` abstract:
whole-value equality only (float rule, XD3). No premise. Placement: top-level, `Specs`; restated as
`Theorems.annotated.Annotations.with_priority_with_priority`. -/
theorem _root_.Theorems.annotated.Annotations.with_priority_with_priority
    (self : model.annotated.Annotations)
    (priority₁ priority₂ : F32) :
    (do
      let r ← with_priority self priority₁
      with_priority r priority₂) ⦃ (result : model.annotated.Annotations) =>
      result = { self with priority := some priority₂ } ⦄ :=
  rmcp.model.annotated.Annotations.with_priority_with_priority self priority₁ priority₂

/--
info: 'Theorems.annotated.Annotations.with_priority_with_priority' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.annotated.Annotations.with_priority_with_priority

/-- **AN05 then AN01**: `Annotations::default().with_audience(audience)` is
`Annotations { audience: Some(audience), priority: None, last_modified: None }` (upstream lines 13
and 48–51), for every vector, the empty one included (`Some([])`, ANR3). Lead decision ANSD3. No
premise. Placement: top-level, `Specs`; restated as
`Theorems.annotated.Annotations.with_audience_default`. -/
theorem _root_.Theorems.annotated.Annotations.with_audience_default
    (audience : alloc.vec.Vec model.Role) :
    (do
      let a ← Insts.CoreDefaultDefault.default
      with_audience a audience) ⦃ (result : model.annotated.Annotations) =>
      result = { audience := some audience, priority := none, last_modified := none } ⦄ :=
  rmcp.model.annotated.Annotations.with_audience_default audience

/--
info: 'Theorems.annotated.Annotations.with_audience_default' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.annotated.Annotations.with_audience_default

/-- **AN05 then AN02**: `Annotations::default().with_priority(priority)` is
`Annotations { audience: None, priority: Some(priority), last_modified: None }` (upstream lines 13
and 53–56), for every `f32`, unchecked (ANR1). `F32` abstract: whole-value equality only (float
rule, XD3). Lead decision ANSD3. No premise. Placement: top-level, `Specs`; restated as
`Theorems.annotated.Annotations.with_priority_default`. -/
theorem _root_.Theorems.annotated.Annotations.with_priority_default (priority : F32) :
    (do
      let a ← Insts.CoreDefaultDefault.default
      with_priority a priority) ⦃ (result : model.annotated.Annotations) =>
      result = { audience := none, priority := some priority, last_modified := none } ⦄ :=
  rmcp.model.annotated.Annotations.with_priority_default priority

/--
info: 'Theorems.annotated.Annotations.with_priority_default' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.annotated.Annotations.with_priority_default

end rmcp.model.annotated.Annotations
