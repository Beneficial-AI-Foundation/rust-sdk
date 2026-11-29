# Review checklist (AI and human reviewers)

Each independent agent review follows this checklist, and the human spec owner uses it for
sign-off. Review ensures, as far as possible, that every specification (or its proof) meets:

- **Correctness:** specifications _must_ be counterexample free and describe the pinned Rust
  behaviour, including every error result and the order in which errors are checked. A proof does
  not settle this: it shows only that the code meets the statement. For external models there are
  no such guardrails at all.
- **Simplicity:** all else being equal, a simple formulation is preferable (it also reads better).
- **Readability and maintainability:** comments, deliberate whitespace, and concise statements help
  readers understand a specification beyond what its proof establishes.
- **Verification performance:** among equivalent proofs, prefer the one with the lowest build time.

A passing proof establishes its formal statement under its assumptions; review must also assess
whether those assumptions and that statement describe the pinned Rust implementation. Answer from
the current diff, the Rust source at the pinned commit, statements, generated Lean, external models,
patches, Charon settings, the result records, and validation results; ask the author only when a
material question remains open after that. Run each agent review in its own session, without
reading the other reviews first. The checklist supports review; it accepts nothing. Human
reviewers read the agent reports, but their agreement is not acceptance: the sign-off is yours.
Extend the checks when new evidence exposes a gap. Paths are relative to the repository root. When
a procedure step depends on a file that the PR's base does not contain, say so in the `Unverified`
line rather than skipping it silently.

## Procedure

Perform these steps first; they produce the evidence the questions refer to.

1. **Fix the revision.** Record the base and head commits and review exactly that diff:

   ```bash
   git fetch origin main pull/<N>/head:pr-<N>
   git merge-base origin/main pr-<N>          # base commit
   git rev-parse pr-<N>                       # head commit
   git diff <base>...pr-<N> --stat
   git diff <base>...pr-<N>
   ```

   If the author pushes after the review starts, re-record the head and re-read the changed hunks.
2. **Read the PR metadata and earlier reviews.** Check title, body and footer against
   [PR format](../CONTRIBUTING.md#pr-format), roughly 500 LOC, no meaningful pushes after the PR was
   marked ready, and that the diff stays inside the files the plan assigns to that step. For each
   earlier finding, check whether the current code fixes it, leaves it present, or shows it was
   mistaken; re-run the original counterexample against the revised statement. An author reply or
   resolved thread alone does not establish a fix.
3. **Check the source and the translation inputs** against the base:

   ```bash
   git diff <base>...pr-<N> -- crates/rmcp/src/model/request_state.rs \
     crates/rmcp/src/model/request_state_wire.rs crates/rmcp/Cargo.toml \
     crates/rmcp/build.rs Cargo.toml formal/lakefile.toml formal/trusted/ scripts/
   ```

   A source change is a defect if it breaks [Rust source
   changes](../trusted/patches/README.md#rust-source-changes), if the regenerated translation is not
   in the same PR, or if a Charon setting, patch, or Aeneas `rev` changed without the review
   [`CONTRIBUTING.md`](../CONTRIBUTING.md) requires.
4. **Re-translate when translation inputs change** (production code in the target files,
   `[package.metadata.charon]`, `crates/rmcp/build.rs`, the root `Cargo.toml`,
   `formal/trusted/patches/`, the scripts, `formal/lakefile.toml`, `formal/translation/`), in a
   separate working tree, as `aeneas-translation.yml` does:

   ```bash
   scripts/aeneas-install.sh
   scripts/aeneas-translate.sh
   git status --porcelain
   ```

   Any difference means the committed translation is stale or hand-edited; both are blocking.
5. **Build the head** with the commands of [Building and
   checking](../CONTRIBUTING.md#building-and-checking). CI runs the checks on uploaded build output,
   which cannot show it was compiled from these sources, so check hand-written Lean for
   metaprogramming yourself. Confirm that `Defs.lean`, `Specs.lean` and `Proofs.lean` list exactly
   the modules the PR intends to accept, and that drafts stay in `formal/specs/Drafts/`.
6. **Audit the trust base on base and head.** Compare the `#guard_msgs` axiom lists in
   `formal/specs/Specs/**` and `formal/proofs/Proofs/Internal/**`, and the diff of
   `formal/trusted/`. Every axiom other than `propext`, `Classical.choice` and `Quot.sound` must be
   a recorded trust item; `sorryAx` or `native_decide`/`bv_decide` axioms are trust changes (core
   question 6). The models do not appear in these lists; audit them through the diff of
   `formal/trusted/`. Check that no `#guard_msgs` check was loosened (a bare `#guard_msgs in`, one
   `#print axioms` line, the complete list in its docstring). An unchanged count of `axiom` or
   `sorry` is not a base audit: imports, models and generated bodies can change the trust base
   without those keywords. If reusing an earlier audit, name its exact revision; otherwise mark the
   comparison unverified.
7. **Run the Rust checks** of [Building and checking](../CONTRIBUTING.md#building-and-checking) for
   changes to `request_state.rs`, its tests, or contracts checked by test vectors. For a diff that
   claims to touch only `mod tests`, confirm that from the diff itself.
8. **Read the records:** PR body and commit messages, the changed rows of `formal/specs/README.md`,
   and "The contract", "Bugs found" and "Open items" of `formal/README.md` (with
   `formal/docs/FINDINGS.md`). Compare each recorded command, exit status and Aeneas tag with what
   you ran. Plan Section 7 lists what acceptance evidence must contain.

## Which sections apply

Answer the eight core questions on every PR, then each topic section that matches a kind of change
in it.

| Kind of change | Typical files | Sections to apply |
| --- | --- | --- |
| Specification | `formal/specs/Drafts/`, `formal/specs/Defs/`, `formal/proofs/Proofs/Defs/`, a statement or docstring in `formal/specs/Specs/**` or `formal/proofs/Proofs/Internal/**`, `formal/specs/README.md` | Specification strength; Results and records |
| Proof | `formal/proofs/Proofs/Model/**`, `formal/proofs/Proofs/Transport/**`, restated in `formal/specs/Specs/**` or `formal/proofs/Proofs/Internal/**` | Specification strength; Proof maintainability; Validation |
| Refactor, source change, Aeneas `rev` bump | `crates/rmcp/src/**`, `formal/lakefile.toml` | Translation and linkage; Validation |
| Translation, Charon settings, patch | `crates/rmcp/Cargo.toml`, `formal/trusted/translation-pins.txt`, `formal/trusted/patches/`, `formal/trusted/issues/`, `formal/translation/**` | Translation and linkage; External models |
| External model or axiom | `formal/trusted/Rmcp/*External.lean`, `formal/trusted/evidence/`, `formal/proofs/Proofs/External/` (`formal/proofs/Proofs/Consistency/` if an axiom is added again), trust items in `formal/specs/README.md` and `formal/docs/TRUSTED_BASE.md` | External models |
| Transcript, encoding, round trip | `formal/proofs/Proofs/Model/RequestStateWire/TranscriptV{1,2}.lean`, `formal/proofs/Proofs/Model/RequestState/{SealRs1,SealRs2,Roundtrip}.lean` | Transcripts and round trips; External models |
| Rust boundary tests | `mod tests` in `crates/rmcp/src/model/request_state{,_wire}.rs` (Phase 1, in patch 01); Phase 2: only `formal/trusted/patches/02-phase2-tests.patch` (H3) | Validation; core question 8 |
| Results and records only | `formal/specs/README.md`, `formal/README.md` ("The contract", "Bugs found", "Open items"), `formal/docs/FINDINGS.md` | Results and records |
| CI, scripts, agents, docs | `.github/workflows/`, `scripts/` (incl. `lean-guard.sh`, `check-original-linkage.sh`, `aeneas-issues.sh`), `formal/trusted/aeneas-bundle.sha256`, `CLAUDE.md`, `.claude/agents/`, the root `docs/`, `formal/README.md`, `formal/CONTRIBUTING.md`, `formal/docs/`, `formal/trusted/patches/README.md`, this checklist | Validation; core question 8 |
| Other extractions | `verification/host_origin/**` and similar | Translation and linkage; External models |

Paths are from the repository root; the root `docs/` (the SDK's own guides) is not
`formal/docs/`.

## Core questions (every PR)

1. **What exact claim does this PR establish?** Identify the step, function ID, Rust symbol and line
   at the pinned commit, changed theorem, and intended observable behaviour. Do title, body and
   records match the code? A function translated to compile is not a function verified; a generated
   file is not a specification; an extraction is not a proof.
2. **Am I reviewing the right revision?** Use the base and head of step 1, inspect the complete
   diff, and separate new changes from inherited problems. Have later commits changed the source,
   the generated Lean, or contracts covered by an earlier approval or build?
3. **Could a plausible wrong implementation satisfy the postcondition?** Try the wrong error
   variant, a different error order, accepting `now == expiry` the wrong way, dropping the length
   prefix from a MAC transcript, swapping token parts, stopping at the first matching fallback key,
   or ignoring the associated data. Name the clause that excludes each relevant counterexample.
4. **Are the premises satisfiable and justified at the call sites?** Look for no-overflow domains
   that exclude realistic inputs, codec-state hypotheses stronger than the constructors enforce, a
   64-bit hypothesis used for more than the `usize → u64` cast, and assumptions equivalent to the
   conclusion.
5. **Does the Lean model faithfully represent the Rust?** The theorem must be about the translated
   definition in `formal/translation/Rmcp/Funs.lean` (or the external in `FunsExternal.lean`), with
   its current full generated name, not a local copy. Check success, each error variant, panics,
   arithmetic and external calls against the Rust source. Library models can be wrong too.
6. **What changed in the trust assumptions?** From the step 6 audit: direct and transitive `sorry`,
   axioms not recorded as trust items, changed models, new patches or `exclude`/`opaque` entries,
   hand edits to generated files. Did an apparent reduction in axioms merely move assumptions into
   model definitions? A workaround moves the trust boundary; it does not remove it.
7. **Can callers use this result?** Can the dependent proofs (e.g. E09–E11, the round trips) and
   every target or composition theorem that uses it consume it as stated? Does the postcondition
   expose the transcript, error and output facts the next step needs? Is the spec-file statement
   phrased only with `Defs` definitions?
8. **What validation supports my conclusion?** Report the procedure commands that actually ran on
   the head and their results. Separate command results from claims in the PR body or records, and
   a successful build from a passing audit. A green build against another library revision does
   not establish the pinned build.

## Specification strength and error order

Compare the statement with the Rust source at the pinned commit (for a patched target, the patched
copy in `.llbc/work/`; `request_state_wire.rs` exists only there) and with plan Section 3. You may
spend less effort on proof details when the proof is `sorry`-free; never skip the statement check.

- Does the theorem cover success and every error result, not only the success path? Does it
  distinguish an application-level `Err(RequestStateError::…)` from an Aeneas failure or panic?
- For E09 and E10, is the complete error order of plan Section 3 fixed? Test an input wrong in two
  ways (an over-long encoded kid that is also bad Base64) and check which error the theorem implies.
- Is each error variant pinned with its fields where they matter (`KeyTooShort { minimum: 32,
  actual: len }`, the two distinct `InvalidKeyring` messages of E04)?
- Are boundaries exact? `now_ms == expiry` is accepted, expiry `0` means no expiry, a negative
  nonzero expiry is compared as a signed value; expiry is signed big-endian decoding of the first 8
  bytes.
- Does the specification add a restriction the Rust lacks? E04 accepts any nonempty UTF-8 kid of at
  most 255 bytes (an alphabet restriction would be unfaithful); `seal_rs2` accepts any kid
  (validity belongs in the round-trip premise, not E08's precondition).
- Is the arithmetic domain written into the theorem, and no stronger than needed? Release builds
  wrap while Aeneas models overflow as failure, so a theorem about E02 or the `with_capacity` sums in
  E07/E08 states its no-overflow domain and says it matches debug-build semantics there.
- Is a `usize` statement correct for the pinned 64-bit width, with the width hypothesis explicit and
  used only where needed?
- For E09 ring codecs, does the specification say "some configured fallback key verifies the tag"
  without asserting which key or implying early exit? It says nothing about timing; its
  documentation must not suggest otherwise.
- Is the abstraction (byte lists, `b64`, abstract HMAC state) clearer than the implementation steps,
  without erasing a detail callers need, such as part order? Is the level of abstraction right
  ([Deciding the public API specs](../CONTRIBUTING.md#deciding-the-public-api-specs))? For example,
  `r > 1`, `r != 0 /\ r % 2 = 0` and `r = 42` are all correct for a function returning `42`, each
  stronger than the previous; choose by what the known later steps need (e.g. E09–E11 build on
  W07–W11 and E01, the round trips of S15 on E07–E11) and by ease of proof.
- Are existential witnesses constrained enough? An existential is not weak by itself: check whether
  its predicate determines the relevant values before asking for a rewrite.
- **AI-drafted specifications** (listed in the footer): every clause must cite the Rust lines or plan
  section it encodes, and the source must say what the clause says; otherwise it is blocking. Look
  for clauses that mirror the code, hypotheses never used or excluding valid inputs, and
  postconditions that are vacuous or follow from the types. Was the statement weakened after an
  earlier round (compare with the accepted version)? Did the same agent draft and prove or review
  it? Does the review record show at least two independent agent reviews, none by the drafter?

## Translation and linkage

- Was the translation regenerated by `scripts/aeneas-translate.sh` from the pinned `rev`, Charon
  settings and patches, with no hand edit under `formal/translation/` and the translation CI
  passing?
- Does every target appear in `Funs.lean` with a real body, and no `sorry` anywhere in the generated
  files? Aeneas exits 0 with the plan's exclusions; a run that needs out-of-scope bodies to fail
  means an exclusion is missing. An exit code alone does not say which items failed.
- For a refactor: does each row of the plan's refactor table hold (same bytes MACed, same errors in
  the same order, every fallback still tried, empty-fallback check still before decoding,
  `u64::from_be_bytes(..) as i64` bit-identical to `i64::from_be_bytes`)? Is the only public API
  change the addition of `rmcp::model::request_state_wire`? Is token byte-identity shown by a
  committed regression test for one rs1 and one rs2 token, and do the tests cover `Expired` and
  `InvalidKeyId`? Check the stated coverage of any equivalence evidence.
- Does every new public wire item follow the Aeneas-safe coding rules of plan Section 2.1, carry
  documentation, and use `#[non_exhaustive]` on enums and structs?
- Does the recorded linkage match the decision taken? A refactor carried as a patch makes every
  dependent target `patch-NN` (all Phase 1 W/E targets are `patch-01`); `ORIGINAL` holds only while
  `scripts/check-original-linkage.sh` passes on the head (plan Section 19).
- For a patch: does the header state the change, why, and why behaviour is unchanged? Is it minimal,
  one concern? Does `patched-tests.yml` pass, and do the tests exercise the changed behaviour?
- Does the PR reintroduce an excluded function (plan Section 2.3) as a target, a callee, or by
  dropping its `exclude` entry, without a recorded requirement change and a translation run showing
  the blocker resolved?
- Is each new `exclude`/`opaque` entry commented and are its consequences visible? An excluded item
  must be outside the target closure; an opaque item must truly be untranslatable with no useful
  Rust model, and gets a reviewed model in `formal/trusted/`.
- Does a proposed change to the Rust, a patch or a Charon setting match the intended Rust
  behaviour, or is the problem in a premise or a library model? Check the source before changing
  translation inputs to make a proof work.
- For extractions outside `formal/` (e.g. `verification/host_origin/`), is the README precise about
  what is extracted, what is opaque, any recorded hand edit, and that no property has been proved?

## External models and the trust boundary

Inspect the cited sources (RFC, crate documentation, pinned crate source) to make sure they are
legitimate and correctly transcribed: this review is the only check of a changed model.

- Does every model follow the rules of [External models](../CONTRIBUTING.md#external-models): no
  `axiom` in `trusted/` (an axiom added again needs a human decision and a consistency model), no
  bare `Result` axiom, no model on merged types, described on its own terms without referring to or
  assuming a target function, docstring with source lines at the pinned version and exceptions,
  listed as a trust item in `formal/docs/TRUSTED_BASE.md`, dependency pinned in `PINNED_DEPS` and
  matching the cited source?
- If `formal/trusted/translation-pins.txt` changes: does its sha256 equal the `Funs.lean` that the
  translate script regenerates (and `aeneas-translation.yml` reproduces)? Is each pinned line, read
  in context, one where Lean reads the pinned word inside a string literal (no open string or
  comment before it)? Is every new entry needed (a word the translation really emits)?
- HMAC (plan Section 4): `prim.hmac_sha256 k m` always succeeds with the opaque `hmacSha256 k m`, and
  `prim.hmac_sha256_verify k m t` holds iff `t = hmacSha256 k m` as byte lists. Does `verify` reject
  short or long tags?
- Base64: does the model match `URL_SAFE_NO_PAD`, rejecting padding and non-canonical trailing bits?
  Its laws (`b64Decode (b64 x) = some x`, `b64Decode s = some y ↔ b64 y = s`, alphabet, length) are
  theorems in `formal/proofs/Proofs/External/Base64.lean`; does a proof rely on any other Base64
  fact?
- Do W06–W09, stated with `List.splitOn '.'`, agree with `str::split('.')` on the empty string, no
  `.`, leading and trailing dots, and consecutive dots? Do E09–E11's part counts follow?
- Are standard-library models (`str::len`, `str::as_bytes`, `String::from_utf8`, `Option::ok_or`,
  `HashMap::get`, `Zeroizing` deref) value-correct for the operations used, without hidden
  assumptions about hashing or allocation? Is allocation failure an explicit assumption rather than
  a silent no-panic claim?
- Is the codec-state invariant no stronger than the constructors enforce? Every clause must be
  checkable against the constructor source (constructor correctness is out of scope).
- Is each model checked against concrete vectors from the real crates (RFC 4231 for HMAC, known
  Base64url values, split behaviour) in `mod tests`, listed in `formal/trusted/evidence/README.md`,
  existing and passing? Such tests catch a mismatched model; they are not a consistency proof.
- If an external became a concrete definition, where is the argument that the Rust function computes
  it? A concrete body can make correspondence lemmas reflexive while hiding the assumption from the
  axiom count; it is still part of `formal/trusted/`.
- Does any statement or docstring claim more than the plan's scope: HMAC unforgeability,
  constant-time behaviour, correctness of the `hmac`, `sha2`, `base64` or `zeroize` crates, or
  coverage of the public wrappers?
- Is the hand-written Lean (`proofs/`, `specs/`, `trusted/`) free of metaprogramming (`run_cmd`,
  `run_tac`, `#eval`, `elab`, `macro`, `syntax`, `initialize`, `addDecl`, `modifyEnv`, `simproc`,
  metaprogram attributes such as `tactic`, `init`, `delab`) and of indirect routes to it (e.g. an
  Aesop rule that runs a tactic definition)? The `sources` ban is textual and incomplete, and code
  run during `lake build` could forge the output CI audits. A custom tactic is written out inline.
- Every axiom in a changed `#guard_msgs` list beyond `propext`, `Classical.choice`, `Quot.sound` is
  a recorded trust item and named in the footer; a diff of `formal/trusted/` is a trust change too;
  a proof may use a model only once it is signed off.

## Transcripts, encoding, and round trips

- Does the W10/W11 theorem state the transcript bytes exactly (domain separator, big-endian 8-byte
  length prefixes, field order)? Would a transcript without a length prefix, or with kid and ad
  swapped, also satisfy it? Do E07–E10 use these theorems rather than restating the transcript?
- Does E07/E08 fix the version prefix, part order and `.` delimiters, and tie the tag to the
  transcript of the same key, ad and body?
- Are round trips stated with exactly the plan's conditions: body of at least 8 bytes, expiry `0` or
  `now ≤ expiry`, the same associated data, an rs1 opening codec that is the same single key or a
  ring whose `rs1_fallbacks` include the signing key, and an rs2 kid that is valid UTF-8 of 1–255
  bytes mapped by the ring to the signing key? Is a condition missing, or does an extra one exclude
  valid tokens?
- Does a round trip state that opening returns `body[8..]`, not the whole body or a payload?
- Do encoder postconditions establish the opening function's premises (the 340-byte encoded-kid
  bound of E10 against a 255-byte kid under `b64`)?
- Is each round trip about the translated `seal_*` and `open_*` functions, not only pure models?

## Results and records

- Do the records use the [status vocabulary](../CONTRIBUTING.md#status-vocabulary) exactly, with
  independent fields, and call a function verified only under the conditions stated there? Does
  anything overstate the result?
- Was `spec: REVIEWED` set by a named human spec owner after at least two independent agent reviews,
  none by the drafter, recorded in the PR (plan Section 6)? Are AI drafting and review disclosed in
  the footer, with tool and model in the PR body or commit message?
- Do "The contract", "Bugs found" and "Open items" of `formal/README.md` (and
  `formal/docs/FINDINGS.md`) reflect the real state, follow the plan's results
  template, list only actual results, and name open, blocked and patched functions as such? (An
  accepted blocker report closes the reporting task, never the proof; a deadline never changes a
  status.)
- Does the PR record the exact commands, exit status, Aeneas tag and commit translated, models and
  axioms changed, and reviewer decision, and do they match what you ran?
- Do "What you must trust" in `formal/specs/README.md` and the trusted base in
  `formal/docs/TRUSTED_BASE.md` match `formal/trusted/` and the
  `exclude`/`opaque` lists? Does every new spec-file statement have its row in the index?

## Proof maintainability and library layering

- Do the import directions of [Library layering](../CONTRIBUTING.md#library-layering) hold (nothing
  imports `Specs`; `Proofs` never does)? Does a draft with `sorry` stay in `formal/specs/Drafts/`?
- Is the spec-file statement phrased only with `Defs` (public: `specs/Defs/`; internal: also
  `proofs/Proofs/Defs/`)? Does its restated `theorem Theorems.…` carry the signed-off text, is it
  proved by the spec theorem, in Rust source order, with its `#guard_msgs` check?
- Is the file at the path the plan assigns ([Proof files](../CONTRIBUTING.md#proof-files)), with the
  plan's theorem name (`<function>_spec`, `rs1_roundtrip`, …) or a recorded replacement?
- Does an existing Aeneas, Mathlib or local lemma avoid rebuilding infrastructure? Is each new helper
  used? Are shared lemmas (`b64`, `dot`, HMAC model) in a shared file, not duplicated?
- Are flexible tactics replaced where practical (non-blocking in phase B unless fragile enough to
  break CI)? Are heartbeat increases justified and local?
- Do docstrings explain the statement, the Rust lines and the assumptions (arithmetic domain, target
  width), rather than narrate proof development?
- Did a proof worker stay inside its assigned file and restated theorem
  ([AI contributions](../CONTRIBUTING.md#ai-contributions))?

## Validation and CI

- Did checks use the PR's current sources and the toolchain of `scripts/aeneas-install.sh`, with no
  stale artifacts masking a missing import or unbuilt module, and the generated Lean built in
  `formal/`, not against an unrelated Aeneas build?
- Do the three workflows run on the paths of [CI](TOOLCHAIN.md#ci), for fork and branch PRs, and
  keep failing exit codes through pipes? Does every `[[lean_lib]]` set `warningAsError`, and does
  `lean-build.yml` run `lake build --wfail` with `pipefail` and the four lean-guard checks? Has each
  check been shown to fail once: on a hand edit to `Funs.lean`, a new axiom, a `sorry`, and a
  failing patched test (plan S17)?
- Does a fresh clone reproduce install, translation and build with `git status` clean (plan S18)?
- Do the Rust boundary tests cover each case of the plan's Section 7 table (Phase 2: Section 22)?
  A test asserting only `is_err()` does not check which error variant is returned.
- For agent-driven workflows, are trigger conditions and edit limits enforced by permission
  settings, not only by role prompts?
- **Performance.** Compare the build time of changed proof files with the base when shared files
  changed. Does the cost come from repeated arguments, broad imports, or expensive automation a
  symbolic argument could replace? Decide whether to accept as is, accept and open an issue to
  revisit, or block until fixed.

## Other comments

Comment freely: requests to add or change comments, new `Defs` definitions, generalizing proof
chunks into shared lemmas, reusing existing spec code or models, style issues. These are generally
non-blocking and the author may act at their discretion; they may be made blocking if the problem is
particularly serious, especially for generalization and reuse. In phase B, proof-style comments are
non-blocking unless the proof is fragile enough to break CI. On GitHub, even when only commenting,
use "Submit review > Comment" rather than single comments.

## Reporting the review

The questions are the investigation checklist, not the outline of the report. The report lists only
problems: do not answer the questions one by one, restate what the PR does, or list passed checks
except in the validation footer. A reader should see the verdict and every finding, grouped by
severity, without reading anything else.

**Severity groups,** in this order; omit an empty heading:

- **Blocking:** a demonstrated counterexample to a specification, an unsatisfiable or
  question-begging premise, an unfaithful model of the Rust, a refactor that alters behaviour, an
  unjustified or unapproved change to the trust base, a record that overstates the result, or
  validation that did not pass on the head. Correctness comments are blocking.
- **Judgment (blocking or non-blocking):** level of abstraction, usability by later steps,
  composition gaps, test coverage of boundary cases, build-time regressions, in proportion to their
  impact.
- **Non-blocking:** naming, placement, reuse, comments, PR format and style, unless the plan makes
  the point mandatory or the problem is pervasive.

A keyword match or a difference from an earlier extraction is a prompt to investigate, not a finding.
State the group explicitly so the human can override it; say whether a judgment finding blocks, and
count it in the verdict if it does. When a new theorem inherits a weak shared contract, locate the
new caller-facing consequence and separate it from the root cause. Do not call a missing guarantee
an implementation bug without evidence for that stronger claim.

**Category tags.** Tag each finding with one category, naming the section that produced it:

| Tag | Source |
| --- | --- |
| `spec` | Specification strength and error order; core question 3 |
| `premise` | Core question 4 |
| `model` | Core question 5; Translation and linkage |
| `linkage` | Refactor and patch behaviour, source pin, linkage status |
| `trust` | Core question 6; External models and the trust boundary |
| `usability` | Core question 7; Transcripts, encoding, and round trips |
| `status` | Results and records |
| `validation` | Core question 8; Validation and CI |
| `maintainability` | Proof maintainability and library layering |
| `format` | Core questions 1 and 2; PR title, body, revision |

**Finding format:**

```text
- [`tag`] `path/to/File.lean:LINE` `theorem_name` — one-sentence defect.
  Evidence: counterexample, dependency argument, or Rust lines that define the intended behaviour.
  Consequence: what later steps, proof meaning, or verification scope lose.
  Ask: the focused question or requested correction, and what evidence would resolve it.
```

Keep the first line short. Put the head commit once in the footer. Report a defect found at several
places once, listing the locations. Cite Rust lines at the pinned commit and say which pin you used.

**What an AI review may propose:** replacement statements, postcondition clauses or contract
definitions in Lean, proof text, patches and Rust test cases. Each proposal must be labelled as an
AI-drafted proposal (so adopting it triggers the disclosure rule), cite the Rust lines or plan
section each clause encodes, come with the counterexample or gap it fixes, and leave acceptance to
the human spec owner. A review may not mark a specification accepted, and an AI reviewer may not
propose a statement for a specification it drafted. When the right formulation depends on a design
choice the plan does not settle, name the missing property in words and ask the author or spec
owner to choose. Examples of useful questions:

- "An rs2 token with a 341-byte encoded kid that is also invalid Base64 should return
  `InvalidKeyId`. Which clause rules out `InvalidEncoding` here?"
- "This transcript statement also holds without the length prefix. Which clause fixes it?"
- "This external became a definition and its axiom disappeared from the `#guard_msgs` list. Where is
  the argument that the Rust function computes it?"
- "The round-trip premise requires a nonempty ad. Is that intended? `seal_rs1` accepts an empty ad."
- "The record says `linkage: ORIGINAL`, but the translation depends on a patch. Which patch should it
  name (e.g. `patch-01`)?"
- "`git status --porcelain` shows a diff in `Funs.lean` after re-running the translate script. Was
  the translation regenerated after the last Charon setting change?"

**Report layout:**

```text
Verdict: <no blocking finding | N blocking finding(s)> on <head commit> (base <base commit>).

Blocking
- ...

Judgment
- ...

Non-blocking
- ...

Validation: <commands from the procedure that ran on the head, each with pass/fail>.
Unverified: <material boundaries not checked, or "none">.
```

The verdict comes first. If no blocking problem is demonstrated, say so without claiming
cryptographic security or full protocol verification. The validation line names the commands that
actually ran and their results, not the PR body or records. Recheck claimed fixes against the
updated diff rather than accepting an author reply. An AI review remains assistance for the
responsible human reviewer.
