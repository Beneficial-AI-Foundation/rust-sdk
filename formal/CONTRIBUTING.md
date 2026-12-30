# Contributing to the formal verification

This guide covers the formal verification work in this fork of the Rust MCP SDK (`rmcp`): the Lean
4 project in `formal/`, the scripts under `scripts/`, the Charon settings in
`crates/rmcp/Cargo.toml`, and the CI workflows. The Rust code is translated to Lean by
[Charon](https://github.com/AeneasVerif/charon) and [Aeneas](https://github.com/AeneasVerif/aeneas);
we state specifications for the public API and prove them against the translation. The crate is
translated for **a single target** (for the multi-target version, where several configurations are
translated and merged, see `curve25519-dalek-fork`).

Ordinary SDK changes follow the [contribution guide](../docs/CONTRIBUTE.MD). Results are recorded
in the guarantee index [`specs/README.md`](specs/README.md) and in "The contract" of
[`README.md`](README.md). The older extraction under `verification/host_origin/` keeps its own
README and its recorded hand edit; it is not part of `formal/`, and the rules below do not apply to
it retroactively.

Citations of the form "plan Section N", and documents cited by path that are no longer in the tree,
refer to git history at commit 9047c72.

## Contents

1. [Process](#process)
2. [Layout](#layout)
3. [Toolchain, translation and patches](#toolchain-translation-and-patches)
4. [Specifications](#specifications)
5. [Proofs](#proofs)
6. [Building and checking](#building-and-checking)
7. [PR workflow and format](#pr-workflow-and-format)
8. [Review and sign-off](#review-and-sign-off)
9. [AI contributions](#ai-contributions)
10. [Review checklist](#review-checklist)

Moved to their own files: the toolchain, translation and CI
([`docs/TOOLCHAIN.md`](docs/TOOLCHAIN.md)), the patch rules and lifecycle
([`trusted/patches/README.md`](trusted/patches/README.md)), what must be trusted and the native-code
rule ([`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md)) and the review checklist
([`docs/REVIEW_CHECKLIST.md`](docs/REVIEW_CHECKLIST.md)).

## Process

**Scope first.** Before translating anything, decide which part of the crate is worth verifying and
which part Aeneas can handle. Aeneas works well on pure, sequential, safe Rust: data structures,
parsing, encoding, arithmetic. It does not handle I/O, threads and synchronisation, interior
mutability or `unsafe` code well. Code that is mostly about those is usually excluded rather than
patched, and the verification concentrates on the logic underneath it. Write the scope decision
down, since it determines what the final result does and does not cover. Excluding a target from
the project needs the user's decision (plan Section 2.3).

Work then runs in three phases (plan Section 8):

1. **Phase A, once for the whole crate:** scope, translate, review the trusted part of the
   translation (exclusions, opaque items, patches, external models), turn on CI.
2. **Phase B, per function, pipelined in call-graph batches:** spec draft, at least two independent
   agent reviews, human sign-off, proof, restated `theorem` in the spec file. The rule is
   **complete first**: get every spec proved with no `sorry`, by whatever works.
3. **Phase C, once after every proof is checked:** **improve later**. Go back over the proofs to
   make them shorter, more robust to translation changes and Aeneas upgrades, and better factored
   into reusable lemmas. Spec statements are frozen during this phase.

A proof starts only after its own spec is signed off, and after the external models it uses are
signed off.

The commands are in [Translating](docs/TOOLCHAIN.md#translating) and [Building and
checking](#building-and-checking).

## Layout

Everything about the verification lives under `formal/`, organised by what an auditor does with
each part. Only the Charon settings, the scripts and the CI workflows live outside it.

```
crates/rmcp/Cargo.toml     [package.metadata.charon]: start_from, exclude, opaque
scripts/                   aeneas-install.sh   downloads the pinned charon + aeneas into .aeneas/
                           apply-patches.sh    copies the crate into .llbc/work/, applies patches
                           aeneas-translate.sh calls apply-patches.sh, then translates the copy
                           llbc-dir-guard.sh   work-directory guard
                           lean-guard.sh, lean_guard.py, lean-axiom-audit.lean, lean-claims.lean   CI guard
                           check-original-linkage.sh, linkage/   ORIGINAL linkage check
                           aeneas-issues.sh    re-runs the drafted Aeneas/Charon reproducers
.github/workflows/         aeneas-translation.yml, lean-build.yml, patched-tests.yml
formal/
  README.md                the contract, bugs found, quick start, open items
  CONTRIBUTING.md          this guide
  docs/                    TRUSTED_BASE.md, FINDINGS.md, TOOLCHAIN.md, REVIEW_CHECKLIST.md,
                           DECISIONS.md
  lakefile.toml            the Lean project (Lake root); pins Aeneas (single source of truth)
  lean-toolchain           copied from the pinned Aeneas release by the install script
  lake-manifest.json       Lean dependencies pinned by commit
  trusted/                 READ ALL OF IT: everything taken on trust
    patches/*.patch        local Rust edits that work around translation problems
    patches/README.md      patch rules, registry, adding a patch, Aeneas upgrades
    Rmcp/                  hand-written TypesExternal.lean, FunsExternal.lean (external models)
    evidence/              README.md: the tests backing the models
    aeneas-bundle.sha256   digests of the Aeneas release assets
    axioms.lock            trusted axioms (empty)
    native-axioms.lock     accepted native-code axioms (Aeneas toStr side conditions; empty)
    translation-pins.txt   pinned lines excused from the metaprogramming rule in generated files
    issues/                Aeneas/Charon problems met while translating: reproducers and draft
                           upstream issues (not trust items; they explain the patches)
  specs/                   READ ALL OF IT: what is claimed (top-level public API only)
    README.md              plain-English index of every guarantee; start here
    Defs/ Defs.lean        definitions needed to state the public specs
    Specs/ Specs.lean      one spec file per Rust file: top-level public statements + axioms
    Drafts/                draft statements; in no library, never built
  SPEC/                    claims for a VeriLib certificate; in no library, never built
    README.md              what they are, how to change them
  translation/             generated by Aeneas, never edited
    Rmcp/                  Types.lean, Funs.lean (Aeneas generates no Rmcp.lean)
    translation.json
  proofs/                  checked by Lean
    Proofs/ Proofs.lean    the proofs
    Proofs/External/       laws of the external models
    Proofs/Internal/       internal spec files (intermediate public functions, private API,
                           model laws)                                     READ for internals
    Proofs/Defs/           definitions used only by internal statements    READ for internals
    Proofs/Consistency/    consistency models (only if a trusted axiom is added again)
```

An auditor reads all of `formal/trusted/` and `formal/specs/` (start at `specs/README.md`), plus
`proofs/Proofs/Internal/` and `proofs/Proofs/Defs/` for the guarantees about intermediate public and
private functions, and none of `formal/translation/` (regenerated and checked by CI) or the rest of
`formal/proofs/` (checked by Lean). `formal/specs/` holds only the top-level public rmcp API
(functions `pub` in upstream rmcp that no other verified function calls; human decision 2026-11-28);
intermediate public functions (called by another verified function), private, crate-internal
(`pub(crate)`) and patch-only functions and the model laws are specified in
`proofs/Proofs/Internal/` (human decision).

Lean commands (`lake build`, `lake exe cache get`) run in `formal/`. `.aeneas/` and `.llbc/` stay at
the repository root.

### What is committed

- **Committed:** the generated translation (`Funs.lean`, `Types.lean`, `translation.json`), the
  hand-written `FunsExternal.lean` and `TypesExternal.lean`, `lake-manifest.json`, and
  `lean-toolchain`. The stale-translation check in CI needs the generated files to be in git.
- **Git-ignored:** `.aeneas/`, `.llbc/` and `formal/.lake/` (build outputs), `Cargo.lock`, and
  `formal/translation/Rmcp/*External_Template.lean` (regenerated on every run; Aeneas writes them
  next to `Funs.lean`, never over the hand-written files in `formal/trusted/`).
- **Never edited by hand:** the generated files; see
  [Generated files are never edited](trusted/patches/README.md#generated-files-are-never-edited).

### Library layering

`formal/lakefile.toml` declares five libraries (plan Section 5). Each has its own `srcDir` and
explicit `roots` (no `globs`: `scripts/lean-guard.sh` allows only `name`, `srcDir`, `roots` and
`leanOptions`), so every module belongs to exactly one library and module names do not mention the
folders (`Rmcp.Funs`, `Defs.*`, `Specs.*`, `Proofs.*`). The import directions are fixed:

| Library | `srcDir` | Contents | May import |
| --- | --- | --- | --- |
| `Rmcp` | `translation` | Generated `Rmcp.Types`, `Rmcp.Funs` | Aeneas, `RmcpExternal` |
| `RmcpExternal` | `trusted` | Hand-written `Rmcp.TypesExternal`, `Rmcp.FunsExternal`: external models (definitions, structures, `opaque` constants; no axiom) | Aeneas, `Rmcp.Types` (the generated `FunsExternal` template imports it) |
| `Defs` | `specs` | Pure definitions used by public statements (`Defs.Bytes`, `Defs.IntParse`, `Defs.JsonRpc`, `Defs.Wire`, `Defs.CodecState`, `Defs.RequestState`, ...) | Aeneas, Mathlib, `Rmcp`, `RmcpExternal` |
| `Proofs` | `proofs` | Spec theorems about the translated functions and their support lemmas; laws of the external models (`Proofs/External/`); internal spec files (`Proofs/Internal/`) and their definitions (`Proofs/Defs/`, module `Proofs.Defs.X`, Lean namespace `Defs.X`); consistency models only if a trusted axiom is added again | `Rmcp`, `RmcpExternal`, `Defs` |
| `Specs` | `specs` | One spec file per Rust source file with top-level public API: each accepted statement about a top-level public function (or a composition of them) restated as a `theorem` in `Theorems`, and its axioms | `Defs`, `Rmcp.Funs` (publicly); `Proofs` (privately: `import`, not `public import`) |

- `Proofs` never imports `Specs`, and nothing imports `Specs`.
- A spec file imports `Defs` and `Rmcp.Funs` with `public import` (its statements are phrased
  with them) and the `Proofs` modules that prove them with a plain `import`, so that a Lean
  `module` importing `Specs` sees the restated theorems but no proof module (a non-`module` file
  still sees the privately imported `Proofs.Model.*`). Keep the `Proofs` imports private.
- A statement is phrased only with `Defs` definitions (and the translated function), so that its
  meaning never depends on a proof-private definition. Signed-off definitions used only by internal
  statements live in `proofs/Proofs/Defs/` (modules `Proofs.Defs.*`, Lean names `Defs.*`); they
  count as `Defs` for this rule, and a change to them is a specification change.
- Proof-only helpers stay in `Proofs`. Promote a helper to `Defs` only if a statement needs it.
- `formal/specs/Drafts/` belongs to no library. Draft statements live there until their proofs are
  complete.

Which libraries are default targets, and how `Rmcp`/`RmcpExternal` get built and audited, is in
[README "Layout"](README.md#layout); making them default targets is a `lakefile.toml` change by the
lead.

### Library roots

`specs/Defs.lean`, `specs/Specs.lean` and `proofs/Proofs.lean` are maintained by hand and list only
accepted modules:

- add a module to `Defs.lean` when its definitions are signed off;
- add a proof module to `Proofs.lean` when its proof is complete;
- add a statement to a spec file under `Specs/` (top-level public API) or `proofs/Proofs/Internal/`
  (intermediate public functions, private API and model laws) (as a `theorem Theorems.…` proved by
  the spec theorem, with its `#guard_msgs` axiom check) only when its proof is complete and its spec
  is `REVIEWED`, and add its row to the matching table of `specs/README.md`;
- definitions used only by internal statements go to `proofs/Proofs/Defs/` (imported from
  `Proofs.lean`), the others to `specs/Defs/`. Exception (human decision 2026-11-28):
  `TranscriptV1Fits` and `TranscriptV2Fits` stay in `specs/Defs/CodecState.lean`, signed off there,
  although since the intermediate public functions R08 and R14 moved to
  `proofs/Proofs/Internal/Model/RequestState.lean` only internal statements use them; moving them
  would be a `Defs` change that reopens their review. Likewise (human decision TRRD11 (1),
  2026-12-14) `isValidToolName` and `toolNameChars` stay in `specs/Defs/Handler.lean`, although
  since the intermediate public function HS01 moved to
  `proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean` only internal statements (HS01,
  HS02) use them.

Statements awaiting proofs stay in `specs/Drafts/`. A proof with `sorry` is never merged: every
library sets `warningAsError`, and CI fails on any warning in this project's files. The claims in
[`SPEC/`](SPEC/README.md) end in `:= sorry` because VeriLib wants them so; each repeats a statement
that is proved here, and only the spec owner chooses, adds or changes them.

## Toolchain, translation and patches

- [`docs/TOOLCHAIN.md`](docs/TOOLCHAIN.md): the pinned toolchain (changing the Aeneas `rev` is
  its own PR), installing, the Charon settings (`exclude`, `opaque`), translating, what to do
  when translation fails, calls into other crates, the translated configuration, the commands,
  the linkage check and CI.
- [`trusted/patches/README.md`](trusted/patches/README.md): the rules for translation patches,
  Rust source changes and generated files (never edited), the registry of the patches, the
  checklist for adding a patch at the end of a verification cycle, and the checklist for an
  Aeneas/Charon upgrade.

## Specifications

### What a statement means

Aeneas translates each function into the `Result` monad, where panics, arithmetic overflow and
out-of-bounds indexing become failure. A spec of the form `f x ⦃ r => P r ⦄` therefore says that
`f x` **terminates without panicking** and that its result satisfies `P` (plan Section 3).
Preconditions (hypotheses on the inputs) say when the function is guaranteed not to panic. A weaker
precondition gives a stronger result.

### Deciding the public API specs

Once the translation is complete, we decide which public API items we care about and what each one
should guarantee. The spec statements are the part that has to be trusted, so they are reviewed
before any proof work starts:

1. Draft the statements (and the definitions they need in `specs/Defs/`), in `specs/Drafts/`.
2. **At least two agents review them independently.** Is each one faithful to the Rust source and
   documentation and the intended behaviour? Is it strong enough to be useful? Does it accidentally
   assume what it should prove?
3. **A human then checks** and signs off on the statements.

A specification is signed off before it is proved. Any change to a signed-off statement re-opens
its review. A proof worker that finds a signed-off specification false returns a counterexample; it
does not weaken the statement, and the spec returns to `DRAFT`.

What a good statement looks like:

- It describes the pinned Rust behaviour, including the `Ok` case and every `Err` variant, in the
  Rust order of checks, with exact boundaries.
- It gives the later steps what they need (transcripts, exact output format, error results), but
  need not go further. Functions that may be called from outside the known call sites have
  specifications that make no assumptions about their callers.
- It does not simply restate the implementation (except for very trivial functions): a
  specification that mirrors the translated code proves nothing beyond translation. Use
  mathematical abstractions rather than implementation primitives. For example, state a MAC
  transcript as a byte-list concatenation (`DOMAIN_V1 ++ be64 (len ad) ++ ad ++ body`) rather than
  as a sequence of `update` calls, and state expiry decoding as a signed big-endian integer rather
  than as `from_be_bytes` on a slice.
- Weaker specifications are often easier to prove, for people and the machine, and the difference
  can affect build time. If a proof is particularly expensive, check whether a weaker statement
  would still serve its callers.

### Definitions (`Defs`)

`formal/specs/Defs/` holds the definitions that public statements are written in (`Bytes`,
`IntParse`, `JsonRpc`, `Wire`, `CodecState`, `RequestState`, ...); those used only by internal
statements are in `proofs/Proofs/Defs/` (human decision). Exception (human decision 2026-11-28):
`TranscriptV1Fits` and `TranscriptV2Fits` stay in `specs/Defs/CodecState.lean`, signed off there,
although since the intermediate public functions R08 and R14 moved to
`proofs/Proofs/Internal/Model/RequestState.lean` only internal statements use them; moving them
would be a `Defs` change that reopens their review. Likewise (human decision TRRD11 (1),
2026-12-14) `isValidToolName` and `toolNameChars` stay in `specs/Defs/Handler.lean`, although since
the intermediate public function HS01 moved to
`proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean` only internal statements (HS01,
HS02) use them. For example:

- `Defs/Wire.lean`: `splitOn` components, `be64`, transcripts, framing and expiry.
- `Defs/RequestState.lean`: codec outputs and error predicates.
- `Defs/CodecState.lean`: the codec-state predicate `CodecValid` enforced by the keyring
  constructors (single-key codecs unconstrained; key ids pairwise distinct), its clauses, key
  lookup, and the expected results of the opening functions E09–E11.

Rules:

- Each definition has a docstring that says what it denotes, and the Rust lines (at the pinned
  commit) or plan section it models.
- Prefer mathematical objects (`List UInt8`/`List U8`, `Nat`, `Int`) over machine types, except
  where the machine width is part of the claim. State conversions explicitly, e.g. signed
  big-endian decoding of 8 bytes.
- Do not restate the implementation step by step.
- `Defs` contains no axioms. Anything taken on trust belongs in `formal/trusted/`.

### External models

`formal/trusted/Rmcp/FunsExternal.lean` and `TypesExternal.lean` declare everything Aeneas does not
translate (plan Section 4). Organise `FunsExternal.lean` in sections: HMAC, Base64, standard
library, clock, and the Phase 2 sections (strings and `Arc`; `Option`, `Result`, slices and ranges;
integer parsing; IP addresses), plus later sections for later targets.

- **No `axiom` in `trusted/`** (human decision). Each external function is a `def` with the
  generated name and signature, and each external type a `structure` (or an `inductive` where Rust
  has a union or enum, e.g. `MaybeUninit`, `IntErrorKind`), keeping the template's `@[rust_fun]` or
  `@[rust_type]` attribute where it has one (the template gives none to the opaque `rmcp` functions,
  `prim` and `now_ms`). What a model cannot compute is an `opaque` constant in the namespace
  `ExtModel` (for example `hmacSha256`, `sipHash13`, `nowMs`, `randomState`, `serdeJsonFromSlice`),
  which adds no axiom; a function external returns `ok` of it, and an external type may be defined
  over one (`url::Url` over `UrlCarrier`). `trusted/axioms.lock` stays empty. Adding an axiom again
  is a human decision.
- **Never a bare `Result` axiom.** Do not write `axiom f : … → Result T`; it asserts nothing
  returns, so proofs through it get stuck. Give an exact model as a definition, or `ok` of an
  opaque value: `def hmac_sha256 k m := ok (hmacSha256 k m)` with `opaque hmacSha256`.
- **No models on merged types.** Do not model or axiomatise a function whose Lean type merges
  distinct Rust types (for example `size_of`, where `T` and `&T` share a Lean type); state the fact
  as a hypothesis on the spec instead. Exception (lead decision, patch 07): a model whose value does
  not depend on which of the merged Rust types is meant is allowed, e.g. the identity model of
  `Option::copied` (`Option<&T>` and `Option<T>` share a Lean type).
- **Own terms.** Each model describes its primitive on its own terms, never by referring to a target
  function, and never assumes that a target function is correct.
- **As few and as weak as possible.** State only what the proofs need.
- **Laws are theorems.** Laws about the models (such as the Base64 round trip
  `b64Decode (b64 x) = some x`) are theorems in `proofs/Proofs/External/`, not assumptions.
- **Justify and record.** Each model's docstring cites the Rust source it encodes (pinned crate or
  `rust-src` file and lines) and states its exceptions (panics or behaviour it does not model). The
  model is listed in the trusted base, [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) ("External
  models"; summary in [`specs/README.md`](specs/README.md), "What you must trust"), and
  `formal/trusted/evidence/README.md` names the Rust tests that check it (concrete vectors from the
  real crates, in `mod tests`). For example:

  ```lean
  /-- [rmcp::model::request_state_wire::prim::b64_decode]: ...

  **Model:** `ok (b64Decode input)`. `URL_SAFE_NO_PAD` (`base64-0.23.1`,
  `src/engine/general_purpose/mod.rs` line 472) decodes strictly: padding, foreign bytes,
  a length `≡ 1 (mod 4)` and non-zero trailing bits are errors. -/
  def model.request_state_wire.prim.b64_decode (input : Slice Std.U8) :
      Result (Option (alloc.vec.Vec Std.U8)) := ...
  ```

- **Pin dependencies.** Pin any dependency version a model relies on in `PINNED_DEPS` of
  `scripts/aeneas-translate.sh` ([Pinned toolchain](docs/TOOLCHAIN.md#pinned-toolchain)).
- **Consistency.** Not needed while `trusted/` declares no axiom (a definition or an `opaque`
  constant cannot prove `False`). An axiom added again needs a consistency model in
  `proofs/Proofs/Consistency/<Group>.lean`, instantiating the opaque functions with a concrete model
  and proving every axiom of the group for it.
- **Not visible in axiom lists.** `#print axioms`, the `#guard_msgs` lists and `axioms.lock` show
  axioms only: the external models (definitions, structures, `opaque` constants) do not appear
  there, so a change to a model is caught only by review of `formal/trusted/`. A proof may use a
  model only once it is signed off.

### Native-code axioms and what must be trusted

The rule for `native_decide`, `bv_decide` and the generated `toStr` side conditions, and the list
of what a proved spec rests on, are in [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md)
("Native-code axioms and compiler-trusting tactics", "What must be trusted").

### Spec files

**Public and internal** (human decision). `formal/specs/Specs/` holds only statements about the
**top-level** public rmcp API: functions `pub` in upstream rmcp that no other verified function
calls (human decision 2026-11-28). A public function that another verified function calls (directly
or through helpers; that caller may itself be top-level, intermediate, private, crate-internal or
patch-only, human decision 2026-12-08) is an **intermediate** function: it is verified as well, but
its statement, like the consequences of a `Defs` model that call no Rust function, goes to
`proofs/Proofs/Internal/<Rust path>.lean`, and so do the compositions that mention an intermediate
function. Compositions of top-level functions stay in `Specs/`. Statements about private,
crate-internal (`pub(crate)`) and patch-only functions, and the laws of the external models, are
restated in the same format in `proofs/Proofs/Internal/<Rust path>.lean` (the model laws in
`proofs/Proofs/Internal/External.lean`). Each file's module docstring starts with a summary table
(ID, function, guarantee, assumptions), and `specs/README.md` indexes every guarantee in plain
English.

There is one spec file per Rust source file, mirroring its module path:
`Specs/Model/RequestStateWire.lean`, `Specs/Model/RequestState.lean` (Phase 1); `Specs/Model.lean`,
`Specs/Model/Task.lean`, `Specs/Transport/Common/ClientSideSse.lean`,
`Specs/Transport/AsyncRw.lean`, `Specs/Transport/StreamableHttpServer/Tower.lean` and
`Specs/Transport/Auth.lean` (Phase 2, plan Section 20); and so on for later targets. The spec file
is everything a reader needs to trust the result: what is claimed and what each claim rests on.

- The module docstring states the translated configuration (`x86_64-unknown-linux-gnu`, the
  feature list of plan Section 15, human decision H1), names the `Defs` the statements use, and
  lists the items of that Rust file that were not translated (plan Section 2.3).
- Statements appear in Rust source order, composition theorems last. Exception (spec owner; widened
  by human decision 2026-11-28): `Specs/Model/RequestState.lean` lists its statements (R01–R15
  without R05, R08, R10, R14) in ID order, with the Rust source order given in its module docstring,
  and the section "Intermediate public functions" of
  `proofs/Proofs/Internal/Model/RequestState.lean` lists R05, R08, R10, R14 in the same ID order, as
  the last section of that file (after the section "R10a, R10b and the model round trip").
- Each statement is restated as a `theorem` in the `Theorems` namespace (as in the
  curve25519-dalek fork's `ForHumans/Theorems`), with the statement text of the signed-off spec,
  proved by the spec theorem it restates (so Lean checks the restated type against the proved one).
  It has a docstring giving the plan ID and a one-line summary, and is followed by its axioms,
  checked by `#print axioms`. If a proof starts using a new axiom, the check fails the build, so the
  change must appear as a diff of the spec file and in the PR footer.
- Names: `Theorems.<last module segment>.<Type>.<function>` without `_spec` (`<Type>.` only for
  methods; free functions are `Theorems.<last module segment>.<function>`), e.g.
  `Theorems.request_state_wire.parse_rs1`, `Theorems.request_state.RequestStateCodec.open_at`,
  `Theorems.model.JsonRpcMessage.into_request`, `Theorems.async_rw.is_standard_method`. The laws of
  the external models are `Theorems.External.<original name>`, keeping the original name, because a
  shorter one could shadow a Rust function name that the statements mention. Failing-case
  companions, joint lemmas and compositions are named after their statement.
- Exception (spec owner; widened by human decision 2026-11-28): the public statements of
  `Specs/Model/RequestState.lean` and of the section "Intermediate public functions" of
  `proofs/Proofs/Internal/Model/RequestState.lean` (R05, R08, R10, R14, moved there verbatim) use
  the abbreviations of `Defs.CodecState` and readable binder names, so their text differs from the
  spec theorems in `proofs/Proofs/Model/RequestState/` (the binder renaming map is in the "Proofs"
  paragraph of `Specs/Model/RequestState.lean`); Lean still checks each restated type against the
  proved one, and each was checked definitionally equal (`rfl`) to its signed-off text.
- Layout variant (task model, 2026-11-29, recorded with decision QS1 in README): when a signed-off
  statement names the function unqualified inside its namespace (e.g. `new`, `status`), the
  restatement may sit in that namespace and be declared `theorem
  _root_.Theorems.<segment>.<Type>.<function>`, so that the signed-off text elaborates unchanged;
  the proof term is the fully qualified spec theorem. The reviewer checks that the restated type is
  the spec theorem's type (e.g. `Expr.eqv` up to the names of auxiliary `match` constants), so no
  other `new`/`status` in scope is captured.
- Add a statement here only when its proof has no `sorry` and its specification is `REVIEWED`.

```lean
open rmcp.model.request_state_wire  -- for `Rs1Parts`; the function is still named in full

/-- W08 `parse_rs1`: `Some {body, tag}` iff the token splits on `.` into
`["rs1", body, tag]`. -/
theorem Theorems.request_state_wire.parse_rs1 (s : Slice U8) :
    rmcp.model.request_state_wire.parse_rs1 s ⦃ (r : Option Rs1Parts) =>
      r = Defs.parseRs1 s.val ⦄ :=
  rmcp.model.request_state_wire.parse_rs1_spec s

/--
info: 'Theorems.request_state_wire.parse_rs1' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.request_state_wire.parse_rs1
```

Use exactly this form: a bare `#guard_msgs in` (no options such as `drop`, `whitespace` or
`substring`) followed by one `#print axioms` line; `scripts/lean-guard.sh` rejects any other. The
docstring therefore matches the complete message, which prints the full name of the theorem.
Expected builtin axioms are `propext`, `Classical.choice` and `Quot.sound`; any other axiom in a
list must be a recorded trust item.

### Status vocabulary

Results use the status vocabulary of plan Section 6, with four independent fields per function:
`translation`, `spec` (`DRAFT`, `REVIEWED`), `linkage` (`ORIGINAL`, or `patch-NN` when the
translation depends on translation patch NN), and `proof` (`CHECKED` when Lean checks it without
`sorry`). A function is called **verified** only when `proof: CHECKED`, `spec: REVIEWED`,
`linkage: ORIGINAL`, and its axioms are all in the trusted base. For a Phase 2 target (`Mxx`, `Txx`,
`Axx`) and any other target claimed `ORIGINAL`, `ORIGINAL` additionally requires
`scripts/check-original-linkage.sh` to pass on the head commit (plan Section 19); while that check
has not run in CI, `ORIGINAL` is only pending.

Only a human may set `spec: REVIEWED` or accept a task. A deadline never changes a status, and an
accepted blocker report closes the task of reporting, never the function's proof.

## Proofs

Proofs are added for everything else: the public specs, plus whatever lemmas about internal
functions they need. Proofs need no trust review (Lean checks them); they are reviewed for style,
layering and build time. A proof is never merged with `sorry`; a statement whose proof is not
finished stays in `specs/Drafts/`, with an issue open for it. Where available, a Lean LSP / Beam MCP
(goals at a point, run a tactic, `#print axioms`) speeds this work; it is an optional aid.

### Proof files

Phase 1 has one proof file per Rust item, under `proofs/Proofs/Model/RequestStateWire/` for `Wxx`
and `proofs/Proofs/Model/RequestState/` for `Exx`. Phase 2 (plan Part II) instead uses one file per
Rust type or module, holding several targets: `Proofs/Model/{JsonRpcMessage,NumberOrString,Task,SamplingContent,Reference}.lean`
for `Mxx` and `Proofs/Transport/{ClientSideSse,AsyncRw,Tower,Auth}.lean` for `Txx`/`Axx` (plan
Section 20). Other translated code mirrors the Rust module path below `Proofs/Model/`, for example
`Proofs/Model/Transport/StreamableHttpServer/Tower/HostIsAllowed.lean`.

- The file holds the function's spec theorem together with any lemmas needed only for its proof.
  Lemmas usable elsewhere go in a shared file (e.g. `Proofs/Model/RequestState/Common.lean`); shared
  lemmas about `b64`, `dot` or the HMAC model are not duplicated per function.
- The file is named after the function (Phase 2: the type or module) in UpperCamelCase: for
  `open_rs1_at` the file is `OpenRs1At.lean`. File names are fixed by the table in plan Section 5
  (Phase 1) and the tree in plan Section 20 (Phase 2).
- The file contains a module docstring immediately after the imports. It explains the function
  concisely, and gives the plan ID, the Rust source path, and the line at the pinned commit (for a
  patched target: the line in the patched copy; for an unmodified target: the line at upstream
  `7caec76`):

  ```lean
  /-!
  # Spec theorem for `open_rs1_at` (E09)

  Opens an `rs1` token: parses three `.`-separated parts, decodes body and tag, verifies the tag
  against the configured keys, then checks expiry.

  Source: "crates/rmcp/src/model/request_state.rs", line 620 at `<pinned commit>`
  -/
  ```

- Further details or an overview of the proof can go in other comments if useful. Docstrings explain
  the statement, the Rust lines it covers, and its assumptions; they do not narrate proof
  development.
- Laws about the external models are theorems in `Proofs/External/<Group>.lean`; consistency models
  (only if an axiom is added again) go in `Proofs/Consistency/<Group>.lean`.

### Spec theorem style

State every function spec theorem with the Aeneas `⦃ ... ⦄` WP syntax of the pinned Aeneas library.
The canonical layout is below; the argument types are illustrative, so use the generated signature
from `formal/translation/Rmcp/Funs.lean`:

```lean
/-- **Spec theorem for `rmcp::model::request_state::RequestStateCodec::open_rs1_at`**

Concise natural language description of the spec, including its arithmetic domain and target
width where relevant. -/
@[step]
theorem open_rs1_at_spec (self : RequestStateCodec) (sealed : Str)
    (associated_data : Slice U8) (now_ms : I64) (h : CodecFallbacksKnown self) :
    open_rs1_at self sealed associated_data now_ms ⦃ (result : Result (Vec U8) Error) =>
      post_condition_1 ∧
      post_condition_2 ⦄ := by
  ...
```

- The theorem is about the translated definition in `Rmcp/Funs.lean` (or the external in
  `FunsExternal.lean`), with its current full generated name, not a local copy.
- Add the attribute `@[step]` so that the Aeneas `step` tactic can use the theorem in callers. Start
  a new line after the attributes.
- Name the theorem after the function with the suffix `_spec`; its identifier must be the **full
  generated name** of the function with that suffix. The failure-case companion is
  `<generated name>_fail`.
- Open namespaces so that the identifier prefix does not clutter the statement while the theorem
  identifier is still the full name. For a spec theorem for
  `rmcp.model.request_state.RequestStateCodec.open_rs1_at`, open
  `namespace rmcp.model.request_state.RequestStateCodec` earlier in the file and `end` it later.
- Put arguments and preconditions (`(a : argType)`, `(h : pre_condition)`, ...) after the name and
  on following lines. Name the arguments exactly like the parameters of the Rust function.
- Immediately after the main `:` of the theorem, start a new line with the function application and
  the WP binder: `fun_name a b ⦃ (result : resultType) =>`.
- Always give `result` its type; this needs brackets to parse.
- Write postconditions as a conjunction `post_condition_1 ∧ post_condition_2 ∧ ...` inside
  `⦃ ... ⦄`. When the function returns a Rust `Result`, cover the `Ok` case and every `Err` case,
  for example with a `match result with` whose arms are listed in the Rust order of checks.
- Indentation:
  - `@[step]` tag and `theorem fun_name_spec` line: 0 spaces
  - arguments, preconditions, and the line with the function application: 4 spaces
  - postconditions `post_condition_i ∧`: 6 spaces
  - proof body: 2 spaces

A draft in `specs/Drafts/` uses the same layout, with the proof replaced by `sorry`; it is never
built.

### Hypothesis conventions

- Write a no-overflow domain as a named hypothesis (e.g.
  `(h_no_overflow : 4 * ((n + 2) / 3) ≤ Usize.max)`), and mention it in the docstring, together with
  the fact that it matches debug-build semantics. (Aeneas models overflow as failure, matching
  debug builds only; release builds wrap.)
- Write a target-width assumption as a named hypothesis (e.g.
  `(h64 : System.Platform.numBits = 64)`), used only where the claim depends on it.
- Take the codec-state invariant as a hypothesis built from the definitions in
  `Defs/CodecState.lean`, and only the clauses the function needs: `CodecFallbacksKnown self` for
  E09/E11, `FallbacksKnown keys rs1_fallbacks` for E09a, none for E10 (spec-owner decision).
  Composition theorems may take the whole predicate `CodecValid self`, which implies each clause.
  Do not restate a clause inline.

### Composition theorems

Round-trip and dispatch theorems that span several functions are proved in
`proofs/Proofs/Model/RequestState/Roundtrip.lean` (`frame_roundtrip` in
`Proofs/Model/RequestStateWire/Frame.lean`), and restated at the end of the spec file of the
corresponding Rust file. Phase 2's C01–C05 are proved in the proof file of the targets they combine
(plan Section 20, e.g. C03 in `Proofs/Model/JsonRpcMessage.lean`) and restated at the end of that
Rust file's spec file.

- Theorem names say what the result is, following the Mathlib naming guidelines and the names of
  plan Section 5 (`rs1_roundtrip`, `open_at_roundtrip_rs2`, ...) or plan Section 16.4 for Phase 2
  (`SseEventSizeLimiter.observe_append`,
  `AuthorizationManager.is_disallowed_metadata_ipv6_eq_of_embedded_ipv4_eq_ok_some`, ...), rather
  than `<function>_spec`; round-trip theorems may be named `<function>_roundtrip`. They are not
  tagged `@[step]`.
- The docstring lists every premise of the round trip in words (body length, expiry, same
  associated data, key or kid conditions), and says which translated functions the theorem is
  about.
- A theorem that takes successful calls as hypotheses (`f args = ok r`) says in its docstring that it
  covers only successful calls and does not show that any call succeeds.

### Lean style

This applies to hand-written Lean in `formal/` (`trusted/`, `specs/`, `proofs/`). Generated files
under `formal/translation/` are not subject to it. Rust code follows the repository's
`rustfmt.toml`, `clippy.toml`, and the [contribution guide](../docs/CONTRIBUTE.MD). We follow the
[Mathlib style guide][mathlib-style], with the additions below.

**Header and imports.** File headers of hand-written Lean files have the form:

```lean
/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Cool
-/
```

- The copyright holder is the author or their current employer.
- Add anyone who has made significant contributions to the file to the author list, in the order in
  which they first edited it. There are no strict rules on what qualifies: list the people we would
  ask about the design or development of the file.
- AI tools are never listed as authors, including when they drafted the specification or proof;
  disclose AI drafting in the PR instead ([AI contributions](#ai-contributions)).
- List imports immediately after the file header, without empty lines.

**Flexible tactics.** Flexible (non-terminal) tactics make proofs fragile and harder to maintain.
Avoid them as much as possible:

- **`simp`**: use `simp?` to obtain the explicit lemma list, then replace it with `simp only [...]`.
  This makes the proof deterministic and resistant to changes in the simp set.
- **`simp_all`**: same rule; use `simp_all?` to obtain `simp_all only [...]`.
- **`grind`**: prefer more targeted alternatives (`omega`, `decide`, `bv_omega`, explicit
  rewriting) where feasible.
- **`exact?`** / **`apply?`**: use these *interactively* to discover the right lemma, then replace
  them with the explicit `exact` or `apply` call.

When a flexible tactic is genuinely the best option (e.g. a `simp` that closes a goal and whose
lemma list would be impractically long), document why in a short comment. These rules are the
target for merged proofs; during phase B a working proof that uses flexible tactics is acceptable,
and phase C replaces them without changing any statement. Prefer an existing Aeneas, Mathlib or
local lemma to rebuilding infrastructure, and do not add unused helpers.

**Concrete vectors.** A statement about concrete values (a test vector, a finite case check) is
closed by `decide +kernel` or by `rfl`, both checked by Lean's kernel, never by `native_decide` (or
`decide +native`, `bv_decide`), which trusts compiled code and adds a native-code axiom (see
[`docs/TRUSTED_BASE.md`, "Native-code axioms and compiler-trusting
tactics"](docs/TRUSTED_BASE.md#native-code-axioms-and-compiler-trusting-tactics)).

**Linters and banned words.** Resolve linter warnings rather than suppressing them: every warning
fails the build. Do not leave `#check`/`#eval` leftovers. The only `#print` allowed is
`#print axioms` under a bare `#guard_msgs in` in spec files. The full list of words and constructs
that `scripts/lean-guard.sh sources` rejects is in [`docs/TOOLCHAIN.md`
"Commands"](docs/TOOLCHAIN.md#commands); the contributor-facing summary is in [Guard rules for
hand-written Lean](#guard-rules-for-hand-written-lean). The check is textual, so these words are
rejected in comments and docstrings too: write "placeholder" or "unproved" for sorry, "assumption"
or "postulate" for axiom, "foreign" for extern, "unchecked" for unsafe, "grammar" or "notation" for
syntax, "set up" for initialize and "input/output" for IO in prose. Only `#guard_msgs` may be
written as prose in backticks (`` `#guard_msgs` ``).

**Heartbeats.** Keep `set_option maxHeartbeats` increases to the minimum needed, and scope them to a
single declaration with `set_option ... in`. Use multiples of **200000** as the standard increment
(e.g. 400000, 800000). If a proof needs a very large budget, split it into helper lemmas.

**Formatting.**

- Limit all lines to 100 characters. Exempt: header lines copied verbatim from the Aeneas templates
  (`/-- [<rust name>]:`, `Name pattern: [...]`) and Markdown table rows, which cannot be wrapped.
- In multi-line comments, wrap only when necessary: use as much of the 100-character limit as
  possible before breaking.

**Naming.** Name definitions and theorems (except function spec theorems) following the
[Mathlib naming guidelines][mathlib-naming]: theorems snake_case named after their statement,
definitions lowerCamelCase (also when `Bool`-valued), types, structures and `Prop`-valued
definitions UpperCamelCase; constructors and `≠` are written in lower case inside theorem names
(`map_err_ok`, `ne_dot_of_mem_b64`). Acronyms are written as words, as in the Rust names
(`ipv4Value`, `embeddedIpv4`, `utf8Bytes`, `parseI64`, `previousWasCr`; human decision). Project
conventions kept beside Mathlib's (human decision): a function spec theorem is
`<generated name>_spec` and its failure-case companion `<generated name>_fail`; round-trip theorems
may be named `<function>_roundtrip`. Generated Aeneas names are never renamed.

## Building and checking

```bash
cd formal
../scripts/lean-guard.sh sources            # lakefile, manifest pins, banned words and constructs
lake exe cache get
set -o pipefail; lake build --wfail 2>&1 | tee .lake/build.log    # .lake/ is git-ignored
../scripts/lean-guard.sh build-log .lake/build.log  # no warning or error line
../scripts/lean-guard.sh axioms             # only after a successful build: axioms, kernel replay
../scripts/lean-guard.sh claims             # only after a successful build: SPEC/ against the proved theorems
../scripts/lean-guard.sh aeneas-archive     # Aeneas archive and installed build match the digest
```

Stale `.lake` artifacts can hide a missing import or an unbuilt module. When in doubt, build the
changed module explicitly, for example `lake build Proofs.Model.RequestState.OpenAt`.

For Rust-side changes:

```bash
cargo test -p rmcp --no-default-features --features request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,auth-enterprise-managed,skills-fs,macros --lib   # macros: upstream tests need it
(cd .llbc/work/crates/rmcp && RUSTUP_TOOLCHAIN=nightly-2026-11-25 cargo test --locked --no-default-features --features request-state,server,client,client-side-sse,transport-streamable-http-server,transport-streamable-http-client,auth,auth-enterprise-managed,skills-fs,macros --lib)   # the patched copy: patch 18 (hunk R1, human decision OD1) needs #![feature(register_tool)], so the work copy's rust-toolchain.toml (1.96) fails with E0554; CI sets the same RUSTUP_TOOLCHAIN
cargo +nightly-2026-11-25 clippy -p rmcp --no-default-features --features request-state --lib -- -D warnings   # the pinned nightly of the translation (rust-toolchain.toml, also in the work copy, selects 1.96, whose clippy reports nonminimal_bool in the z16 tests with --tests); clippy stays on request-state: with the widened features, upstream helpers are unused (dead_code)
cargo +nightly fmt --check
just fix                   # fmt and clippy fixes, see CONTRIBUTE.MD
```

### Build gate

Every `[[lean_lib]]` sets `leanOptions = { warningAsError = true }` (human decision); `Rmcp`, the
generated translation, and `RmcpExternal`, the trusted models, also set `autoImplicit = false`
(human decisions XD3, XD9), so that an undefined name is a build error instead of a silently
auto-bound variable. CI runs `lake build --wfail`, so any warning (including `sorry`, and warnings
replayed from dependencies) fails the build; the `#guard_msgs` checks run as part of the build.
`scripts/lean-guard.sh` adds the `sources`, `build-log`, `axioms`, `claims` and `aeneas-archive`
checks, because a file could switch the option off, hide messages, add declarations without a kernel check,
or run code during the build. What each check does, and its limits, is in [`docs/TOOLCHAIN.md`
"Commands"](docs/TOOLCHAIN.md#commands); run `axioms` and `claims` only after a successful `lake build`.

### Guard rules for hand-written Lean

The rules you will meet as a contributor (`sources` is textual, so comments and docstrings count;
see [Lean style](#lean-style) for the prose replacements):

- No `sorry`, `admit`, `native_decide`, `bv_decide`, `decide +native`, `implemented_by`, `extern`,
  `unsafe`, `warningAsError`, `debug.` options, or `set_option linter.<name> false` anywhere outside
  `translation/` (`trusted/` included), and no `axiom` outside `trusted/`. The linter exceptions
  (human decisions): exactly one `set_option linter.dupNamespace false in` in
  `trusted/Rmcp/FunsExternal.lean`, directly before the docstring, attributes and `def` of
  `zeroize.Zeroize.Blanket.zeroize`, whose Aeneas name repeats `zeroize`, and exactly one directly
  before the docstring, attributes and `def` of `alloc.borrow.Cow.Insts.CoreBorrowBorrow.borrow`
  (decision TRRD4), whose name repeats `borrow`; and exactly one in
  `trusted/Rmcp/TypesExternal.lean`, directly before the docstring, attribute and `structure
  bytes.bytes.Bytes` (decision
  TRD6), whose name repeats `bytes`. The exception for `sorry`: the end of a claim in
  `SPEC/Challenge/`, in a file of the fixed form, whose text is that of the one built and restated
  theorem of the same full name ([`SPEC/README.md`](SPEC/README.md)).
- `set_option autoImplicit` / `relaxedAutoImplicit` only with the value `false` (quoted or not,
  `… in` form included); in `translation/` these option names may not occur at all (human decision
  XD3: the generated `Rmcp` library sets `autoImplicit = false`, as does `RmcpExternal` (XD9), so
  an undefined name is an error).
  No comment between `set_option` and its value, and the linter rule also catches `«…»`-quoted
  name components (`set_option «linter».x false`).
- Nothing that runs or registers a metaprogram during the build (`#eval`, `run_cmd`, `elab`,
  `macro`, `syntax`, `initialize`, `simproc`, the metaprogramming monads, metaprogram attributes,
  ...). `notation`, `infix`, local instances and `simp` attributes are allowed. Write a custom tactic
  out inline; a separately reviewed tactic module would be a human decision (the ban stays
  everywhere).
- `#guard_msgs` only in `specs/Specs.lean`, `specs/Specs/` and `proofs/Proofs/Internal/`, and only
  as a bare `#guard_msgs in` followed, on the same or the next line, by exactly one
  `#print axioms <name>` that ends the line. Written in backticks on both sides it is prose and
  skipped; this covers only `#guard_msgs`, not the banned words.
- No identifier in the namespace `rmcp` and no `export` in `trusted/`
  ([`docs/TRUSTED_BASE.md` "Namespace rule for
  `trusted/`"](docs/TRUSTED_BASE.md#namespace-rule-for-trusted)).
- No symlinks under `formal/`.
- Generated files get the same rules, with two exceptions: a word excused at a line pinned in
  `trusted/translation-pins.txt` (only while the file has the pinned sha256; review reads each
  pinned line in context), and (human decision) the word `macro` inside the exact Aeneas phrase
  "this code is generated from a macro invocation at:" on a line that is exactly an Aeneas
  `Source: '…', lines …; this code is generated from a macro invocation at: '…', lines …` docstring
  line. In `translation/`, Aeneas's `set_option linter.* false` is allowed, `#guard_msgs` is banned,
  and `axiom` is banned except in the unbuilt `*_Template.lean` files, which are exempt.
- `sources` first runs `lean_guard.py selftest`, which checks these exact exemptions.

Axiom locks: every trusted or native-code axiom reachable from a `Defs`/`Proofs`/`Specs` constant
must be in `trusted/axioms.lock` or `trusted/native-axioms.lock` with its statement hash. A lock
entry for a declared but unused axiom is reported as "unused (allowed)" (a reviewed model may be
locked early); an entry for an axiom no longer declared, or with a different statement hash, fails.
An unused, unlocked axiom is not checked, so reviewers of `trusted/` read such changes in the
diff.

The guard is defence in depth, not complete: its rules are textual, the metaprogramming list cannot
be exhaustive, and only the import closure of the default targets is built and audited. Reviewers
still check for metaprogramming and review `trusted/` by hand.

### CI

The three workflows, the linkage check and the residual limits CI accepts are in
[`docs/TOOLCHAIN.md`, "CI"](docs/TOOLCHAIN.md#ci) and
["What CI checks"](docs/TOOLCHAIN.md#what-ci-checks). A PR is ready only when all three
workflows pass.

## PR workflow and format

### Scope of a PR

All verification PRs must advance a step (`Sxx`) of the plan, or close an open issue in the
project, unless special circumstances are justified. Whenever possible, a PR covers exactly one
step and one function (`Wxx`, `Exx`, or Phase 2 `Mxx`, `Txx`, `Axx`; likewise later IDs). Keep its
scope as small as possible, ideally not exceeding ~500 LOC of hand-written Lean and Rust.
Regenerated translation output, refactoring, and documentation do not count towards that limit.

Keep these kinds of change in separate PRs:

- a source refactor or Aeneas `rev` bump,
- a change to the Charon settings or a translation patch, with the regenerated translation,
- an external model (or axiom),
- a specification,
- a proof of an already signed-off specification.

A specification and its proof may share a PR only if the specification was signed off in an
earlier review round on that PR, and was not changed afterwards to make the proof go through.

Discuss with the others working on the project before starting a PR, to avoid duplicate work.

PRs are reviewed when marked as ready (not a draft) and all checks have passed. After the PR is
created (or marked as ready), hold off on meaningful changes until after the review, so that
reviewers do not look at outdated code. After review the author is responsible for merging the
accepted PR, and is expected to do so promptly.

### Recording results

Every PR that advances a step records its result in the same PR:

- **[`specs/README.md`](specs/README.md)**, the guarantee index: a row for every statement added to
  a spec file, and the "What you must trust" summary whenever a patch, external model, axiom,
  exclusion or opaque item is added, removed or changed;
- **[`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md)** (and the
  [patch registry](trusted/patches/README.md#registry)): the same trust changes in full.
- **"The contract", "Bugs found" and "Open items" of [`README.md`](README.md)** (bug details in
  [`docs/FINDINGS.md`](docs/FINDINGS.md), decisions in [`docs/DECISIONS.md`](docs/DECISIONS.md)):
  status (with the vocabulary of [Status vocabulary](#status-vocabulary)), bugs found, and open
  items, including blockers with a minimal reproducer. It lists only actual results and names open,
  blocked and patched functions as such.
- **The commit message and PR body** carry the review and sign-off record: who drafted (human, or
  AI tool and model), who reviewed (each independent review), and who signed off; the exact
  commands run on the head commit with their exit status; the Aeneas tag and the commit translated;
  axioms and models added or changed; and the reviewer decision.

Only a human may set `spec: REVIEWED` or accept a task ([AI contributions](#ai-contributions)).

### PR format

**Title:** verification PRs name the step, function ID, and Rust function, for example
"S07 E01: specify and prove `open_authenticated_body` in `request_state.rs`". Other PR titles use
imperative present tense ("add" not "added") and no trailing period.

**Body:**

- The first paragraph must start with "This PR". Use imperative present tense.
- Include motivation, and contrast with previous behaviour where relevant.
- Do NOT use markdown headings (## Summary, ## Test plan, etc.) in PR bodies.
- Include the full Rust name of each function the PR concerns (e.g.
  `rmcp::model::request_state::RequestStateCodec::open_rs1_at`) so that automation can find it.
- State the commands run on the head commit and their results.
- Report the build time of changed proof files when it exceeds a few seconds, and justify
  regressions. All PRs are expected to consider their impact on verification and CI time.

**Footer:** mandatory, and must contain:

- **Breaking changes (if any):** changes to a signed-off specification, `Defs` definition, axiom,
  exclusion, or theorem name, each with justification and the consumers it affects.
- **Trust changes (if any):** every axiom, external model, patch, `exclude`, or `opaque` entry
  added, removed, or changed, and every `#guard_msgs` axiom list that changed.
- **AI disclosure:** one line per AI-drafted or AI-reviewed artifact; see
  [AI contributions](#ai-contributions).
- **Referencing issues:** closed issues on a separate line prefixed with `Closes`, e.g.
  `Closes #123, #456`.

**Labels:** PRs are encouraged, but not required, to use the same labels as the issues they close.

## Review and sign-off

Specifications, `Defs` definitions, external models and axioms, patches, `opaque`/`exclude` entries
and Charon setting changes are all part of what must be trusted. Each one gets:

1. **at least two independent agent reviews** (`mcp-review`, in separate sessions, with no access to
   each other's reports), using the [review checklist](docs/REVIEW_CHECKLIST.md),
   recorded in the PR (commit message and PR body); then
2. **sign-off by the named human spec owner**, using the same checklist.

Agent agreement alone never accepts anything; an AI review with no findings does not count as
acceptance. Proofs need no separate trust review: Lean checks them. They are reviewed for style,
layering and build time. The generated translation needs no trust review either: the translation
CI regenerates it.

## AI contributions

AI tools, including the Claude agent roles of plan Section 10, may draft specifications, proofs,
external models, patches, tests, and records, and may review them. The human submitting the PR is
responsible for all of its contents.

**Specifications.** AI-drafted specifications are allowed, under these conditions:

1. **Disclosure.** The PR footer lists each AI-drafted artifact, for example
   `AI-drafted: open_rs2_at_spec statement; Base64 model in FunsExternal.lean`. Record the tool and
   model in the PR body and commit message.
2. **Grounding.** Each drafted clause cites the Rust lines at the pinned commit, or the section of
   plan Section 3 or 4, that it encodes. A clause with no source is a defect, not a design choice.
3. **No self-acceptance.** An AI may not set `spec: REVIEWED`, accept a task, or approve a PR. Every
   AI-drafted specification gets the independent reviews and human sign-off of
   [Review and sign-off](#review-and-sign-off) before any proof of it starts.
4. **Separation of roles.** The agent that drafted a specification may not prove it, and may not be
   one of its reviewers. A proof worker that finds a signed-off specification false returns a
   counterexample; it does not weaken the statement, and the spec returns to `DRAFT`.
5. **Models, patches, and exclusions.** AI-drafted axioms, external models, patches, and Charon
   setting changes follow the same rules, and each needs explicit approval from the spec owner in
   the PR review.

**Proofs.** AI-generated proofs are welcome if they comply with this guide. In phase B any working
proof is acceptable; refinement waits for phase C. The proof worker (`mcp-lean`) edits only its
assigned file under `formal/proofs/Proofs/` and the statement's restated theorem entry in the spec
file. It may not change statements, `Defs`, generated files, or anything under `formal/trusted/`,
and may not add axioms, `sorry`, `native_decide`, or `bv_decide`.

**Authorship.** AI tools are never listed as authors in Lean file headers. Use the commit trailer
convention of the repository for attribution.

## Review checklist

Each independent agent review and the human sign-off follow
[`docs/REVIEW_CHECKLIST.md`](docs/REVIEW_CHECKLIST.md) (procedure, which sections apply, the
core and topic questions, and how to report the review).

[mathlib-style]: https://leanprover-community.github.io/contribute/style.html
[mathlib-naming]: https://leanprover-community.github.io/contribute/naming.html
