/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Rmcp.Funs
public import Defs.Bytes
public import Defs.Skill
public import Defs.Sampling
public import Proofs.Defs.SkillCatalog
public import Proofs.Handler.Server.SkillCatalog

@[expose] public section

/-!
# Internal spec file for `handler/server/skill_catalog.rs` (SC01–SC08, SCC1–SCC5)

| ID | Function | Statement | Guarantee | Premises |
|---|---|---|---|---|
| SC08 | `directory_child` | `directory_child_spec` | `directoryChild`: a `Directory` gives the `Resource` with the URI (SC03), the name (SC02) and the MIME type `inode/directory`; a `File` gives `None` when its URI is not a key of `files`, otherwise the `Resource` with the URI, the name, the stored MIME text and the byte length of the stored bytes as size; `Unsupported` gives `None` | URI fits; stored MIME texts UTF-8 |
| SC07 | `check_walked` | `check_walked_spec` | `walkCheck`: the unsupported message naming the first `Unsupported` entry, checked before the count and the sum; otherwise the limit message with the number of `File` entries and the sum of their sizes when the count is above 512 or the sum above 16777216; otherwise `Ok(())` | message fits; with no `Unsupported` entry, the sum at most `u64::MAX` (O9) |
| SC06 | `is_manifest` | `is_manifest_spec` | `isManifestEntry`: `true` exactly when the kind is not `Directory` and the file name (SC02) is `SKILL.md` byte for byte | path fits a slice when the kind is not `Directory` |
| SC01 | `parent` | `parent_spec` | `(splitAtLastSlash path).1`: the bytes before the last `/`; empty when there is none | none |
| SC02 | `file_name` | `file_name_spec` | `(splitAtLastSlash path).2` (= `Defs.Skill.lastSegment`): the bytes after the last `/`; the whole path when there is none | none |
| SC03 | `uri_of` | `uri_of_spec` | `skillUri`: `skill://` followed by the path with every byte outside the ASCII letters and digits and `-`, `.`, `_`, `~`, `/` written as `%` and two upper-case hexadecimal digits | URI fits |
| SC04 | `is_textual` | `is_textual_spec` | `isTextualMimeType`: the text starts with `text/` or equals one of six literals (a restated table) | none |
| SC05 | `mime_type_of` | `mime_type_of_spec` | the table `mimeTypeOfExtension` (26 rows, restated) at `lowerExtension`, the ASCII-lowered text after the last `.` of the file name; `None` without a `.` or for an extension not in the table | `IsUtf8` of the path |
| SCC1 | SC01, SC02 | `parent_append_file_name` | the file name has no `/`; with a `/` in the path, parent, `/` and file name make up the path; without one, the parent is empty and the file name is the path | none |
| SCC2 | SC03 | `eq_of_uri_of_eq_ok` | two successful calls with the same URI have the same path (O3) | two successful calls |
| SCC3 | SC03 | `uri_of_isEncodedPath_and_decodePercent` | the URI is `skill://` followed by a text of kept bytes and well-formed `%XX` escapes with upper-case digits, which percent-decodes to the path | URI fits |
| SCC4 | SC07 | `check_walked_eq_fail_integerOverflow_iff` | `check_walked` fails with `integerOverflow` exactly when no entry is `Unsupported` and the `File` sizes sum to more than `u64::MAX` (O9) | none |
| SCC5 | SC08 | `directory_child_eq_none_iff` | `None` exactly for an `Unsupported` entry and for a `File` entry whose URI is no key of `files` (no order of `files` involved) | as SC08 |

The 13 statements of the skill-catalog cycle, all internal (the eight targets are private), signed
off by the spec owner (Hoang Le Truong) on 2026-12-25 with their theorem docstrings (decision SCD14;
the draft `formal/specs/Drafts/SkillCatalog.lean` at `04ec0ca`, removed at incorporation), which are
reproduced unchanged; drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`) on 2026-12-24, with
the text fixes after spec review rounds 1–3 (human decisions SCD10–SCD13 of 2026-12-24); the
statements are unchanged since the first draft. Under them, signed off at the translation stage
(human decision SCD9, 2026-12-24, on `9541557`): translation patch 29 (hunks P1, U1, T1, M1, I1, C1
and D1 with the module `prim`; SCD4–SCD6), the Charon `opaque` entry
`rmcp::handler::server::skill_catalog::prim` and the nine exact models of the `prim` functions in
`formal/trusted/Rmcp/FunsExternal.lean` (section "Synchronous helpers of
`handler/server/skill_catalog.rs`"); no `opaque` constant was added. Definitions:
`Defs.SkillCatalog` (`formal/proofs/Proofs/Defs/SkillCatalog.lean`). Index of all guarantees:
`formal/specs/README.md`.

SCC1–SCC5 are companions, kept by human decision SCD12. SCC1, SCC3 and SCC5 follow from the
statements they name and facts about the definitions. SCC2 and SCC4 are stated without the
premises of SC03 and SC07 (SCC2 for any two calls that return, lines 718–728; SCC4 for the
overflow of the `u64` sum, line 430, and for an `Unsupported` entry whose message does not fit,
lines 421–426), so they are proved on the translated functions, not from SC03 and SC07 alone (said
in each docstring). In Rust source order the targets are SC08 (404–417), SC07 (420–439), SC06
(706–708), SC01 (710–712), SC02 (714–716), SC03 (718–728), SC04 (731–742) and SC05 (745–774); the
statements below follow it, the companions last.

**Targets** (human decision SCD1) of `crates/rmcp/src/handler/server/skill_catalog.rs` at upstream
`7caec76`, all private (`fn` without `pub`; `Entry`, `Kind` and `CatalogFile` are private types).
Linkage: `patch-29` for all eight (none translates from the unmodified source; the statements are
about the copy with translation patch 29): SC01 and SC02 through hunk P1
(`prim::rsplit_once_slash`), SC03 through U1 (`prim::uri_scheme`, `prim::percent_byte`, the loop as
`for &byte in path.as_bytes()` with `char::from`), SC04 through T1 (`prim::starts_with`), SC05
through M1 (`prim::rsplit_once_dot`), SC06 through I1 (`!entry.kind.eq(&Kind::Directory)`), SC07
through C1 (`prim::first_unsupported`, `prim::file_count_and_bytes`, `prim::unsupported_message`,
`prim::over_limit_message`) and SC08 through D1 (the closure `|m| m.into()`, SCD5).

**Line citations.** A bare line number is a line of `skill_catalog.rs` at upstream `7caec76`.
"Patched" lines are those of the copy with patches 01–29, the `Source:` lines of `Rmcp/Funs.lean`:
SC08 405–418, SC07 422–431, SC06 699–701, SC01 704–709, SC02 712–717, SC03 720–730 (its loop
722–728), SC04 734–745 and SC05 749–777; the `prim` functions are at 786–839, the `Source:` lines of
their models. `model/skill.rs` and `model/resource.rs` lines are upstream lines at `7caec76`.

**Translated configuration** (the statements hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client`, `auth`,
`auth-enterprise-managed` and `skills-fs` (plan Section 15, human decisions H1, EMD2 and SCD2; the
module is compiled only with `skills-fs`, `handler/server.rs` lines 18–19), with
`overflow-checks=true` and `debug-assertions=true`; Charon 0.1.343, Aeneas
`nightly-2026.12.24-e70d34e`, Rust `nightly-2026-11-25` (until 2026-12-29 Charon 0.1.338, Aeneas
`nightly-2026.12.08-0a8562f`); the copy with translation patches 01–29. Not translated, recorded as
not covered (SCD1; `formal/trusted/evidence/README.md`, "Skill-catalog helpers"): every method of
`SkillCatalog` (`from_dir`, `reload`, `skills`, `list_skills`, `get_skill`, `resources`,
`read_resource`, `read_resource_directory`, `current`), `Snapshot::{load, from_walk}`, `walk` and
`visit`, `read_within_limit`, `read_regular_file`, `entry_changed`, `build_skill`,
`parse_frontmatter` and the file system itself; the derived impls of the file (`Debug` of
`SkillCatalog`, `SkillCatalogError`, `Snapshot`, `CatalogFile`, `Kind`, `Entry` and `SkillRead`;
`Default` of `Snapshot` and `FileCache`; `Clone`, `Copy` and `Eq` of `Kind`; `PartialEq` and `Eq` of
`SkillRead`) and the `Display` and `std::error::Error` impls of `SkillCatalogError` (`thiserror`).
Of the types of the file only `CatalogFile`, `Kind` and `Entry` (lines 266, 272 and 280) are
translated, not `SkillCatalog`, `SkillCatalogError`, `Snapshot`, `FileCache` and `SkillRead` (lines
139, 149, 257, 442 and 449). Of its four constants, `SKILL_FILE_LIMIT`, `SKILL_BYTE_LIMIT` and
`MARKDOWN_MIME_TYPE` (lines 113, 116 and 119) are translated; `URI_SCHEME` (line 118) is read only
in the body of `prim::uri_scheme` (hunk U1, for line 719; patched lines 801–803), which is modelled,
not translated. The derived `PartialEq` of `Kind` (line 271) is translated, as a callee of SC06, and
is not a target.

**Callers** (none translated, SCD1, except where named): SC08 by `Snapshot::from_walk` (line 396);
SC07 by `Snapshot::from_walk` (line 331); SC06 by `Snapshot::from_walk` (lines 303 and 318); SC01 by
`Snapshot::from_walk` (lines 304, 310, 316 and 389) and `read_regular_file` (line 537); SC02 by
SC06 (line 707), SC08 (line 406), SC05 (line 746) and `read_regular_file` (line 544); SC03 by SC08
(line 405), `Snapshot::from_walk` (lines 372 and 398) and `build_skill` (lines 593 and 597); SC04 by
`SkillCatalog::read_resource` (line 221); SC05 by `Snapshot::from_walk` (line 375). The statements
make no assumption about the callers.

**What the results are relative to.** SC08 to the model of `HashMap::get` with `String` keys
(`std.collections.hash.map.HashMap.get` of `formal/trusted/Rmcp/FunsExternal.lean`: the value of
the first entry whose key equals the URI; `String`'s `Hash` and `Eq` agree and do not fail, so for
a map with pairwise distinct keys, as every Rust map is, it is the value stored under that key;
`formal/docs/TRUSTED_BASE.md`, "Stated exceptions of the external models", bullet `HashMap::get`).
For such a map no statement depends on the order of `files.entries` (review rule "`HashSet` order",
extended to `HashMap`; human decision SCD11 confirms that the rule covers SC08 in this form, that
of F03 `get_argument`: the first entry with an equal key, no premise of distinct keys); SCC5 is
stated with no order at all. No statement is relative to a Lean `opaque` constant, and none names
one. Of the `opaque` constants of `formal/trusted/`, SC01–SC07 and SCC1–SCC4 reach none. SC08 (and
SCC5, about the same function) reaches `ExtModel.sipHash13`, in the `BuildHasher` instance that
the model of `HashMap::get` takes and does not use (it does not hash), and, through the type of
its result, the float carriers `ExtModel.F32Carrier` (`Annotations.priority : Option F32`) and
`ExtModel.F64Carrier` (the `serde_json` numbers of `meta`), which `directory_child` never creates
or inspects: `Resource::new` sets `meta` and `annotations` to `None` (`model/resource.rs` lines
41–53; `formal/docs/TRUSTED_BASE.md`, "The float rule"). Through the same type the definitions
`catalogResource` and `directoryChild` reach the two carriers too; both set `meta` and
`annotations` to `none`. The functions of the Charon-opaque module `prim` that the eight targets
reach have the exact models named in the header (SCD9).

**Premises** (each named in its statement; none is about the callers):
- **URI fits** (SC03, SCC3, SC08, SCC5; `SkillUriFits`): the URI has at most `isize::MAX` bytes,
  the bound of the `String` models (`ExtModel.growString`: Rust's `String::push` and `push_str`
  panic with "capacity overflow" above it). Exact: the URI only grows, so the last push is the
  longest; for SC08 it also bounds the path below `usize::MAX` bytes, the bound of the `String`
  deref model. Witness: the empty path (8 bytes), every path of the tests. Every path held in
  memory meets it: the address space of the translated target has at most `2^57` bytes, and the
  URI has at most `8 + 3 * n` bytes for a path of `n` bytes (size convention of
  `formal/trusted/Rmcp/FunsExternal.lean`). It cannot be dropped in Lean.
- **UTF-8 of the path** (SC05; `ExtModel.IsUtf8 path.val`, the UTF-8 premise of
  `formal/docs/TRUSTED_BASE.md`, "Review rules", for a `&str` argument): the model of
  `str::to_ascii_lowercase` fails `undef` on bytes that are not UTF-8 (the `Str` convention), and
  SC05 lowers the extension, a part of the path. Not exact: the call fails only when the extension
  is not UTF-8 (a weaker, conditional form would need an approved exception, as G04 and HS15;
  this form by human decision SCD12). Witness: the bytes of any Lean string
  (`ExtModel.IsUtf8 (ExtModel.utf8 t)` by definition). Every Rust `&str` meets it.
- **Path fits a slice** (SC06; `Defs.Skill.UsizeFits entry.path` when the kind is not `Directory`):
  the model of `<String as Deref>::deref` fails with `maximumSizeExceeded` for a Lean `String` of
  more than `usize::MAX` bytes; SC06 derefs the path only after the kind test (patched line 700).
  Exact; this conditional form by human decision SCD12. Witness: every entry of the tests. Every
  Rust `String` meets it.
- **Message fits** (SC07; `Defs.Sampling.MessageFits (unsupportedMessage entry.path)` for the first
  `Unsupported` entry, if any): the message has at most `isize::MAX` bytes (`ExtModel.growString`
  in the model of `prim::unsupported_message`; this also bounds the deref of the path). Exact;
  `Defs.Sampling.MessageFits` is reused by human decision SCD12. Witness: a slice with no
  `Unsupported` entry, or one whose first `Unsupported` path is short (the tests). Every path held
  in memory meets it (address space, as above).
- **Sum within `u64`** (SC07; `h_sum`: `fileBytes entries.val ≤ U64.max` when no entry is
  `Unsupported`): the no-overflow domain of the `u64` sum of the `File` sizes (line 430); it
  matches debug-build semantics, the translated configuration with overflow checks on
  (`#[rustc_inherit_overflow_checks]`), where sizes whose total exceeds `u64::MAX` make
  `check_walked` panic (O9; the test `sc_check_walked_byte_sum_overflow`; human decision SCD13).
  Exact: SCC4 states the failure, as an equivalence (human decision SCD10). Witness: the empty
  slice, every slice of the tests but that one. It cannot be dropped: it excludes the inputs on
  which the translated configuration panics.
- **Stored MIME texts UTF-8** (SC08, SCC5; `ExtModel.IsUtf8 m.val` for every MIME text `m` stored in
  `files`, a `&'static str` carried by the argument, under the UTF-8 premise of
  `formal/docs/TRUSTED_BASE.md`): the closure `|m| m.into()` (patched line 413) goes through the
  model of `From<&str> for String`, which fails `undef` off UTF-8. Not exact: only the MIME text of
  the file found for the entry is converted (a conditional form would need an approved exception;
  this form by human decision SCD12). Witness: the maps of `sc_directory_child`, the empty map.
  Every Rust `&str` meets it.
- **Successful calls** (SCC2; `h`, `h'`): the two calls of `uri_of` return the same URI. SCC2
  covers only calls that return and does not show that any call succeeds (`formal/CONTRIBUTING.md`,
  "Composition theorems"); SC03 does, under its premise. Witness: a path of the tests, called
  twice.

**Exceptions, not premises** (`formal/docs/TRUSTED_BASE.md`): **allocation** — allocation failure,
in any model (memory convention), and a "capacity overflow" panic that Rust's amortized growth of a
`String` may reach before the final length does (not modelled; only above `isize::MAX / 2` bytes):
SC03 (the URI), SC05 (the lowered extension), SC07 (the two messages), SC08 (the URI, the copied
name and MIME texts), and SCC3 and SCC5 with SC03 and SC08. SC01, SC02, SC04, SC06 and SCC1
allocate nothing and have no exception. SCC2, whose premises are two successful calls, covers only
calls that return, and SCC4 a failure that comes before anything is allocated on its path (line
421 and lines 427–431 allocate nothing; an allocation failure is never that failure), so neither
needs it. No (N): `HashMap::get` creates no `RandomState`.

**Behaviours recorded** (observations O1–O15 of the translation stage, classified by the spec owner
on 2026-12-25, SCD15: O1–O3, O5–O9 and O11 recorded behaviours, no bug; O4, O10 and O12–O15 neutral
facts outside the covered targets; `formal/trusted/evidence/README.md`, "Observations for the owner
(patch 29)"); the statements describe the behaviour as it is, and the docstrings say which
observation applies where: SC01 and SC02 O1 (SCC1); SC03 O2 and O3 (SCC2; the distinct keys of
`files` and `directories` at lines 372 and 398 are a fact of the callers, not stated); SC04 O6 (its
call site not stated); SC05 O5 (its call site and the walk not stated); SC06 O7 (its consequences in
the callers not stated); SC07 O8, O9 (premise and SCC4) and the clause of O13 about `check_walked`
(its message names the first `Unsupported` entry, lines 421–426; human decision SCD18, the class of
O13 unchanged); SC08 O11. O4, O10, O12, O14, O15 and the walk part of O13 are about functions that
are not covered: they are not stated and rest on reading.

## Provenance

*Sign-off.* Decision SCD14 (2026-12-25): the spec owner (Hoang Le Truong) signed off the 13
statements with their theorem docstrings and the 32 definitions of `Defs.SkillCatalog` with theirs,
as the draft `formal/specs/Drafts/SkillCatalog.lean` at `04ec0ca` (sha256
`5b508cdac10586762bb71681eb66f6f9cbfcbce7e5cb4ec187305553303a5861`).

*Proofs.* Each statement is restated as `Theorems.skill_catalog.<function>` (`_spec` dropped) and
the companions as `Theorems.skill_catalog.<name>` with their full names, proved by the spec theorem
in `formal/proofs/Proofs/Handler/Server/SkillCatalog.lean` and followed by the assumptions its proof
depends on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace
of the function (`theorem _root_.Theorems.…`), so that the statement text is unchanged; statement
identity with the signed-off draft (decision SCD14) was checked mechanically (comments stripped,
whitespace normalised; the docstrings byte for byte).

A statement `f x ⦃ (result : T) => P result ⦄` says that `f x` terminates without panicking and that
its result satisfies `P`. -/

open Aeneas Aeneas.Std Result
open rmcp

open Defs (utf8Bytes)
open Defs.Skill (asciiByte decodePercent UsizeFits)
open Defs.Sampling (MessageFits)
open Defs.SkillCatalog

namespace rmcp.handler.server.skill_catalog

/-! ## SC08: `directory_child` (lines 404–417; patched 405–418) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::directory_child`** (SC08)

The one result `directoryChild entry files`, by the kind of the entry (line 407):
1. `Directory`: `Some` of the resource with the URI of the path (SC03, `entryUri`), its file name
   (SC02, `entryName`), the MIME type `inode/directory` and no size (line 408);
2. `File`: `None` when the URI is not a key of `files` (line 410, the `?`; for example a file of a
   skipped skill, O11); otherwise `Some` of the resource with the URI, the name, the MIME text
   stored for the file, copied as it is (`None` stays `None`; line 412, the closure `|m| m.into()`
   of hunk D1), and as size the number of bytes stored for the file (line 411), not the size the
   walk recorded (O11);
3. `Unsupported`: `None` (line 415).
`title`, `description`, `icons`, `meta` and `annotations` are `None` (`Resource::new`,
`model/resource.rs` lines 41–53). The URI and the name are computed for every kind (lines 405–406).

Relative to the model of `HashMap::get` with `String` keys (the first entry whose key equals the
URI; for a map with pairwise distinct keys, every Rust map, the value stored under the URI). The
form is that of F03 `get_argument`: the first entry with an equal key, with no premise of distinct
keys; for pairwise distinct keys, as in every Rust map, it does not depend on the order of
`files.entries` (human decision SCD11). SCC5 states the `None` cases without any order of `files`.

Premises: the URI fits (`h_fits`, `SkillUriFits` of the bytes of the path; exact; every path held in
memory) and every MIME text stored in `files` is UTF-8 (`h_mime`; every Rust `&str`; not exact: only
the text of the file found is converted; this form by human decision SCD12). Exception, not a
premise: allocation. Linkage `patch-29` (hunk D1: `file.mime_type.map(|m| m.into())` for
`map(Into::into)`, SCD5; through SC02 and SC03, hunks P1 and U1). Placement: internal (private;
called by `Snapshot::from_walk`, line 396, not covered). -/
theorem _root_.Theorems.skill_catalog.directory_child (entry : Entry) (files : CatalogFiles)
    (h_fits : SkillUriFits (utf8Bytes entry.path))
    (h_mime : ∀ e ∈ files.entries, ∀ m, e.2.mime_type = some m → ExtModel.IsUtf8 m.val) :
    directory_child entry files ⦃ (result : Option model.resource.Resource) =>
      result = directoryChild entry files ⦄ :=
  rmcp.handler.server.skill_catalog.directory_child_spec entry files h_fits h_mime

/--
info: 'Theorems.skill_catalog.directory_child' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.skill_catalog.directory_child

/-! ## SC07: `check_walked` (lines 420–439; patched 422–431) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::check_walked`** (SC07)

The one result `walkCheck entries.val`, in the Rust order of the checks:
1. if an entry has the kind `Unsupported`, `Err` of the message
   `<path> is unavailable, is a symlink or special file, or has a non-UTF-8 name` for the first
   such entry in the order of the slice (lines 421–426), before anything is counted or summed (O8,
   O9, O13), whatever the other entries and their sizes are;
2. otherwise, with `n` the number of `File` entries and `b` the sum of their sizes (lines 427–431;
   directories are neither counted nor summed, O8), `Err` of the limit message (below, with `n` and
   `b` in decimal) when `n > 512` or `b > 16777216` (lines 432–437; both limits inclusive, O8);
3. otherwise `Ok(())` (line 438).

The limit message of item 2 (`overLimitMessage`):
`<n> files and <b> bytes exceed the limit of 512 files or 16777216 bytes, so hosts need not load it`

Premises: the message of the first `Unsupported` entry fits in a `String` (`h_message`,
`Defs.Sampling.MessageFits`, reused by human decision SCD12; exact; every path held in memory);
when no entry is `Unsupported`, the sum of the `File` sizes is at most `u64::MAX` (`h_sum`, the
no-overflow domain of the `u64` sum of line 430; exact; it matches debug-build semantics, the
translated configuration with overflow checks on, where sizes whose total exceeds `u64::MAX` make
`check_walked` panic (O9), stated by SCC4; human decisions SCD10 and SCD13). Exception, not a
premise: allocation. Linkage `patch-29` (hunk C1: `prim::first_unsupported`,
`prim::file_count_and_bytes`, `prim::unsupported_message`, `prim::over_limit_message`, the original
expressions, with exact models). Placement: internal (private; called by `Snapshot::from_walk`,
line 331, not covered). -/
theorem _root_.Theorems.skill_catalog.check_walked (entries : Slice Entry)
    (h_message : ∀ entry, firstUnsupported entries.val = some entry →
      MessageFits (unsupportedMessage entry.path))
    (h_sum : firstUnsupported entries.val = none → fileBytes entries.val ≤ U64.max) :
    check_walked entries ⦃ (result : core.result.Result Unit String) =>
      result = walkCheck entries.val ⦄ :=
  rmcp.handler.server.skill_catalog.check_walked_spec entries h_message h_sum

/--
info: 'Theorems.skill_catalog.check_walked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.skill_catalog.check_walked

/-! ## SC06: `is_manifest` (lines 706–708; patched 699–701) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::is_manifest`** (SC06)

`isManifestEntry entry`: `true` exactly when the kind is not `Directory` (also for an `Unsupported`
entry) and the file name of the path (SC02, the bytes after the last `/`) is `SKILL.md` byte for
byte (line 707; case-sensitive, so `skill.md` is not a manifest; O7). The file name is read only
when the kind is not `Directory` (the `&&`).

Premise: when the kind is not `Directory`, the path has at most `usize::MAX` bytes (`h_fits`,
`Defs.Skill.UsizeFits`; the deref of the path; exact; every Rust `String`; this conditional form
by human decision SCD12). No exception. Linkage `patch-29` (hunk I1:
`!entry.kind.eq(&Kind::Directory)` for `!=`; through SC02, hunk P1). Placement: internal (private;
called by `Snapshot::from_walk`, lines 303 and 318, not covered). -/
theorem _root_.Theorems.skill_catalog.is_manifest
    (entry : Entry) (h_fits : entry.kind ≠ .Directory → UsizeFits entry.path) :
    is_manifest entry ⦃ (result : Bool) => result = isManifestEntry entry ⦄ :=
  rmcp.handler.server.skill_catalog.is_manifest_spec entry h_fits

/--
info: 'Theorems.skill_catalog.is_manifest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.skill_catalog.is_manifest

/-! ## SC01: `parent` (lines 710–712; patched 704–709) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::parent`** (SC01)

The bytes before the last `/` of the path (`(splitAtLastSlash path.val).1`), the empty text when
the path has no `/` (lines 710–712). Only the byte `/` separates: `a//b` has the parent `a/`, `a/`
the parent `a`, `/` the empty parent; `\` and the fullwidth solidus U+FF0F do not separate (O1).
SCC1 relates it to SC02.

No premise, no exception. Linkage `patch-29` (hunk P1: `prim::rsplit_once_slash` and a `match` for
`map_or`). Placement: internal (private; called by `Snapshot::from_walk`, lines 304, 310, 316 and
389, and `read_regular_file`, line 537, not covered). -/
theorem _root_.Theorems.skill_catalog.parent (path : Str) :
    parent path ⦃ (result : Str) => result.val = (splitAtLastSlash path.val).1 ⦄ :=
  rmcp.handler.server.skill_catalog.parent_spec path

/--
info: 'Theorems.skill_catalog.parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.skill_catalog.parent

/-! ## SC02: `file_name` (lines 714–716; patched 712–717) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::file_name`** (SC02)

The bytes after the last `/` of the path (`(splitAtLastSlash path.val).2`, which is
`Defs.Skill.lastSegment path.val`), the whole path when it has no `/` (lines 714–716): `a/` and
`/` have the empty file name, `a//b` the file name `b`; `\` and U+FF0F do not separate (O1). SCC1
relates it to SC01.

No premise, no exception. Linkage `patch-29` (hunk P1). Placement: internal (private; called by
SC05, line 746, SC06, line 707, SC08, line 406, and `read_regular_file`, line 544, not
covered). -/
theorem _root_.Theorems.skill_catalog.file_name (path : Str) :
    file_name path ⦃ (result : Str) => result.val = (splitAtLastSlash path.val).2 ⦄ :=
  rmcp.handler.server.skill_catalog.file_name_spec path

/--
info: 'Theorems.skill_catalog.file_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.skill_catalog.file_name

/-! ## SC03: `uri_of` (lines 718–728; patched 720–730) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::uri_of`** (SC03)

The UTF-8 bytes of the result are `skillUri path.val`: `skill://` (line 719) followed by each byte
of the path in order (lines 720–726), the ASCII letters and digits and `-`, `.`, `_`, `~` and `/` as
they are (line 722), every other byte as `%` and its two upper-case hexadecimal digits (line 724);
each byte of a multi-byte UTF-8 character separately, `%` as `%25`, and `.`, `..` and repeated `/`
kept (O2). The empty path gives `skill://`. SCC2 (O3) and SCC3 state that the URI determines the
path.

Premise: the URI fits in a `String` (`h_fits`, `SkillUriFits`; exact; every path held in memory).
Exception, not a premise: allocation. Linkage `patch-29` (hunk U1: `prim::uri_scheme`,
`prim::percent_byte`, the loop over `path.as_bytes()` with `char::from(byte)`). Placement: internal
(private; called by SC08, line 405, by `Snapshot::from_walk`, lines 372 and 398, and by
`build_skill`, lines 593 and 597, not covered). -/
theorem _root_.Theorems.skill_catalog.uri_of (path : Str) (h_fits : SkillUriFits path.val) :
    uri_of path ⦃ (result : String) => utf8Bytes result = skillUri path.val ⦄ :=
  rmcp.handler.server.skill_catalog.uri_of_spec path h_fits

/--
info: 'Theorems.skill_catalog.uri_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.skill_catalog.uri_of

/-! ## SC04: `is_textual` (lines 731–742; patched 734–745) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::is_textual`** (SC04)

`isTextualMimeType mime_type.val`: `true` exactly when the bytes start with `text/` (line 732;
`text/` alone included) or equal one of `application/json`, `application/xml`, `application/yaml`,
`application/toml`, `application/x-sh` and `image/svg+xml` (lines 733–741). Byte comparison: letter
case counts, and nothing is trimmed or cut at a `;`, so `Text/plain`, `application/JSON` and
`application/json;charset=utf-8` are not textual (O6). Apart from that, the statement restates the
Rust table (`textualMimeTypes`).

No premise, no exception. Linkage `patch-29` (hunk T1: `prim::starts_with` for
`str::starts_with`). Placement: internal (private; called by `SkillCatalog::read_resource`, line
221, not covered). -/
theorem _root_.Theorems.skill_catalog.is_textual (mime_type : Str) :
    is_textual mime_type ⦃ (result : Bool) => result = isTextualMimeType mime_type.val ⦄ :=
  rmcp.handler.server.skill_catalog.is_textual_spec mime_type

/--
info: 'Theorems.skill_catalog.is_textual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.skill_catalog.is_textual

/-! ## SC05: `mime_type_of` (lines 745–774; patched 749–777) -/

/-- **Spec theorem for `rmcp::handler::server::skill_catalog::mime_type_of`** (SC05)

The bytes of the result are `mimeTypeOfExtension` at `lowerExtension path.val`: the result depends
only on the bytes after the last `.` of the file name (SC02), with the ASCII letters lowered (lines
746–748); `None` when the file name has no `.` (also when a directory name has one) and when the
lowered extension is not one of the 26 literals of the table (line 771); otherwise `Some` of the
MIME type of its row (lines 750–770, 773). So `a.json.txt` is `text/plain`, `a.tar.gz` has none,
`.md` is `text/markdown`, `SKILL.MD` is `text/markdown`, and the fullwidth `ＭＤ` and the Kelvin
sign (also inside `markdown`) are not folded (O5). `mimeTable` and `mimeTypeOfExtension` only
restate the Rust table, row for row; what the statement adds is which bytes are looked up.

Premise: the path is UTF-8 (`h_utf8`, the UTF-8 premise for a `&str` argument; every Rust `&str`;
not exact: only the extension is lowered through a model that needs UTF-8; this form by human
decision SCD12). Exception, not a premise: allocation (the lowered `String`). Linkage `patch-29`
(hunk M1: `prim::rsplit_once_dot`; through SC02, hunk P1). Placement: internal (private; called by
`Snapshot::from_walk`, line 375, not covered). -/
theorem _root_.Theorems.skill_catalog.mime_type_of
    (path : Str) (h_utf8 : ExtModel.IsUtf8 path.val) :
    mime_type_of path ⦃ (result : Option Str) =>
      result.map (·.val) = (lowerExtension path.val).bind mimeTypeOfExtension ⦄ :=
  rmcp.handler.server.skill_catalog.mime_type_of_spec path h_utf8

/--
info: 'Theorems.skill_catalog.mime_type_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.skill_catalog.mime_type_of

/-! ## Companions (SCC1–SCC5)

Kept by human decision SCD12; all internal. SCC1, SCC3 and SCC5 follow from the statements they
name and facts about the definitions; SCC2 and SCC4 are stated without the premises of SC03
and SC07 and are proved on the translated functions. -/

/-- **SCC1: parent and file name split the path** (from SC01 and SC02; O1): the file name has no
`/`; when the path has a `/`, the parent, the byte `/` and the file name make up the path, so the
`/` between them is the last one; when it has none, the parent is empty and the file name is the
whole path. No premise, no exception. Linkage `patch-29`, as SC01 and SC02. -/
theorem _root_.Theorems.skill_catalog.parent_append_file_name (path : Str) :
    parent path ⦃ (p : Str) => file_name path ⦃ (n : Str) =>
      asciiByte '/' ∉ n.val ∧
      (asciiByte '/' ∈ path.val → p.val ++ asciiByte '/' :: n.val = path.val) ∧
      (asciiByte '/' ∉ path.val → p.val = [] ∧ n.val = path.val) ⦄ ⦄ :=
  rmcp.handler.server.skill_catalog.parent_append_file_name path

/--
info: 'Theorems.skill_catalog.parent_append_file_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.skill_catalog.parent_append_file_name

/-- **SCC2: `uri_of` is injective** (with SC03; O3): two calls that return the same URI were made
with the same path, as a kept byte is never `%`. Its only premises are the two successful calls
(`h`, `h'`), so it covers any two calls that return, whether or not the premise of SC03 holds for
their paths; SC03 says nothing about a path outside its premise, so SCC2 does not follow from SC03
alone. It is proved on the translated function: a call that returns gives `skill://` followed by
the encoded path (lines 718–728). It covers only successful calls and does not show that any call
succeeds; SC03 does, under its premise. No exception is needed: it covers only calls that return.
Linkage `patch-29`, as SC03. -/
theorem _root_.Theorems.skill_catalog.eq_of_uri_of_eq_ok (path path' : Str) (uri : String)
    (h : uri_of path = ok uri) (h' : uri_of path' = ok uri) :
    path = path' :=
  rmcp.handler.server.skill_catalog.eq_of_uri_of_eq_ok path path' uri h h'

/--
info: 'Theorems.skill_catalog.eq_of_uri_of_eq_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.skill_catalog.eq_of_uri_of_eq_ok

/-- **SCC3: the URI is a well-formed percent-encoding of the path** (from SC03; O2, O3): the bytes
of the result are `skill://` followed by a text whose bytes are the kept bytes (ASCII letters and
digits, `-`, `.`, `_`, `~`, `/`) and escapes `%` with two upper-case hexadecimal digits, every `%`
starting one (`isEncodedPath`), and whose percent-decoding (`Defs.Skill.decodePercent`, RFC 3986
section 2.1, signed off with K16) is the path. Premise and exception as SC03. Linkage `patch-29`,
as SC03. -/
theorem _root_.Theorems.skill_catalog.uri_of_isEncodedPath_and_decodePercent
    (path : Str) (h_fits : SkillUriFits path.val) :
    uri_of path ⦃ (result : String) =>
      ∃ rest, utf8Bytes result = uriScheme ++ rest ∧ isEncodedPath rest = true ∧
        decodePercent rest = path.val ⦄ :=
  rmcp.handler.server.skill_catalog.uri_of_isEncodedPath_and_decodePercent path h_fits

/--
info: 'Theorems.skill_catalog.uri_of_isEncodedPath_and_decodePercent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.skill_catalog.uri_of_isEncodedPath_and_decodePercent

/-- **SCC4: the overflow of the byte sum** (with SC07; O9): `check_walked` fails with
`integerOverflow` exactly when no entry is `Unsupported` and the sizes of the `File` entries sum to
more than `u64::MAX`: in the translated configuration (overflow checks on,
`#[rustc_inherit_overflow_checks]` of `Sum for u64`, line 430) such sizes make `check_walked` panic;
an `Unsupported` entry is refused before the sum is computed (test
`sc_check_walked_byte_sum_overflow`; with an `Unsupported` entry, `sc_check_walked_unsupported`). No
premise: on every other input the call returns, or fails with another error (`maximumSizeExceeded`
from the deref of a path above `usize::MAX` bytes, or `panic` from an unsupported message above
`isize::MAX` bytes; neither for a path held in memory). It does not follow from SC07: its `←`
direction is the overflow that the premise `h_sum` of SC07 excludes, and its `→` direction also
covers an `Unsupported` entry whose message does not fit (`h_message` false); it is proved on the
translated function. With SC07 it shows that the premise `h_sum` of SC07, the no-overflow domain
of the `u64` sum, is exact; it matches debug-build semantics, the translated configuration with
overflow checks on (human decision SCD13). An equivalence, where the `_fail` companions of earlier
cycles are one-way (human decision SCD10). Linkage `patch-29`, as SC07. -/
theorem _root_.Theorems.skill_catalog.check_walked_eq_fail_integerOverflow_iff
    (entries : Slice Entry) :
    check_walked entries = fail .integerOverflow ↔
      firstUnsupported entries.val = none ∧ U64.max < fileBytes entries.val :=
  rmcp.handler.server.skill_catalog.check_walked_eq_fail_integerOverflow_iff entries

/--
info: 'Theorems.skill_catalog.check_walked_eq_fail_integerOverflow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.skill_catalog.check_walked_eq_fail_integerOverflow_iff

/-- **SCC5: when `directory_child` gives `None`** (from SC08; O11): exactly for an `Unsupported`
entry and for a `File` entry whose URI (SC03) is no key of `files`; a `Directory` always gives
`Some`, and a `File` whose URI is a key gives `Some`. Stated with membership in the entries of the
map, so for no order of them. Premises and exception as SC08. Linkage `patch-29`, as SC08. -/
theorem _root_.Theorems.skill_catalog.directory_child_eq_none_iff
    (entry : Entry) (files : CatalogFiles)
    (h_fits : SkillUriFits (utf8Bytes entry.path))
    (h_mime : ∀ e ∈ files.entries, ∀ m, e.2.mime_type = some m → ExtModel.IsUtf8 m.val) :
    directory_child entry files ⦃ (result : Option model.resource.Resource) =>
      (result = none ↔ entry.kind = .Unsupported ∨
        (entry.kind = .File ∧ ∀ e ∈ files.entries, e.1 ≠ entryUri entry)) ⦄ :=
  rmcp.handler.server.skill_catalog.directory_child_eq_none_iff entry files h_fits h_mime

/--
info: 'Theorems.skill_catalog.directory_child_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.skill_catalog.directory_child_eq_none_iff

end rmcp.handler.server.skill_catalog
