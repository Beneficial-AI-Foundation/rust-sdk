/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
public import Proofs.Defs.Handler
public import Proofs.Service.Server

@[expose] public section

/-!
# Internal spec file for the version negotiation of `service/server.rs` (HS04, HS04a–HS04d)

| ID | Function | Statement | Guarantee | Assumptions |
|---|---|---|---|---|
| HS04 | `negotiate_protocol_version` (`pub(crate)`) | `negotiate_protocol_version_spec` | (1) client version with the handshake and listed (by text): `Ok(client)`; (2) else preferred fallback with the handshake: `Ok(preferred)`, listed or not (bug H50); (3) else the newest listed handshake version; (4) else `Err` of HS05's value | (P); exception (W) |
| HS04 | `…` (`_fail`) | `negotiate_protocol_version_fail` | (P̄): `maximumSizeExceeded` | (P̄) |
| HS04 | every version fits | `negotiate_protocol_version_spec_of_fits` | as HS04 | (P) simplified; exception (W) |
| HS04 | H50 | `negotiate_protocol_version_eq_ok_preferred_fallback_of_notMem` | step 1 not taken, preferred with the handshake and not listed: `Ok` of the preferred fallback, whose text no listed version has | (P); exception (W) |
| HS04 | the doc's guarantee | `negotiate_protocol_version_mem_of_hasHandshake_eq_false` | preferred without the handshake (the default `LATEST`): every `Ok(v)` has the handshake and is listed (by text) | (P); exception (W) |
| HS04a | `fallback_version` (private, patch-only) | `fallback_version_spec` | `Some(preferred)` if it has the handshake (not checked against the list, H50), else HS04b | (P); exception (W) |
| HS04a | `…` (`_fail`) | `fallback_version_fail` | (P̄): `maximumSizeExceeded` | (P̄) |
| HS04b | `newest_version_with_initialize` (private) | `newest_version_with_initialize_spec` | `newestWithHandshake`: the last listed version with the handshake whose text is greatest, `None` if none (H76) | (P); exception (W) |
| HS04b | `…` (`_fail`) | `newest_version_with_initialize_fail` | a listed version over `usize::MAX` bytes: `maximumSizeExceeded` | (P̄) |
| HS04c | `newest_index_with_initialize` (private, patch-only, `partial_fixpoint`) | `newest_index_with_initialize_spec` | the last index, among the kept one and the visited ones with the handshake, whose text is greatest | (B), (P); exception (W) |
| HS04d | `is_newer_with_initialize` (private, patch-only) | `is_newer_with_initialize_spec` | the version at `index` has the handshake and (no kept index, or kept text `≤` current text) | (B), (P) |
| HS04d | `…` (`_fail_index`, `_fail_best`) | `is_newer_with_initialize_fail_index`, `…_fail_best` | `index` out of bounds; or the handshake at `index` and the kept index out of bounds: `arrayOutOfBounds` | (B̄) |

HS04 `negotiate_protocol_version` (`pub(crate)`, patched lines 478–498; the `prim` block of hunk S1
is at 500–524) and its private helpers HS04a `fallback_version` (patched 528–536), HS04b
`newest_version_with_initialize` (544–549), HS04c `newest_index_with_initialize` (551–563) and HS04d
`is_newer_with_initialize` (565–577), in the Rust source order of the patched copy (upstream lines
456–518, rewritten by hunks S1–S3 of translation patch 22; HS04b is the upstream private function
rewritten by hunk S3, the other helpers are patch-only), with their failure companions and the three
corollaries of HS04 (decision HSS3), signed off by the spec owner (Hoang Le Truong) on 2026-12-08
(decision HSS1) with their theorem docstrings, which are reproduced unchanged; HS04's keeps the
pre-classification label "HSR5" (bug H50; decision HSS5).
Definitions: `Defs.Handler.hasHandshake`, `lastGreatest`, `newestWithHandshake`, `bytesAt`
(`formal/proofs/Proofs/Defs/Handler.lean`). Premise keys: **(P)** `Defs.Meta.VersionFits` for each
version read through `as_str` (exact for HS04 and HS04a, for every listed version in HS04b–HS04d);
**(P̄)** the violation of an exact (P) (Lean only); **(B)** the indices HS04c, HS04d read are in
bounds (sufficient); **(B̄)** HS04d's out-of-bounds panics (no caller reaches them). Stated
exception, **not a premise**: **(W)** the stack depth of the patch-22 recursion of HS04c (decision
HSD5a). The `tracing` events are `ok ()` (HSD6). The translated configuration is that of
`formal/specs/Specs/Handler/Server/ToolNameValidation.lean`; the full text of the premises is in the
section "`handler/server`" of `formal/specs/README.md`.

## Provenance

*Proofs.* Each statement is restated as the theorem named in its docstring ("Restated as …"; the
companions and corollaries without that line are named after their spec theorem, as listed in
`formal/specs/README.md`), proved by the spec theorem in `formal/proofs/Proofs/Service/Server.lean`
and followed by the assumptions its proof depends on, checked by `#print axioms` under
`#guard_msgs`. The restatements stay in the namespace of the function (`theorem _root_.Theorems.…`),
so that the statement text is unchanged; statement identity with the signed-off draft (decision
HSS1) was checked mechanically (comments stripped, whitespace normalised).
-/

/-!
Note (decision TRRD11, 2026-12-14; the module docstring above is unchanged): the file
`formal/specs/Specs/Handler/Server/ToolNameValidation.lean` named above for the translated
configuration is removed; the same paragraph is in
`formal/proofs/Proofs/Internal/Handler/Server/ToolNameValidation.lean`, which now restates HS01.
-/

open Aeneas Aeneas.Std Result
open rmcp  -- for `model.…` in the statements; theorems named in full
open Defs (utf8Bytes)
open Defs.Meta (versionBytes VersionFits)
open Defs.Skill (UsizeFits)
open Defs.Handler

namespace rmcp.service.server

/-- **Spec theorem for `rmcp::service::server::negotiate_protocol_version`** (HS04, bug H50)

In the Rust order of checks (upstream lines 478–509; patched lines 478–498, hunks S1, S2):

1. the client's version has the handshake and some listed version has the same text (line 483;
   `<[T]>::contains` through the derived `PartialEq`, the `PartialEq` of `Cow`: text equality, so
   a borrowed and an owned version with the same text match): `Ok` of the client's version (its
   clone, equal to it);
2. else, the preferred fallback has the handshake (lines 486–488): `Ok(preferred_fallback)`,
   **whether or not it is listed in `server_supported`** (bug H50, recorded behaviour HSR5);
3. else, the newest listed version with the handshake, if any (lines 489, 511–518;
   `Defs.Handler.newestWithHandshake`): `Ok` of it;
4. else `Err` of `ErrorData::unsupported_protocol_version(client_requested, server_supported)`
   (lines 491–500): code `UNSUPPORTED_PROTOCOL_VERSION`, message `"Unsupported protocol version"`,
   data the opaque `ExtModel.unsupportedProtocolVersionData client_requested server_supported`
   (HS05; no-content rule).

The two `tracing` events (the `WARN` before step 4, the `DEBUG` before the `Ok` of steps 2 and 3;
patched `prim`, hunk S1) are `ok ()`; nothing is stated about them. "Handshake" is
`Defs.Handler.hasHandshake`, a byte comparison with `"2026-07-28"` (IR1), so `""` and `"1.0"`
have it.

H50: the doc comment (lines 460–462) says that a server that narrows `server_supported` "is never
made to answer" the initialization request "with a version it cannot serve" (quoted in part); step 2
contradicts lines 460–462 whenever the preferred fallback (the handler's
`get_info().protocol_version`, `handler/server.rs` lines 431–436; the handler response's version at
`service/server.rs` line 699 and `transport/streamable_http_server/tower.rs` line 497) has the
handshake and is not listed; even an empty list gives `Ok(preferred_fallback)` (patch-02 test
`hs_negotiate_prefers_handshake_fallback`). The corollary
`negotiate_protocol_version_eq_ok_preferred_fallback_of_notMem` states it. Lines 466–470 of the same
comment say that `preferred_fallback` "is honored only when it has" a handshake "of its own" (quoted
in part): read as "exactly when", that is step 2 and contradicts lines 460–462; read literally (a
necessary condition) it agrees with them (classification stays with the owner). Scope: only a
revision pinned by `get_info()` (or the handler's response) that has the handshake can come back
unlisted. With the default `protocol_version` (`LATEST` = `V_2026_07_28`, which has no handshake;
`model.rs` lines 156–159, 176, 1298–1300, 1591–1594), the handler's own negotiation
(`handler/server.rs` line 432) never takes step 2
(`negotiate_protocol_version_mem_of_hasHandshake_eq_false`), and the second negotiation with the
handler's response (`service/server.rs` lines 699–703, `transport/streamable_http_server/tower.rs`
lines 497–501, which pass the response's version as `preferred_fallback`) takes it only with that
listed version, so the narrowing holds (HS04 applied twice; the composition is not a statement). H50
is realistic: the doc of `LATEST_WITH_INITIALIZE` (`model.rs` lines 188–194) recommends naming it, a
handshake version, as the version a server answers the initialization request with. Agent-safety
note: an operator who removes a handshake revision from `supported_protocol_versions` while
`get_info()` still pins it (for example one whose semantics a host or agent should not rely on) is
not protected; the client and the LLM host above it are told the removed revision was agreed.

Premises (P), exact (the versions read depend on the path): the client's version fits; if it has the
handshake, every listed version before the first one with its text fits (those `contains`
dereferences before it stops; the first match is dereferenced too and fits, its text being the
client's); if step 1 is not taken, the preferred fallback fits, and if it has no handshake, every
listed version fits. The `_fail` companion covers the rest; the corollary
`negotiate_protocol_version_spec_of_fits` takes the simpler "every version fits". No length premise
(HSD5a): stated exception (W), the stack depth of the patch-22 recursion (steps 3 and 4 visit the
whole list). Placement: internal (`pub(crate)`). Restated as
`Theorems.server.negotiate_protocol_version`. -/
theorem _root_.Theorems.server.negotiate_protocol_version (client_requested : model.ProtocolVersion)
    (preferred_fallback : model.ProtocolVersion) (server_supported : Slice model.ProtocolVersion)
    (h_client : VersionFits client_requested)
    (h_contains : hasHandshake client_requested = true →
      ∀ v ∈ server_supported.val.takeWhile
        (fun w => decide (versionBytes w ≠ versionBytes client_requested)), VersionFits v)
    (h_preferred : ¬ (hasHandshake client_requested = true ∧
        ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested) →
      VersionFits preferred_fallback)
    (h_supported : ¬ (hasHandshake client_requested = true ∧
        ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested) →
      hasHandshake preferred_fallback = false → ∀ v ∈ server_supported.val, VersionFits v) :
    negotiate_protocol_version client_requested preferred_fallback server_supported ⦃
      (result : core.result.Result model.ProtocolVersion model.ErrorData) =>
      if hasHandshake client_requested = true ∧
          ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested then
        result = .Ok client_requested
      else if hasHandshake preferred_fallback = true then
        result = .Ok preferred_fallback
      else
        match newestWithHandshake server_supported.val with
        | some v => result = .Ok v
        | none =>
          result =
            .Err
              { code := model.ErrorCode.UNSUPPORTED_PROTOCOL_VERSION,
                message := .Borrowed (toStr "Unsupported protocol version"),
                data :=
                  some (ExtModel.unsupportedProtocolVersionData client_requested
                    server_supported.val) } ⦄ :=
  rmcp.service.server.negotiate_protocol_version_spec client_requested preferred_fallback
    server_supported h_client h_contains h_preferred h_supported

/--
info: 'Theorems.server.negotiate_protocol_version' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server.negotiate_protocol_version

/-- **HS04 failure companion (Lean only)**: if the premises of HS04 fail, the call fails with
`maximumSizeExceeded` (the `as_str` of an owned version text over `usize::MAX` bytes, inside
`has_initialize`, `contains` or `newest_version_with_initialize`; no Rust `String` reaches the
bound). Placement: internal. -/
theorem _root_.Theorems.server.negotiate_protocol_version_fail
    (client_requested : model.ProtocolVersion)
    (preferred_fallback : model.ProtocolVersion) (server_supported : Slice model.ProtocolVersion)
    (h : ¬ (VersionFits client_requested ∧
      (hasHandshake client_requested = true →
        ∀ v ∈ server_supported.val.takeWhile
          (fun w => decide (versionBytes w ≠ versionBytes client_requested)), VersionFits v) ∧
      (¬ (hasHandshake client_requested = true ∧
          ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested) →
        VersionFits preferred_fallback ∧
        (hasHandshake preferred_fallback = false → ∀ v ∈ server_supported.val, VersionFits v)))) :
    negotiate_protocol_version client_requested preferred_fallback server_supported =
      fail .maximumSizeExceeded :=
  rmcp.service.server.negotiate_protocol_version_fail client_requested preferred_fallback
    server_supported h

/--
info: 'Theorems.server.negotiate_protocol_version_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server.negotiate_protocol_version_fail

/-- **HS04 under "every version fits"**: the conclusion of HS04 under the simpler premise that the
client's version, the preferred fallback and every listed version fit (met by every Rust value),
which implies the exact premises. No length premise (HSD5a): stated exception (W), the stack depth
of the patch-22 recursion. Placement: internal. Restated as
`Theorems.server.negotiate_protocol_version_of_fits`. -/
theorem _root_.Theorems.server.negotiate_protocol_version_of_fits
    (client_requested : model.ProtocolVersion)
    (preferred_fallback : model.ProtocolVersion) (server_supported : Slice model.ProtocolVersion)
    (h_client : VersionFits client_requested) (h_preferred : VersionFits preferred_fallback)
    (h_supported : ∀ v ∈ server_supported.val, VersionFits v) :
    negotiate_protocol_version client_requested preferred_fallback server_supported ⦃
      (result : core.result.Result model.ProtocolVersion model.ErrorData) =>
      if hasHandshake client_requested = true ∧
          ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested then
        result = .Ok client_requested
      else if hasHandshake preferred_fallback = true then
        result = .Ok preferred_fallback
      else
        match newestWithHandshake server_supported.val with
        | some v => result = .Ok v
        | none =>
          result =
            .Err
              { code := model.ErrorCode.UNSUPPORTED_PROTOCOL_VERSION,
                message := .Borrowed (toStr "Unsupported protocol version"),
                data :=
                  some (ExtModel.unsupportedProtocolVersionData client_requested
                    server_supported.val) } ⦄ :=
  rmcp.service.server.negotiate_protocol_version_spec_of_fits client_requested preferred_fallback
    server_supported h_client h_preferred h_supported

/--
info: 'Theorems.server.negotiate_protocol_version_of_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server.negotiate_protocol_version_of_fits

/-- **HS04, bug H50 as a statement**: when step 1 is not taken, the preferred fallback has the
handshake and no listed version has its text, the result is `Ok` of a version that is the preferred
fallback and whose text no listed version has: the server answers the initialization request with a
version outside `server_supported`, contrary to the doc (`service/server.rs` lines 460–462). Example
(FINDINGS H50): `get_info().protocol_version = V_2025_11_25`, `supported_protocol_versions() =
known_up_to(&V_2025_06_18)`, client `"2025-11-25"` (patch-02 test
`hs_negotiate_prefers_handshake_fallback`). Premises: every version fits (P); the premise `h_notMem`
is the bug's situation and is carried into the conclusion. No length premise (HSD5a): stated
exception (W), the stack depth of the patch-22 recursion. Placement: internal. Restated as
`Theorems.server.negotiate_protocol_version_eq_ok_preferred_fallback_of_notMem`. -/
theorem _root_.Theorems.server.negotiate_protocol_version_eq_ok_preferred_fallback_of_notMem
    (client_requested : model.ProtocolVersion) (preferred_fallback : model.ProtocolVersion)
    (server_supported : Slice model.ProtocolVersion)
    (h_client : VersionFits client_requested) (h_preferred : VersionFits preferred_fallback)
    (h_supported : ∀ v ∈ server_supported.val, VersionFits v)
    (h_step1 : ¬ (hasHandshake client_requested = true ∧
      ∃ v ∈ server_supported.val, versionBytes v = versionBytes client_requested))
    (h_handshake : hasHandshake preferred_fallback = true)
    (h_notMem : ∀ v ∈ server_supported.val, versionBytes v ≠ versionBytes preferred_fallback) :
    negotiate_protocol_version client_requested preferred_fallback server_supported ⦃
      (result : core.result.Result model.ProtocolVersion model.ErrorData) =>
      ∃ v, result = .Ok v ∧ v = preferred_fallback ∧
        ∀ w ∈ server_supported.val, versionBytes w ≠ versionBytes v ⦄ :=
  rmcp.service.server.negotiate_protocol_version_eq_ok_preferred_fallback_of_notMem client_requested
    preferred_fallback server_supported h_client h_preferred h_supported h_step1 h_handshake
    h_notMem

/--
info: 'Theorems.server.negotiate_protocol_version_eq_ok_preferred_fallback_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server.negotiate_protocol_version_eq_ok_preferred_fallback_of_notMem

/-- **HS04, the doc's guarantee when the preferred fallback has no handshake**: then every `Ok`
result has the handshake and is the text of a listed version (steps 1 and 3): every `Ok` answer is
listed in this case (the narrowing can fail only when the preferred fallback has the handshake and
is not listed: H50). This is the case of the default `protocol_version` (`LATEST`, no handshake).
Premises: every version fits (P). No length premise (HSD5a): stated exception (W), the stack depth
of the patch-22 recursion. Placement: internal. Restated as
`Theorems.server.negotiate_protocol_version_mem_of_hasHandshake_eq_false`. -/
theorem _root_.Theorems.server.negotiate_protocol_version_mem_of_hasHandshake_eq_false
    (client_requested : model.ProtocolVersion) (preferred_fallback : model.ProtocolVersion)
    (server_supported : Slice model.ProtocolVersion)
    (h_client : VersionFits client_requested) (h_preferred : VersionFits preferred_fallback)
    (h_supported : ∀ v ∈ server_supported.val, VersionFits v)
    (h_handshake : hasHandshake preferred_fallback = false) :
    negotiate_protocol_version client_requested preferred_fallback server_supported ⦃
      (result : core.result.Result model.ProtocolVersion model.ErrorData) =>
      ∀ v, result = .Ok v →
        hasHandshake v = true ∧ ∃ w ∈ server_supported.val, versionBytes w = versionBytes v ⦄ :=
  rmcp.service.server.negotiate_protocol_version_mem_of_hasHandshake_eq_false client_requested
    preferred_fallback server_supported h_client h_preferred h_supported h_handshake

/--
info: 'Theorems.server.negotiate_protocol_version_mem_of_hasHandshake_eq_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server.negotiate_protocol_version_mem_of_hasHandshake_eq_false

/-- **Spec theorem for `rmcp::service::server::fallback_version`** (HS04a, patch-only)

`Some(preferred_fallback)` when it has the handshake, else the newest listed version with the
handshake (patched lines 528–536, hunk S2; upstream lines 486–490): the preferred fallback is
**not** checked against `server_supported` (bug H50). Premises (P), exact: the preferred fallback
fits (it is read first), and, only when it has no handshake, every listed version fits (all of them
are read). No length premise: exception (W). The `_fail` companion covers the rest. Placement:
internal (private, patch-only; called by HS04). Restated as `Theorems.server.fallback_version`. -/
theorem _root_.Theorems.server.fallback_version (preferred_fallback : model.ProtocolVersion)
    (server_supported : Slice model.ProtocolVersion)
    (h_preferred : VersionFits preferred_fallback)
    (h_supported : hasHandshake preferred_fallback = false →
      ∀ v ∈ server_supported.val, VersionFits v) :
    fallback_version preferred_fallback server_supported ⦃
      (result : Option model.ProtocolVersion) =>
      result =
        if hasHandshake preferred_fallback then some preferred_fallback
        else newestWithHandshake server_supported.val ⦄ :=
  rmcp.service.server.fallback_version_spec preferred_fallback server_supported h_preferred
    h_supported

/--
info: 'Theorems.server.fallback_version' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server.fallback_version

/-- **HS04a failure companion (Lean only)**: if the premises of HS04a fail (the preferred
fallback does not fit, or it has no handshake and some listed version does not fit), the call fails
with `maximumSizeExceeded` (`as_str` of an owned text over `usize::MAX` bytes; no Rust `String`
reaches the bound). Placement: internal. -/
theorem _root_.Theorems.server.fallback_version_fail (preferred_fallback : model.ProtocolVersion)
    (server_supported : Slice model.ProtocolVersion)
    (h : ¬ (VersionFits preferred_fallback ∧
      (hasHandshake preferred_fallback = false → ∀ v ∈ server_supported.val, VersionFits v))) :
    fallback_version preferred_fallback server_supported = fail .maximumSizeExceeded :=
  rmcp.service.server.fallback_version_fail preferred_fallback server_supported h

/--
info: 'Theorems.server.fallback_version_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server.fallback_version_fail

/-- **Spec theorem for `rmcp::service::server::newest_version_with_initialize`** (HS04b)

`Defs.Handler.newestWithHandshake versions`: of the listed versions with the handshake, the last
one whose text is greatest in byte order, the value itself (its clone, equal to it); `none` when no
version has the handshake (upstream lines 511–518: `iter().filter(has_initialize).max_by(|l, r|
l.as_str().cmp(r.as_str())).cloned()`; patched lines 544–549, hunk S3, the same element through
HS04c). Of two versions with the same text the later is returned (`max_by`); both have that text.
Premise (P): every listed version fits. No length premise: exception (W). Placement: internal
(private; called by HS04a). Restated as `Theorems.server.newest_version_with_initialize`. -/
theorem _root_.Theorems.server.newest_version_with_initialize
    (versions : Slice model.ProtocolVersion) (h_fits : ∀ v ∈ versions.val, VersionFits v) :
    newest_version_with_initialize versions ⦃ (result : Option model.ProtocolVersion) =>
      result = newestWithHandshake versions.val ⦄ :=
  rmcp.service.server.newest_version_with_initialize_spec versions h_fits

/--
info: 'Theorems.server.newest_version_with_initialize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server.newest_version_with_initialize

/-- **HS04b failure companion (Lean only)**: if some listed version does not fit, the call fails
with `maximumSizeExceeded` (`has_initialize` reads every element, patched line 570 through HS04c
and HS04d; no Rust `String` reaches the bound). With HS04b, the premise (P) of HS04b is exact.
Placement: internal. -/
theorem _root_.Theorems.server.newest_version_with_initialize_fail
    (versions : Slice model.ProtocolVersion) (h_fits : ¬ ∀ v ∈ versions.val, VersionFits v) :
    newest_version_with_initialize versions = fail .maximumSizeExceeded :=
  rmcp.service.server.newest_version_with_initialize_fail versions h_fits

/--
info: 'Theorems.server.newest_version_with_initialize_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server.newest_version_with_initialize_fail

/-- **Spec theorem for `rmcp::service::server::newest_index_with_initialize`** (HS04c,
patch-only, `partial_fixpoint`)

The kept index after visiting `index`, `index + 1`, …, `versions.len() - 1` (patched lines 551–563,
hunk S3): the last, in the order "the kept index `best` first, then the visited indices with the
handshake in increasing order", of the candidates whose version text is greatest in byte order
(`Defs.Handler.lastGreatest`); `best` itself is returned when `index ≥ versions.len()`. The kept
index competes whether or not its version has the handshake (HS04d compares its text only).
Premises, both sufficient: (B) a kept index is in bounds; (P) every listed version fits. No premise
on the length of the list (HSD5a): stated exception (W), the stack depth of this recursion (one
frame per visited element in a debug build; the model has no stack). The recursion terminates in the
model (it decreases `versions.len() - index`; Aeneas emits `partial_fixpoint`, which this statement
discharges). Placement: internal (private, patch-only; called by HS04b). Restated as
`Theorems.server.newest_index_with_initialize`. -/
theorem _root_.Theorems.server.newest_index_with_initialize
    (versions : Slice model.ProtocolVersion) (index : Usize)
    (best : Option Usize) (h_best : ∀ b : Usize, best = some b → b.val < versions.val.length)
    (h_fits : ∀ v ∈ versions.val, VersionFits v) :
    newest_index_with_initialize versions index best ⦃ (result : Option Usize) =>
      result.map (·.val) =
        lastGreatest (bytesAt versions.val)
          (best.toList.map (·.val) ++
            (List.range' index.val (versions.val.length - index.val)).filter
              (fun j => (versions.val[j]?).any hasHandshake)) ⦄ :=
  rmcp.service.server.newest_index_with_initialize_spec versions index best h_best h_fits

/--
info: 'Theorems.server.newest_index_with_initialize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server.newest_index_with_initialize

/-- **Spec theorem for `rmcp::service::server::is_newer_with_initialize`** (HS04d, patch-only)

`true` exactly when the version at `index` has the handshake and either there is no kept index or
the kept version's text is `≤` the current one in byte order (patched lines 565–577, hunk S3: `if
!versions[index].has_initialize() { return false; } match best { Some(best) =>
versions[best].as_str() <= versions[index].as_str(), None => true }`; `PartialOrd::le` of `str` is
the byte order). Premises, both sufficient: (B) `index` and the kept index are in bounds; (P) every
listed version fits (the function reads at most the two). The `_fail` companions give the Rust
panics of the two out-of-bounds indexings. Placement: internal (private, patch-only; called by
HS04c). Restated as `Theorems.server.is_newer_with_initialize`. -/
theorem _root_.Theorems.server.is_newer_with_initialize
    (versions : Slice model.ProtocolVersion) (index : Usize)
    (best : Option Usize) (h_index : index.val < versions.val.length)
    (h_best : ∀ b : Usize, best = some b → b.val < versions.val.length)
    (h_fits : ∀ v ∈ versions.val, VersionFits v) :
    is_newer_with_initialize versions index best ⦃ (result : Bool) =>
      result =
        ((versions.val[index.val]?).any hasHandshake &&
          best.all (fun b => decide (bytesAt versions.val b.val ≤ bytesAt versions.val index.val))) ⦄ :=
  rmcp.service.server.is_newer_with_initialize_spec versions index best h_index h_best h_fits

/--
info: 'Theorems.server.is_newer_with_initialize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server.is_newer_with_initialize

/-- **HS04d failure companion**: an `index` out of bounds panics at `versions[index]` (patched
line 570, evaluated first): `fail arrayOutOfBounds`. Not reached from HS04c, which checks
`index >= versions.len()` first. Placement: internal. -/
theorem _root_.Theorems.server.is_newer_with_initialize_fail_index
    (versions : Slice model.ProtocolVersion) (index : Usize)
    (best : Option Usize) (h_index : versions.val.length ≤ index.val) :
    is_newer_with_initialize versions index best = fail .arrayOutOfBounds :=
  rmcp.service.server.is_newer_with_initialize_fail_index versions index best h_index

/--
info: 'Theorems.server.is_newer_with_initialize_fail_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server.is_newer_with_initialize_fail_index

/-- **HS04d failure companion**: with `index` in bounds, the version there having the handshake,
and a kept index out of bounds, `versions[best]` panics (patched line 574): `fail
arrayOutOfBounds`. Not reached from HS04c, whose kept index is always an earlier index. Premise (P)
as in HS04d. Placement: internal. -/
theorem _root_.Theorems.server.is_newer_with_initialize_fail_best
    (versions : Slice model.ProtocolVersion) (index : Usize)
    (b : Usize) (h_index : index.val < versions.val.length)
    (h_fits : ∀ v ∈ versions.val, VersionFits v)
    (h_handshake : (versions.val[index.val]?).any hasHandshake = true)
    (h_best : versions.val.length ≤ b.val) :
    is_newer_with_initialize versions index (some b) = fail .arrayOutOfBounds :=
  rmcp.service.server.is_newer_with_initialize_fail_best versions index b h_index h_fits h_handshake
    h_best

/--
info: 'Theorems.server.is_newer_with_initialize_fail_best' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.server.is_newer_with_initialize_fail_best

end rmcp.service.server
