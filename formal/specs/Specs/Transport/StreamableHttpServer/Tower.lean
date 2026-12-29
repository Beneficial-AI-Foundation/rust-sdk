/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hoang Le Truong
-/
module
public import Defs
public import Rmcp.Funs
import Proofs.Transport.TowerChecks

@[expose] public section

/-!
# Public API of `crates/rmcp/src/transport/streamable_http_server/tower.rs` (HV06–HV11)

The default configuration of the Streamable HTTP server and the five setters of its `Host` and
`Origin` checks. Each row says that the call does not panic and that its result satisfies the
guarantee; the `_fail` companions of HV07 and HV09 state failing cases. What the two allowlists and
the enforcement flag decide is stated by `Theorems.tower.validate_dns_rebinding_headers` (HV05,
private function, in `formal/proofs/Proofs/Internal/Transport/StreamableHttpServer/Tower.lean`;
there also its two parts, `Theorems.tower.parse_host_header` (HV03) and
`Theorems.tower.validate_origin_header` (HV04), and, for the default configuration,
`Theorems.tower.validate_dns_rebinding_headers_spec_of_default`, C4). "Is checked", "passes" and "is
refused" below mean the result of that function, not the answer of the service.

| ID | Function | Statement | Guarantee | Premises |
|---|---|---|---|---|
| HV06 | `Default::default` | `StreamableHttpServerConfig.Insts.CoreDefaultDefault.default_spec` | every field of the default configuration | none |
| HV07 | `with_allowed_hosts` | `StreamableHttpServerConfig.with_allowed_hosts_spec` | `allowed_hosts` is the list of the converted entries, in order; nothing else changes | caller code, list size; exceptions (I), (P) |
| HV07 | `…` (`_fail_into_iter`, `_fail_into`, `_fail_size`) | three companions | a failing `into_iter`, the first failing `into`, and the Lean-only list bound | the failing case |
| HV08 | `disable_allowed_hosts` | `StreamableHttpServerConfig.disable_allowed_hosts_spec` | `allowed_hosts` is empty; nothing else changes | none |
| HV09 | `with_allowed_origins` | `StreamableHttpServerConfig.with_allowed_origins_spec` | as HV07 for `allowed_origins`; the enforcement flag is kept | as HV07 |
| HV09 | `…` (`_fail_into_iter`, `_fail_into`, `_fail_size`) | three companions | as for HV07 | the failing case |
| HV10 | `enforce_origin_validation` | `StreamableHttpServerConfig.enforce_origin_validation_spec` | the enforcement flag is set; nothing else changes | none |
| HV11 | `disable_allowed_origins` | `StreamableHttpServerConfig.disable_allowed_origins_spec` | `allowed_origins` is empty and the flag cleared; nothing else changes | none |

The table lists the 12 top-level statements of the cycle (HV06–HV11 with the failing cases of HV07
and HV09), signed off by the spec owner (Hoang Le Truong) on 2026-12-18 with their theorem
docstrings (decision HVD8; the draft `formal/specs/Drafts/HttpChecks.lean` at `406918c`, sha256
`3002b55952e496f7aeb9c86fdf1c31605d661cfdda3c83f9e3fb99b4d2f14c1f`, removed at incorporation), which
are reproduced unchanged; drafted by AI (Claude Code `mcp-spec`, `claude-opus-5-5`), revised after
two review rounds and a follow-up review. **Premises** of HV07 and HV09: "caller code", the facts
`h_into_iter`, `h_yields` and `h_into` about the caller's iterator and conversion; "list size",
`h_len`, at most `usize::MAX` entries, which every Rust `Vec` meets; a `Vec<String>` or an array of
`&str` meets all of them. **Exceptions, not premises**: (I) and (P), stated in HV07, accepted by the
spec owner with the statements (keys of `formal/specs/README.md`).

**Behaviours recorded**: O1–O13 are the observations of the translation stage
(`formal/trusted/evidence/README.md`, "Observations for the owner (patch 27)"); the statements
describe them as they are.

**How the entries are read**: `allowed_hosts` as TR22 and TR23 state, `allowed_origins` as TR25 and
TR26 (`formal/specs/README.md`), bug H82 included (`formal/docs/FINDINGS.md`): an entry whose port
is not a `u16` admits its host or origin on every port.

**Not covered** (HVD1): the async `handle`, which calls that function first and, on `Err`, returns
its response (lines 1960–1964; read from the source, not proved), the 405 responses, the protocol
header checks other than `validate_protocol_version_header` (TR14), the other setters and every
other item of `tower.rs` that `formal/specs/README.md` does not list. Not covered either: allocation
failure and capacity overflow (`formal/docs/TRUSTED_BASE.md`, "Allocation failure") and the drop of
a replaced list. **Not claimed**: that every request is checked, or that DNS rebinding is prevented.

**Linkage**: `patch-27` for all six: the statements are about the copy with translation patch 27.
Its hunk D changes the type of the field `session_store` there; hunks S1 and S2 rewrite HV07 and
HV09; the other bodies are upstream's.

**Definitions used**: `Defs.CodecState.IterYields` (HV07, HV09), `Defs.TransportServer.seconds`
(HV06). HV06 also names the opaque trusted constant `ExtModel.newCancellationToken`.

**Line citations.** A bare line number is a line of `tower.rs` at upstream `7caec76`; "patched"
lines are those of the copy with patches 01–27. HV06 impl 336–352, `fn` 337–351, patched `fn`
697–711; HV07 355–361, patched 717–727; HV08 363–366, patched 729–732; HV09 367–373, patched
734–744; HV10 375–378, patched 746–749; HV11 380–384, patched 751–755.

**Translated configuration** (the statements hold only for it): target `x86_64-unknown-linux-gnu`,
`--no-default-features` with the features `request-state`, `server`, `client`, `client-side-sse`,
`transport-streamable-http-server`, `transport-streamable-http-client` and `auth` (plan Section 15,
human decision H1), with `overflow-checks=true` and `debug-assertions=true`; Charon 0.1.343, Aeneas
`nightly-2026.12.24-e70d34e` (until 2026-12-29 Charon 0.1.338, Aeneas `nightly-2026.12.08-0a8562f`);
the copy with translation patches 01–27.

## Provenance

*Proofs.* Each statement is restated as `Theorems.tower.StreamableHttpServerConfig.<function>`
(HV06: `Theorems.tower.StreamableHttpServerConfig.Insts.CoreDefaultDefault.default`; `_spec`
dropped, the `_fail_…` companions keep their names), proved by the spec theorem in
`formal/proofs/Proofs/Transport/TowerChecks.lean` and followed by the assumptions its proof depends
on, checked by `#print axioms` under `#guard_msgs`. The restatements stay in the namespace of the
function (`theorem _root_.Theorems.…`), so that the statement text is unchanged; statement identity
with the signed-off draft was checked mechanically (whitespace normalised; the docstrings byte for
byte).
-/

open Aeneas Aeneas.Std Result
open Defs.CodecState (IterYields)
open Defs.TransportServer (seconds)

namespace rmcp.transport.streamable_http_server.tower

/-! ## HV06: `Default for StreamableHttpServerConfig` (lines 336–352; patched `fn` 697–711) -/

/-- **Spec theorem for `<StreamableHttpServerConfig as Default>::default`** (HV06)

Every field of the default configuration (lines 338–350): SSE keep-alive 15 s, SSE retry 3 s, the
legacy session mode on, JSON responses off, a new cancellation token, the `Host` allowlist
`localhost`, `127.0.0.1`, `::1`, an empty `Origin` allowlist with the enforcement flag cleared, no
session store, a request body limit of 4 MiB (`DEFAULT_MAX_REQUEST_BODY_BYTES`, line 54), no
required protocol metadata. No premise.

Recorded: O4: with an empty `Origin` list and the flag cleared no `Origin` is checked (lines
1361–1363, HV04). This departs from the MCP specification, which requires servers to validate the
`Origin` header (`formal/trusted/evidence/README.md`, O4); `with_allowed_origins` with a non-empty
list (HV09) or `enforce_origin_validation` (HV10) switches the check on. O6: the three hosts have no
port, so they pass on every port.

The token is the opaque `ExtModel.newCancellationToken`, named only as the value returned: nothing
is said about it, nor about the tokens or the configurations of two calls (HVD5). Linkage `patch-27`
(hunk D). Placement: top-level. -/
theorem _root_.Theorems.tower.StreamableHttpServerConfig.Insts.CoreDefaultDefault.default :
    StreamableHttpServerConfig.Insts.CoreDefaultDefault.default ⦃
      (result : StreamableHttpServerConfig) =>
      ∃ hosts : alloc.vec.Vec String,
        hosts.val = ["localhost", "127.0.0.1", "::1"] ∧
        result =
          { sse_keep_alive := some (seconds 15#u64), sse_retry := some (seconds 3#u64),
            legacy_session_mode := true, json_response := false,
            cancellation_token := ExtModel.newCancellationToken,
            allowed_hosts := hosts, allowed_origins := alloc.vec.Vec.new String,
            validate_empty_origin_allowlist := false, session_store := none,
            max_request_body_bytes := 4194304#usize,
            stateless_protocol_metadata_required := false } ⦄ :=
  rmcp.transport.streamable_http_server.tower.StreamableHttpServerConfig.Insts.CoreDefaultDefault.default_spec

/--
info: 'Theorems.tower.StreamableHttpServerConfig.Insts.CoreDefaultDefault.default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.StreamableHttpServerConfig.Insts.CoreDefaultDefault.default

/-! ## HV07: `StreamableHttpServerConfig::with_allowed_hosts` (lines 355–361; patched 717–727) -/

/-- **Spec theorem for `StreamableHttpServerConfig::with_allowed_hosts`** (HV07)

The configuration with `allowed_hosts` replaced by the entries of the argument, each converted by
the caller's `into()`, in iteration order, repetitions and blank entries kept (line 359; patched
721–725, hunk S1: `into_iter`, then `next`, `into` and `push` per entry until `None`). Every other
field is unchanged.

Recorded: O13: every text is accepted, without an error. O3: an empty argument gives the empty list,
with which every well-formed host passes (HV05), as with `disable_allowed_hosts` (HV08); a
non-empty list of blank entries lets none pass. What an entry admits: TR22, TR23 (O6; bug H82).

Premises: caller code (`h_into_iter`: `allowed_hosts.into_iter()` returns `it`; `h_yields`: `it`
yields `items`, then `None`, `Defs.CodecState.IterYields`; `h_into`: each item converts to the
string at the same position), and the list size (`h_len`, the bound of the Lean `Vec::push`; every
Rust `Vec` meets it). The `_fail` companions state a failing `into_iter`, the first failing `into`
and the list bound. **Not stated** (as for Z09): a `next` that fails or does not return, an iterator
that never ends, and an `into_iter` or `into` that does not return.

Exceptions, not premises: (I) a caller conversion or iterator with side effects outside its argument
or state, or whose result depends on anything else; (P) a caller `Drop` (of the iterator) that
panics.

**Rust-level condition** (that of Z09, human decisions ZD5 to ZD5c), not a premise: the theorem
holds for the patched code without it. It says when the statement also describes upstream, whose
`collect` (line 359), unlike the loop of hunk S1, calls the iterator's `size_hint` and may consume
it through `fold` or `try_fold`. The iterator is finite; its `size_hint` returns, without side
effect or panic, with a lower bound not above the number of items still to be yielded; and no impl,
written outside the standard library, of `TrustedLen`, `InPlaceIterable`, `TrustedRandomAccess`,
`TrustedRandomAccessNoCoerce` or `TrustedStep` applies to the iterator or anything it is built from.
Exception: for a finite length, announced by `size_hint`, whose `Vec<String>` would exceed
`isize::MAX` bytes both forms fail, at different points (not modelled). Reasons and library lines:
`Theorems.model.SubscriptionFilterBuilder.resource_subscriptions` (Z09, the same expression).

Linkage `patch-27` (hunks S1, D). Placement: top-level. -/
theorem _root_.Theorems.tower.StreamableHttpServerConfig.with_allowed_hosts
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_hosts : T1)
    (it : Clause1_IntoIter) (items : List T0) (strings : List String)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_hosts = ok it)
    (h_yields : IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it items)
    (h_into :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) items strings)
    (h_len : strings.length ≤ Usize.max) :
    StreamableHttpServerConfig.with_allowed_hosts coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_hosts ⦃
      (result : StreamableHttpServerConfig) =>
      ∃ v : alloc.vec.Vec String,
        v.val = strings ∧ result = { self with allowed_hosts := v } ⦄ :=
  rmcp.transport.streamable_http_server.tower.StreamableHttpServerConfig.with_allowed_hosts_spec
    coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self allowed_hosts it items
    strings h_into_iter h_yields h_into h_len

/--
info: 'Theorems.tower.StreamableHttpServerConfig.with_allowed_hosts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.StreamableHttpServerConfig.with_allowed_hosts

/-- **HV07, failing `into_iter`**: a failure of the caller's `allowed_hosts.into_iter()`, which is
called first (line 359; patched 722), is the failure of the call. The Rust-level condition is not
needed: upstream too calls `into_iter` before anything else. Placement: top-level. -/
theorem _root_.Theorems.tower.StreamableHttpServerConfig.with_allowed_hosts_fail_into_iter
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_hosts : T1) (e : Error)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_hosts = fail e) :
    StreamableHttpServerConfig.with_allowed_hosts coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_hosts = fail e :=
  rmcp.transport.streamable_http_server.tower.StreamableHttpServerConfig.with_allowed_hosts_fail_into_iter
    coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self allowed_hosts e
    h_into_iter

/--
info: 'Theorems.tower.StreamableHttpServerConfig.with_allowed_hosts_fail_into_iter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.StreamableHttpServerConfig.with_allowed_hosts_fail_into_iter

/-- **HV07, failing `into`**: if the iterator yields `pre`, then `x`, then `post`, the entries of
`pre`, at most `usize::MAX` of them (`h_len`), convert and the conversion of `x` fails with `e`, the
call fails with `e`: the entries are converted in order, each before the next is requested (patched
722–724). The iterator premise covers the whole list, also the entries after `x`, which Rust never
requests (as for Z09): if `next` fails or does not return there, this companion says nothing. The
exceptions and the Rust-level condition of HV07 apply. Placement: top-level. -/
theorem _root_.Theorems.tower.StreamableHttpServerConfig.with_allowed_hosts_fail_into
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_hosts : T1)
    (it : Clause1_IntoIter) (pre : List T0) (x : T0) (post : List T0)
    (pre_strings : List String) (e : Error)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_hosts = ok it)
    (h_yields :
      IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it (pre ++ x :: post))
    (h_into_pre :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) pre
        pre_strings)
    (h_len : pre_strings.length ≤ Usize.max)
    (h_into_x : coreconvertIntoT0StringInst.into x = fail e) :
    StreamableHttpServerConfig.with_allowed_hosts coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_hosts = fail e :=
  rmcp.transport.streamable_http_server.tower.StreamableHttpServerConfig.with_allowed_hosts_fail_into
    coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self allowed_hosts it pre x
    post pre_strings e h_into_iter h_yields h_into_pre h_len h_into_x

/--
info: 'Theorems.tower.StreamableHttpServerConfig.with_allowed_hosts_fail_into' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.StreamableHttpServerConfig.with_allowed_hosts_fail_into

/-- **HV07, too many entries (Lean only)**: after exactly `Usize.max` converted entries, one more
that converts makes the push fail with `maximumSizeExceeded` (the bound of the Lean `Vec::push`;
patched 723). The iterator premise covers the whole list, also the entries after `x`. No Rust run
reaches this push: a `Vec<String>` has at most `isize::MAX` bytes, so the loop fails earlier
(capacity overflow or allocation failure, not modelled). Under the Rust-level condition of HV07
upstream's `collect` fails too; outside it `collect` may return. The exceptions of HV07 apply: under
(I), with an `into()` that ends the iteration, both forms may return. Placement: top-level. -/
theorem _root_.Theorems.tower.StreamableHttpServerConfig.with_allowed_hosts_fail_size
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_hosts : T1)
    (it : Clause1_IntoIter) (pre : List T0) (x : T0) (post : List T0)
    (pre_strings : List String) (s : String)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_hosts = ok it)
    (h_yields :
      IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it (pre ++ x :: post))
    (h_into_pre :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) pre
        pre_strings)
    (h_len : pre_strings.length = Usize.max)
    (h_into_x : coreconvertIntoT0StringInst.into x = ok s) :
    StreamableHttpServerConfig.with_allowed_hosts coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_hosts = fail .maximumSizeExceeded :=
  rmcp.transport.streamable_http_server.tower.StreamableHttpServerConfig.with_allowed_hosts_fail_size
    coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self allowed_hosts it pre x
    post pre_strings s h_into_iter h_yields h_into_pre h_len h_into_x

/--
info: 'Theorems.tower.StreamableHttpServerConfig.with_allowed_hosts_fail_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.StreamableHttpServerConfig.with_allowed_hosts_fail_size

/-! ## HV08: `StreamableHttpServerConfig::disable_allowed_hosts` (lines 363–366; patched 729–732) -/

/-- **Spec theorem for `StreamableHttpServerConfig::disable_allowed_hosts`** (HV08)

The configuration with an empty `allowed_hosts` (line 364) and every other field unchanged. Never
fails; no premise.

Recorded: O3: with the empty list every well-formed host passes (HV05). Still refused with a 400
(HV03): a malformed `Host` value, whatever the URI names (O2), and a request with neither a `Host`
nor an authority of the URI. The `Origin` settings are untouched: with the default ones neither
allowlist check remains (O4, a departure from the MCP specification, see HV06). Linkage `patch-27`
(hunk D only). Placement: top-level. -/
theorem _root_.Theorems.tower.StreamableHttpServerConfig.disable_allowed_hosts
    (self : StreamableHttpServerConfig) :
    StreamableHttpServerConfig.disable_allowed_hosts self ⦃
      (result : StreamableHttpServerConfig) =>
      result = { self with allowed_hosts := alloc.vec.Vec.new String } ⦄ :=
  rmcp.transport.streamable_http_server.tower.StreamableHttpServerConfig.disable_allowed_hosts_spec
    self

/--
info: 'Theorems.tower.StreamableHttpServerConfig.disable_allowed_hosts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.StreamableHttpServerConfig.disable_allowed_hosts

/-! ## HV09: `StreamableHttpServerConfig::with_allowed_origins` (lines 367–373; patched 734–744) -/

/-- **Spec theorem for `StreamableHttpServerConfig::with_allowed_origins`** (HV09)

As HV07 for `allowed_origins` (line 371; patched 738–742, hunk S2): the list is replaced by the
converted entries, in iteration order, repetitions and blank entries kept; every other field is
unchanged, in particular the enforcement flag `validate_empty_origin_allowlist`.

Recorded: O13: every text is accepted, without an error; an entry that denotes no origin still
makes the list non-empty, so the `Origin` is checked (line 1361, HV04). O4: an empty argument
switches the check off, unless the flag is set; with any list a request without an `Origin` passes
this check (lines 1364–1366, HV04). What an entry admits: TR25, TR26 (O6; bug H82).

Premises, what is not stated, the exceptions (I) and (P) and the Rust-level condition (for the
`collect` of line 371): as HV07. Linkage `patch-27` (hunks S2, D). Placement: top-level. -/
theorem _root_.Theorems.tower.StreamableHttpServerConfig.with_allowed_origins
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_origins : T1)
    (it : Clause1_IntoIter) (items : List T0) (strings : List String)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_origins = ok it)
    (h_yields : IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it items)
    (h_into :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) items strings)
    (h_len : strings.length ≤ Usize.max) :
    StreamableHttpServerConfig.with_allowed_origins coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_origins ⦃
      (result : StreamableHttpServerConfig) =>
      ∃ v : alloc.vec.Vec String,
        v.val = strings ∧ result = { self with allowed_origins := v } ⦄ :=
  rmcp.transport.streamable_http_server.tower.StreamableHttpServerConfig.with_allowed_origins_spec
    coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self allowed_origins it items
    strings h_into_iter h_yields h_into h_len

/--
info: 'Theorems.tower.StreamableHttpServerConfig.with_allowed_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.StreamableHttpServerConfig.with_allowed_origins

/-- **HV09, failing `into_iter`**: as `with_allowed_hosts_fail_into_iter` (line 371; patched 739).
Placement: top-level. -/
theorem _root_.Theorems.tower.StreamableHttpServerConfig.with_allowed_origins_fail_into_iter
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_origins : T1) (e : Error)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_origins = fail e) :
    StreamableHttpServerConfig.with_allowed_origins coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_origins = fail e :=
  rmcp.transport.streamable_http_server.tower.StreamableHttpServerConfig.with_allowed_origins_fail_into_iter
    coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self allowed_origins e
    h_into_iter

/--
info: 'Theorems.tower.StreamableHttpServerConfig.with_allowed_origins_fail_into_iter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.StreamableHttpServerConfig.with_allowed_origins_fail_into_iter

/-- **HV09, failing `into`**: as `with_allowed_hosts_fail_into` (patched 739–741), the exceptions
and the Rust-level condition of HV07 included. Placement: top-level. -/
theorem _root_.Theorems.tower.StreamableHttpServerConfig.with_allowed_origins_fail_into
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_origins : T1)
    (it : Clause1_IntoIter) (pre : List T0) (x : T0) (post : List T0)
    (pre_strings : List String) (e : Error)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_origins = ok it)
    (h_yields :
      IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it (pre ++ x :: post))
    (h_into_pre :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) pre
        pre_strings)
    (h_len : pre_strings.length ≤ Usize.max)
    (h_into_x : coreconvertIntoT0StringInst.into x = fail e) :
    StreamableHttpServerConfig.with_allowed_origins coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_origins = fail e :=
  rmcp.transport.streamable_http_server.tower.StreamableHttpServerConfig.with_allowed_origins_fail_into
    coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self allowed_origins it pre x
    post pre_strings e h_into_iter h_yields h_into_pre h_len h_into_x

/--
info: 'Theorems.tower.StreamableHttpServerConfig.with_allowed_origins_fail_into' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.StreamableHttpServerConfig.with_allowed_origins_fail_into

/-- **HV09, too many entries (Lean only)**: as `with_allowed_hosts_fail_size` (patched 740), the
exceptions and the Rust-level condition of HV07 included. Placement: top-level. -/
theorem _root_.Theorems.tower.StreamableHttpServerConfig.with_allowed_origins_fail_size
    {T0 T1 Clause1_IntoIter : Type}
    (coreconvertIntoT0StringInst : core.convert.Into T0 String)
    (coreitertraitscollectIntoIteratorInst :
      core.iter.traits.collect.IntoIterator T1 T0 Clause1_IntoIter)
    (self : StreamableHttpServerConfig) (allowed_origins : T1)
    (it : Clause1_IntoIter) (pre : List T0) (x : T0) (post : List T0)
    (pre_strings : List String) (s : String)
    (h_into_iter : coreitertraitscollectIntoIteratorInst.into_iter allowed_origins = ok it)
    (h_yields :
      IterYields coreitertraitscollectIntoIteratorInst.iteratorInst.next it (pre ++ x :: post))
    (h_into_pre :
      List.Forall₂ (fun item str => coreconvertIntoT0StringInst.into item = ok str) pre
        pre_strings)
    (h_len : pre_strings.length = Usize.max)
    (h_into_x : coreconvertIntoT0StringInst.into x = ok s) :
    StreamableHttpServerConfig.with_allowed_origins coreconvertIntoT0StringInst
      coreitertraitscollectIntoIteratorInst self allowed_origins = fail .maximumSizeExceeded :=
  rmcp.transport.streamable_http_server.tower.StreamableHttpServerConfig.with_allowed_origins_fail_size
    coreconvertIntoT0StringInst coreitertraitscollectIntoIteratorInst self allowed_origins it pre x
    post pre_strings s h_into_iter h_yields h_into_pre h_len h_into_x

/--
info: 'Theorems.tower.StreamableHttpServerConfig.with_allowed_origins_fail_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.StreamableHttpServerConfig.with_allowed_origins_fail_size

/-! ## HV10: `StreamableHttpServerConfig::enforce_origin_validation` (lines 375–378; patched
746–749) -/

/-- **Spec theorem for `StreamableHttpServerConfig::enforce_origin_validation`** (HV10)

The configuration with the flag `validate_empty_origin_allowlist` set (line 376) and every other
field unchanged, in particular the `Origin` allowlist. Never fails; no premise.

The `Origin` is then checked whatever the list (line 1361, HV04): with an empty list every present
`Origin` is refused, while a request without one still passes this check (O4). Linkage `patch-27`
(hunk D only). Placement: top-level. -/
theorem _root_.Theorems.tower.StreamableHttpServerConfig.enforce_origin_validation
    (self : StreamableHttpServerConfig) :
    StreamableHttpServerConfig.enforce_origin_validation self ⦃
      (result : StreamableHttpServerConfig) =>
      result = { self with validate_empty_origin_allowlist := true } ⦄ :=
  rmcp.transport.streamable_http_server.tower.StreamableHttpServerConfig.enforce_origin_validation_spec
    self

/--
info: 'Theorems.tower.StreamableHttpServerConfig.enforce_origin_validation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.StreamableHttpServerConfig.enforce_origin_validation

/-! ## HV11: `StreamableHttpServerConfig::disable_allowed_origins` (lines 380–384; patched
751–755) -/

/-- **Spec theorem for `StreamableHttpServerConfig::disable_allowed_origins`** (HV11)

The configuration with an empty `allowed_origins` (line 381) and the flag
`validate_empty_origin_allowlist` cleared (line 382), also after `enforce_origin_validation`; every
other field is unchanged. Never fails; no premise. With this configuration no `Origin` is checked
(lines 1361–1363, HV04; O4, see HV06). Linkage `patch-27` (hunk D only). Placement: top-level. -/
theorem _root_.Theorems.tower.StreamableHttpServerConfig.disable_allowed_origins
    (self : StreamableHttpServerConfig) :
    StreamableHttpServerConfig.disable_allowed_origins self ⦃
      (result : StreamableHttpServerConfig) =>
      result =
        { self with
          allowed_origins := alloc.vec.Vec.new String
          validate_empty_origin_allowlist := false } ⦄ :=
  rmcp.transport.streamable_http_server.tower.StreamableHttpServerConfig.disable_allowed_origins_spec
    self

/--
info: 'Theorems.tower.StreamableHttpServerConfig.disable_allowed_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Theorems.tower.StreamableHttpServerConfig.disable_allowed_origins

end rmcp.transport.streamable_http_server.tower
