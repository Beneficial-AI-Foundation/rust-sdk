# Translation blockers of the `Router` results (RT01–RT03)

Status: **worked around** by translation patch 24 (`formal/trusted/patches/24-router.patch`; RTD1 of
2026-12-12: scope A (a patch with hunks L1, L2, G1); signed off on 2026-12-13, RTD4). **No upstream
issue filed** as of 2026-12-12; the draft below is not filed. Measured 2026-12-12 with Aeneas
`nightly-2026.12.08-0a8562f`, Charon 0.1.338, Rust `nightly-2026-11-25`, Lean `v4.36.0`. The crate
measurement translates the copy of upstream `7caec76` with patches 01–23 and patch 24 (or patch 24
with one change reverted), with the start points of RT01–RT03 (or of the unmodified `Router`
methods) and the options of `scripts/aeneas-translate.sh`. The standalone reproducer is a one-file
crate (`[package] name = "repro"`, `edition = "2024"`, no dependency, an empty `[workspace]`),
translated as `scripts/aeneas-issues.sh` runs it; it was run on 2026-12-12 with the result stated.

Measurement (2026-12-12), per hunk of patch 24 (the details are in the patch header, "Why each hunk
is needed"):

- L1, L2 (the results inline in the async `handle_request`), measured with the unmodified source
  and the start points `{impl rmcp::service::Service for
  rmcp::handler::server::router::Router<S>}::handle_request` and `::get_info`: Charon reports
  "Coroutine types are not supported yet" and "Coroutines are not supported" on the async methods
  of the impl (`router.rs` 78:5, 82:10, 82:39, 93:5, 97:10, 97:86) and of the traits `Service` and
  `ServerHandler`, and "GATs cannot work with the `--lift-associated-types` option" on
  `ServerHandler`, `ServiceRole` and `Service`; the script stops with "charon reported errors"
  (exit 1, before Aeneas). Charon does not translate async functions (coroutines); no Aeneas
  issue, so no reproducer. The helpers make the synchronous expressions targets of their own.
- G1: `get_info` alone as start point gives the same Charon errors (Charon translates the whole
  impl, with its async methods, and the trait `ServerHandler` of `S`, whose `get_info` the method
  calls), so the body after the handler's call moves into the helper `mark_tools_list_changed`.
  With the helper and the original `Default::default`, Aeneas reports "Arrow types are not
  supported yet" at `router.rs` lines 180:0-188:1 (the helper; line numbers of the patched copy)
  and does not generate it (exit 1): Issue 1 below.

## Issue 1 (Aeneas): a trait-method item `Default::default` passed as `FnOnce` (hunk G1)

**Effect here.** `get_info` of `Router<S>` (`handler/server/router.rs` lines 153–160 at `7caec76`)
sets the tools capability with `info.capabilities.tools.get_or_insert_with(Default::default)
.list_changed = Some(true)`: the path of the trait method `Default::default`, resolved to the
derived `Default` of `ToolsCapability`, used where `Option::get_or_insert_with` expects an
`FnOnce() -> T`. Moved unchanged into the helper `mark_tools_list_changed` (RT03), Aeneas reports
"Arrow types are not supported yet" for the helper and does not generate it. The same message as
Issue 1 of [`aeneas-capabilities.md`](aeneas-capabilities.md) (`capabilities-1`, the inherent
associated function `BTreeMap::new`), here for a trait method; Issue 1 of
[`aeneas-prompt.md`](aeneas-prompt.md) (`prompt-1`) records "Unimplemented" for the trait-method
item `Into::into`. Worked around by hunk G1: the closure
`|| crate::model::ToolsCapability::default()`, which captures nothing and calls the same derived
`Default::default` of `ToolsCapability` once, only when the option is `None`, with
`#[allow(clippy::redundant_closure)]` (as patches 05, 10, 14, 17, 20; clippy's suggestion, the
associated function item `crate::model::ToolsCapability::default`, is the form of
`capabilities-1`).

<!-- repro: id=router-1 patch=24 hunk=G1 crate=repro edition=2024
     expect="Arrow types are not supported yet" -->
**Reproducer** (whole-crate translation):

```rust
#[derive(Default)]
pub struct Capability {
    pub list_changed: Option<bool>,
}

pub fn mark(mut capability: Option<Capability>) -> Option<Capability> {
    capability.get_or_insert_with(Default::default).list_changed = Some(true);
    capability
}
```

Result: Charon exit 0, Aeneas exit 1 (`scripts/aeneas-issues.sh router-1`: STILL PRESENT):
"Arrow types are not supported yet" for `mark` (`src/lib.rs` lines 6:0-9:1), which is not
generated. The same crate with `capability.get_or_insert_with(|| Capability::default())` (the
form of hunk G1) gives Charon and Aeneas exit 0, a closure instance
`mark.closure.Insts.CoreOpsFunctionFnOnceTupleCapability` whose `call_once` is
`Capability.Insts.CoreDefaultDefault.default`, and a definition of `mark`.

**Retire when:** Aeneas translates a trait-method item passed as `FnOnce` (the reproducer gives
Aeneas exit 0 and a definition of `mark`); then the closure of hunk G1 can go back to
`Default::default`. The helpers of L1, L2 and the helper of G1 itself are not workarounds of an
Aeneas issue (they make the synchronous code a target); they stay while `handle_request` and
`get_info` are not targets.

**Draft issue text** (not filed).

> *"Arrow types are not supported yet" for a trait-method item passed as `FnOnce`
> (`Option::get_or_insert_with(Default::default)`)*
>
> With Aeneas `nightly-2026.12.08-0a8562f` and Charon 0.1.338, passing the path of a trait method
> (`Default::default`, resolved to a derived impl) where a closure is expected makes Aeneas fail
> with "Arrow types are not supported yet", and the calling function is not generated (exit 1).
> Minimal crate: the function above, `charon cargo --preset=aeneas`, then `aeneas -backend lean`.
> Expected: the function item translated as an `FnOnce` instance whose `call_once` calls the
> method, as Aeneas already does for the equivalent closure `|| Capability::default()`.

## Last run

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `router-1` STILL PRESENT, the same verdict, with the same
Charon and Aeneas exit codes, as in a run with `nightly-2026.12.08-0a8562f` the same day. Per hunk:
no retirement candidate. The hunks that no reproducer names, L1 and L2, were measured on 2026-12-29
with this toolchain by re-translating without each (record only, human decision of 2026-12-29):
without either, Charon stops (exit 101), as a `start_from` entry names the helper that the deletion
removes (`list_tools_result`, `list_prompts_result`); the variants L1k and L2k, the upstream arm
restored with the helper kept, unused, translate, build and pass the linkage check, but are not
candidates, as deleting the hunk itself removes the helper and with it a proved target (RT01, RT02),
and a helper kept unused would no longer be the code the SDK runs; no retirement candidate
(`../evidence/README.md`, "Hunk-deletion trials of 2026-12-29 (step 8, Aeneas
nightly-2026.12.24-e70d34e)").

Before 2026-12-29: `scripts/aeneas-issues.sh router-1` (2026-12-12, pinned bundle
`nightly-2026.12.08-0a8562f`): STILL PRESENT; per hunk: keep patch 24 G1 (no retirement candidate).
