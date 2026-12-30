# Translation blockers of the second half of `model.rs` (MH01–MH39)

Status: **worked around** by translation patch 21 (`formal/trusted/patches/21-modelrest.patch`,
hunk T1; human decision MHD1, 2026-12-05: adopted as drafted, scope MH01–MH39) for Issue 1 and by a
Charon `opaque` entry for the type `rmcp::model::extension::Extensions` (human decision MHD2,
2026-12-05) for Issue 2. **No upstream
issue filed** as of 2026-12-05; the drafts below are not filed. Measured 2026-12-05 with Aeneas
`nightly-2026.11.28-b434e6e` (the pin until 2026-12-11), Charon 0.1.329, Rust `nightly-2026-11-25`,
Lean `v4.36.0`. The crate measurements translate the copy of upstream `7caec76` with patches 01–20
(`scripts/apply-patches.sh`) with the options of `scripts/aeneas-translate.sh` and the 41 start
points measured (the 39 targets MH01–MH39 and the `Deref`/`DerefMut` impls of
`TaskStatusNotificationParams`). The standalone reproducers are one-file crates, translated as
`scripts/aeneas-issues.sh` runs them (`charon cargo --preset=aeneas --dest-file <id>.llbc`, then
`aeneas -backend lean -dest out <id>.llbc`, `RUSTUP_TOOLCHAIN=nightly-2026-11-25`; on macOS
`DYLD_FALLBACK_LIBRARY_PATH=/usr/lib`).

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `modelrest-1` and `modelrest-2` STILL PRESENT, the same
verdict, with the same Charon and Aeneas exit codes, as in a run with `nightly-2026.12.08-0a8562f`
the same day. The workaround is still needed.

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `modelrest-1`, `modelrest-2` STILL PRESENT, the same verdict
as with `nightly-2026.11.28-b434e6e`. The workaround is still needed.

Measurement (2026-12-05).

1. All 41 start points with the unmodified `model.rs`: Aeneas stops with "Dynamic trait types are
   not supported yet" on `model/extension.rs` lines 43–47 (the type `Extensions`) and 282–287
   (the trait `AnyClone`), then the fatal `CFailure` in `compute_back_ty_num_levels` (exit 2).
   `Extensions` is reached only through the request and notification envelopes of the three
   enum targets MH32 `ClientRequest::method`, MH38 and MH39 (`TryInto<CancelledNotification>` of
   `ServerNotification` and `ClientNotification`); Issue 2.
2. Without those three start points (38 left): Charon and Aeneas exit 0, every target has a real
   body and no `sorry` is generated, but `lake build Rmcp` fails on
   `ServerResult::strip_result_type_for_legacy_peer` (MH36): the closure's `FnOnce` instance does
   not typecheck ("Type mismatch … closure → ResultType → Result (Bool × ResultType) but is
   expected to have type closure → ResultType → Result Bool"; Issue 1), and the library has no
   `core.option.Option.take_if` and no `core.option.Option.get_or_insert` (MH37
   `fill_missing_cache_hints`). `get_or_insert` is a library gap, not an Aeneas issue: it gets an
   exact model in `formal/trusted/Rmcp/FunsExternal.lean` (as `get_or_insert_with` and
   `get_or_insert_default` of patches 14 and 16).
3. With hunk T1 of patch 21 and the `get_or_insert` model: `lake build --wfail Rmcp RmcpExternal`
   exits 0 (38 start points).
4. With the `opaque` entry `rmcp::model::extension::Extensions` (the type only, as
   `InputRequest`, decision QD1) and its abstract-type model in
   `formal/trusted/Rmcp/TypesExternal.lean`, all 41 start points translate, every target has a
   real body, no `sorry`, and `lake build --wfail Defs Proofs Specs Rmcp RmcpExternal` exits 0.
   The `Deref` (`ok self.task`) and `DerefMut` (the pair with the back function `fun dt => { self
   with task := dt }`) of `TaskStatusNotificationParams` translate unmodified.

## Issue 1 (Aeneas): a closure over `&mut T` used as `FnOnce(&mut T) -> bool` (hunk T1)

**Effect here.** `ServerResult::strip_result_type_for_legacy_peer` (MH36, `model.rs` line 5082 at
`7caec76`) ends with `result_type.take_if(|result_type| result_type.is_complete())`, where
`Option::take_if<P: FnOnce(&mut T) -> bool>`. Aeneas translates the closure's `call_once` with
the mutable borrow as an extra output, `closure → ResultType → Result (Bool × ResultType)`, but
places it in an instance of `core.ops.function.FnOnce closure ResultType Bool`, whose `call_once`
has type `closure → ResultType → Result Bool`, so the generated `Funs.lean` does not build; the
external `take_if` that the template declares takes that instance
(`FnOnce P T Bool → Option T → P → Result (Option T × Option T)`), so no model of `take_if` can see
the closure's write-back. Hunk T1 replaces the call by `if result_type.as_ref().is_some_and(
|result_type| result_type.is_complete()) { result_type.take(); }`: `take_if` is `if
self.as_mut().is_some_and(predicate) { self.take() } else { None }` (`core/src/option.rs` lines
1934–1939 of `nightly-2026-11-25`), the predicate `ResultType::is_complete` takes `&self` and
changes nothing, and the returned option is discarded; the closure over a shared borrow
translates (as in `fill_missing_cache_hints`, MH37).

<!-- repro: id=modelrest-1 patch=21 hunk=T1 crate=repro edition=2024 check=manual
     expect='Result \(Bool × Std\.U32\)' expect='FnOnce strip\.closure Std\.U32 Bool' -->
**Reproducer** (whole-crate translation):

```rust
pub fn strip(o: &mut Option<u32>) {
    o.take_if(|x| *x == 0);
}
```

Charon and Aeneas exit 0; the generated closure `call_once` returns `Result (Bool × Std.U32)`
inside an instance of `FnOnce … Std.U32 Bool`, which Lean rejects (type mismatch), and
`core.option.Option.take_if` is a template axiom whose instance argument cannot return the
closure's write-back.

Retirement: since the symptom is generated Lean text (`check=manual`), T1 can go when
`modelrest-1` is MANUAL with a buildable closure instance (checked by hand) and `Option::take_if`
gets a model; then delete the patch, and MH36 becomes `ORIGINAL`.

**Draft issue (Aeneas).** *Title:* closure with a `&mut` parameter used through `FnOnce(&mut T)
-> R` gets an ill-typed trait instance. *Body:* the reproducer above; expected: either the
`FnOnce` instance of the closure carries the back value of the borrowed argument (e.g. output `R ×
T`, with the std `take_if`/`map_or`/`is_some_and` models over it), or the closure body is used at
its call site; actual: `call_once : closure → T → Result (R × T)` placed in a `FnOnce closure T R`
instance, a Lean type error. Versions as above.

## Issue 2 (Aeneas): dynamic trait types in a struct field (`Extensions`)

**Effect here.** `Extensions` (`model/extension.rs` lines 43–47) is `struct Extensions { map:
Option<Box<AnyMap>> }` with `AnyMap = HashMap<TypeId, Box<dyn AnyClone + Send + Sync>,
BuildHasherDefault<IdHasher>>` (line 14). Every request and notification envelope (`Request`,
`RequestOptionalParam`, `RequestNoParam`, `Notification`, `NotificationNoParam`, `CustomRequest`,
`CustomNotification`) has a field `extensions: Extensions`, so translating the enums
`ClientRequest`, `ServerNotification` and `ClientNotification` reaches it. Aeneas reports
"Dynamic trait types are not supported yet" and aborts (exit 2). This is the limitation already
met by `InputRequest` (decision QD1, Charon `opaque` on the type) and by patch 05 (hunk H1,
`Arc<dyn Resolve>`). Workaround (no hunk): the type `Extensions` is opaque in the Charon settings
and modelled as an abstract type (human decision MHD2); no target reads, compares, clones or builds
an `Extensions` (MH32 borrows the envelope and reads its `method`, MH38 and MH39 move it). Stated
exception: drop glue is not modelled (dropping an envelope runs the destructors of the trait
objects in its `Extensions`; no target drops one).

<!-- repro: id=modelrest-2 patch=none crate=repro edition=2024
     note="worked around by the Charon opaque entry rmcp::model::extension::Extensions (human decision MHD2), not by a hunk"
     expect="Dynamic trait types are not supported yet" -->
**Reproducer** (whole-crate translation):

```rust
use std::any::Any;

pub struct Extensions {
    pub map: Option<Box<dyn Any>>,
}

pub enum Message {
    Ping(Extensions),
    Custom(String, Extensions),
}

pub fn method(m: &Message) -> &str {
    match m {
        Message::Ping(_) => "ping",
        Message::Custom(s, _) => s,
    }
}
```

Aeneas: "Dynamic trait types are not supported yet" on `Extensions`.

**Draft issue (Aeneas).** Known limitation (trait objects); not filed separately. A translation
that kept a field of `dyn` type abstract (as an opaque type) when no reached function inspects it
would let such envelopes translate without a Charon `opaque` entry.

## Measured, no hunk needed

- `ClientResult::empty` (MH33) needs no hunk, but the enum `ClientResult` carries
  `CreateMessageResult`, whose field `model` hunk R1 of patch 18 renames in Lean (`sampling-5`);
  the unmodified-source run of the linkage check differs exactly in that `Types.lean` block, so
  MH33 has linkage `patch-18` (as RP26, RP27 with patch 17, RPD4).

- `ElicitRequestParams::try_from` (MH06): the or-pattern `Form { .. } | LegacyForm { .. }`
  translates into two arms with the same body.
- `ServerResult::fill_missing_cache_hints` (MH37): the tuple of a shared and two mutable borrows
  bound by one `match`, the `is_some_and` closure over `&ResultType` and the two `get_or_insert`
  translate; only the model of `get_or_insert` is new.
- `ClientRequest::method` (MH32): the 21 `ConstString::as_str` defaults and `String::as_str` of
  `CustomRequest` translate (with `Extensions` opaque); the literal `"initialize"` of
  `InitializeResultMethod` adds a pinned line to `formal/trusted/translation-pins.txt`.
- The `Default` impls that `paginated_result!` generates for `ListToolsResult` and
  `ListSkillsResult` (MH10, MH23) and the hand-written `Default` of `GetPromptResult` (MH14)
  translate.
