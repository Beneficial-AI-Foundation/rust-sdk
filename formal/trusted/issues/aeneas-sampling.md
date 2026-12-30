# Translation blockers of the `model.rs` sampling API (O01–O45)

Status: **worked around** by translation patch 18 (`formal/trusted/patches/18-sampling.patch`,
adopted by human decision OD1, 2026-12-03). **No upstream issue filed** as of 2026-12-03; the drafts
below are not filed. Measured 2026-12-03 with Aeneas `nightly-2026.11.28-b434e6e` (the pin until
2026-12-11), Charon 0.1.329, Rust `nightly-2026-11-25`, Lean `v4.36.0`. The crate measurement
translates the copy of upstream `7caec76` with patches 01–17 (`scripts/apply-patches.sh`) and the 42
start points (45 targets O01–O45), with the options of `scripts/aeneas-translate.sh`. The standalone
reproducers are one-file crates (`[package] name = "repro"`, `edition = "2024"`, an empty
`[workspace]`; no dependency), translated as `scripts/aeneas-issues.sh` runs them (`charon cargo
--preset=aeneas --dest-file <id>.llbc`, then `aeneas -backend lean -dest out <id>.llbc`,
`RUSTUP_TOOLCHAIN=nightly-2026-11-25`; on macOS `DYLD_FALLBACK_LIBRARY_PATH=/usr/lib`); each was run
on 2026-12-03 with the result stated.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `sampling-1`, `sampling-2`, `sampling-3`, `sampling-4` and
`sampling-5` STILL PRESENT, the same verdict, with the same Charon and Aeneas exit codes, as in a
run with `nightly-2026.12.08-0a8562f` the same day. The workaround is still needed. The hunk of the
patch that no reproducer names, R3, was re-measured on 2026-12-29 with this toolchain by
re-translating without it (record only, human decision of 2026-12-29): the translation succeeds, but
`!=` adds five `ne` externals (four on 2026-12-12; the fifth is that of `String` against `&str`) and
the `lake build` fails (7 errors; 5 on 2026-12-12), so R3 is kept; no retirement candidate
(`../evidence/README.md`, "Hunk-deletion trials of 2026-12-29 (step 8, Aeneas
nightly-2026.12.24-e70d34e)").

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `sampling-1`, `sampling-2`, `sampling-3`, `sampling-4`,
`sampling-5` STILL PRESENT, the same verdict as with `nightly-2026.11.28-b434e6e`. The workaround is
still needed. The hunks of the patch that no reproducer names were re-measured on 2026-12-12 with
the same toolchain by re-translating without each (human decision AU7; record only, human decision
AU10): R3 translates without it, but `!=` adds four `ne` externals (`bool`, `char`, `Arc<T>`,
`String` against `str`) and the `lake build` fails (5 errors), so it is kept; no retirement
candidate (`../evidence/README.md`, "Hunk-deletion trials of 2026-12-12 (AU7)").

Measurement (2026-12-03). With the unmodified `model.rs` and the 42 start points (45 targets
O01–O45), Charon exits 0 and Aeneas reports "Continue to outer loops are not supported yet" on
`CreateMessageRequestParams::validate` (Issue 2), "Breaks to outer loops are not supported yet" on
its private `validate_tool_use_result_balance` (Issue 2), "Nested borrows are not supported yet" on
the second `any` closure of `validate` (its argument is `&&SamplingMessageContentBlock`; Issue 3),
then stops with the fatal `Failure("ty_regions shouldn't be called on erased or body regions")`
from `SamplingContent::iter` (Issue 1), exit 2; no file is written. Without O05 and O34 (and with
the generic impl patterns spelled `SamplingContent<T>`) Aeneas exits 0, but `lake build Rmcp`
fails on the type `CreateMessageResult` and on `CreateMessageResult::{new, with_model}` (Issue 4).
With patch 18 (hunks E1, V1, V2, R1–R3) Charon and Aeneas exit 0, the 45 targets and the private
helper have real bodies, no `sorry` is generated, and the template declares three new externals
(`Vec::retain` and the two `prim` wrappers), with models in the section "`model.rs` sampling API"
of `formal/trusted/Rmcp/FunsExternal.lean`; `lake build --wfail Defs Proofs Specs Rmcp
RmcpExternal` exits 0.

## Issue 1 (Aeneas): fatal error on `vec![x]` of a reference (hunk E1)

**Effect here.** O05 `SamplingContent::iter` (`model.rs` lines 2965–2972 at `7caec76`) builds a
`Vec<&T>` with `vec![item]` (`item: &T`) in its `Single` arm. Aeneas stops the whole run with the
fatal exception below (from `TypesUtils.ty_regions`, reached through a `GlobalPlaceProjection` while
evaluating an assignment); no file is written. With `Vec::new()` and `push` in that arm (hunk E1),
the function translates; the `Multiple` arm (`items.iter().collect()`) is unchanged.

<!-- repro: id=sampling-1 patch=18 hunk=E1 crate=repro edition=2024
     expect="ty_regions shouldn't be called on erased or body regions" -->
**Reproducer** (whole-crate translation):

```rust
pub enum Content<T> {
    Single(T),
    Multiple(Vec<T>),
}

impl<T> Content<T> {
    pub fn refs(&self) -> Vec<&T> {
        match self {
            Content::Single(item) => vec![item],
            Content::Multiple(items) => items.iter().collect(),
        }
    }
}
```

Result: Charon exit 0, Aeneas exit 2: `Fatal error: exception Failure("ty_regions shouldn't be
called on erased or body regions")`.

**Draft upstream text.** "Translating `vec![x]` where `x: &T` (a `Box<[&T; 1]>` turned into a
`Vec<&T>`) makes Aeneas abort with `Failure("ty_regions shouldn't be called on erased or body
regions")` instead of reporting an error for the function. Expected: either a translation of
`vec![x]` as a one-element vector, or a per-function error that lets the rest of the crate
translate."

**Retire when:** this reproducer is FIXED; then hunk E1 can go back to `vec![item]`.

## Issue 2 (Aeneas): `return` inside an inner loop (hunks V1, V2)

**Effect here.** `CreateMessageRequestParams::validate` returns from inside the loop over a
message's content, which is inside the loop over the messages ("Continue to outer loops are not
supported yet"); `validate_tool_use_result_balance` does the same in two inner loops ("Breaks to
outer loops are not supported yet"). Hunk V1 moves the body of the outer loop of `validate` into
the private `validate_message(msg)`, and the outer loop into `validate_messages(messages: &[_])`;
hunk V2 moves the two inner loops into `push_tool_use_ids` and `take_tool_result_ids` and the outer
loop into `collect_pending(messages: &[_], pending: &mut Vec<String>)`. Measured alternatives
(crate form): the outer loop left in `validate` over `&self.messages` with the helper inside it
gives "Found a case of unsupported nested borrows" (`validate`) and "Could not match the contexts"
(the balance check); index-based `while` loops over `self.messages` give "Internal error, please
file an issue" on both. No standalone reproducer of these two alternatives: the same loops over a
`Vec` field of `&self` with simpler element types translate (they appear with the
`SamplingContent::iter` loops of the helpers).

<!-- repro: id=sampling-2 patch=18 hunk=V1 crate=repro edition=2024
     expect="Continue to outer loops are not supported yet" -->
**Reproducer** (whole-crate translation; the shape of `validate`):

```rust
#[derive(PartialEq)]
pub enum Role {
    User,
    Assistant,
}

pub enum Block {
    Text(String),
    ToolUse(String),
}

pub struct Message {
    pub role: Role,
    pub content: Vec<Block>,
}

pub fn validate(messages: &[Message]) -> Result<(), String> {
    for msg in messages {
        for content in msg.content.iter() {
            match content {
                Block::ToolUse(_) if !(msg.role == Role::Assistant) => {
                    return Err(String::new());
                }
                _ => {}
            }
        }
        if msg.content.is_empty() {
            return Err(String::new());
        }
    }
    Ok(())
}
```

Result: Charon exit 0, Aeneas exit 1: "Continue to outer loops are not supported yet", "Ignoring
the body of 'repro::validate' because of previous error".

<!-- repro: id=sampling-3 patch=18 hunk=V2 crate=repro edition=2024
     expect="Returns inside of nested loops are not supported yet" -->
**Reproducer** (whole-crate translation; the shape of `validate_tool_use_result_balance`; the
standalone form reports the same limitation with another message than the crate, "Breaks to outer
loops are not supported yet"):

```rust
pub enum Block {
    ToolUse(String),
    ToolResult(String),
}

pub struct Message {
    pub user: bool,
    pub content: Vec<Block>,
}

pub fn balance(messages: &[Message]) -> Result<(), String> {
    let mut pending: Vec<String> = Vec::new();
    for msg in messages {
        if !msg.user {
            for content in msg.content.iter() {
                if let Block::ToolUse(id) = content {
                    pending.push(id.clone());
                }
            }
        } else {
            for content in msg.content.iter() {
                if let Block::ToolResult(id) = content {
                    if !pending.contains(id) {
                        return Err(id.clone());
                    }
                }
            }
        }
    }
    Ok(())
}
```

Result: Charon exit 0, Aeneas exit 1: "Returns inside of nested loops are not supported yet",
"Ignoring the body of 'repro::balance' because of previous error".

**Draft upstream text.** "A `return` (or `?`) inside a loop nested in another loop is rejected
('Continue to outer loops are not supported yet', 'Breaks to outer loops are not supported yet',
'Returns inside of nested loops are not supported yet'). Expected: nested loops with an early
return translate, e.g. by extracting the inner loop as its own recursive function that returns a
`ControlFlow`."

**Retire when:** both reproducers are FIXED and the loops over `&self.messages` translate in the
crate form (re-translate without V1/V2 to check); then V1 and V2 can go back to the upstream loops
(the parts of V1/V2 for Issue 3, the `!(a == b)` and the `format!` stay).

## Issue 3 (Aeneas): closures over `&&T` (hunk V1)

**Effect here.** `validate` collects `msg.content.iter()` into
`contents: Vec<&SamplingMessageContentBlock>`
and calls `contents.iter().any(|c| matches!(c, ..))` twice; the closures take
`&&SamplingMessageContentBlock`, and Aeneas reports "Nested borrows are not supported yet" on the
second one. Hunk V1 calls `any` on `msg.content.iter()` directly (closures over
`&SamplingMessageContentBlock`), which translates and reaches the reviewed default-method model of
`Iterator::any`.

<!-- repro: id=sampling-4 patch=18 hunk=V1 crate=repro edition=2024
     expect="Nested borrows are not supported yet" -->
**Reproducer** (whole-crate translation):

```rust
pub enum Block {
    Text(String),
    Result(String),
}

pub fn mixed(items: &[Block]) -> bool {
    let refs: Vec<&Block> = items.iter().collect();
    refs.iter().any(|c| matches!(c, Block::Result(_)))
        && refs.iter().any(|c| !matches!(c, Block::Result(_)))
}
```

Result: Charon exit 0, Aeneas exit 1: "Nested borrows are not supported yet", "Could not translate
the body of function 'repro::mixed::{impl core::ops::function::FnMut<(&'_1 &'_2 repro::Block,),
bool> ...}::call_mut because of previous error".

**Draft upstream text.** "A closure whose argument is a shared reference to a shared reference to a
non-`Copy` enum (`Vec<&T>::iter().any(|c| matches!(c, ..))`) is rejected with 'Nested borrows are
not supported yet'. Shared borrows of shared borrows carry no backward function; expected: they
translate as values."

**Retire when:** this reproducer is FIXED; then the `any` calls of V1 can go back to the collected
`Vec<&_>`.

## Issue 4 (Aeneas, generated Lean): a field or parameter named like a namespace root (hunks R1, R2)

**Effect here.** `CreateMessageResult` has a field `model: String` followed by `message:
SamplingMessage`. Aeneas prints `structure model.CreateMessageResult where model : String ...
message : model.SamplingMessage`, and Lean reads `model.SamplingMessage` in the type of the later
field as a projection of the earlier field `model` ("Invalid field `SamplingMessage`: The
environment does not contain `String.SamplingMessage`"). Likewise the parameter `model: String` of
`CreateMessageResult::new` and `model: impl Into<String>` of `with_model` shadow the namespace in
the result type `model.CreateMessageResult`. Hunk R1 gives the field the Lean name `model_id`
(`#[aeneas::rename("model_id")]`, with `#![feature(register_tool)]` and
`#![register_tool(aeneas)]` in `lib.rs`, since the Charon driver registers no tool for the
crate: `#[charon::rename]` fails with E0433 and there is no `cfg(charon)`); hunk R2 renames the two
parameters `model_id`. The Rust field name, the serde name (`model`), the `Debug` output and the
public API are unchanged.

<!-- repro: id=sampling-5 patch=18 hunk=R1,R2 crate=repro edition=2024 check=manual
     expect="  model : String\n  message : model\.Message"
     expect="\(message : model\.Message\) \(model : String\) : Result model\.Result1" -->
**Reproducer** (whole-crate translation; the symptom is generated text, so a run where the
patterns no longer match is MANUAL: build the output with Lean):

```rust
pub mod model {
    pub struct Message {
        pub text: String,
    }

    pub struct Result1 {
        pub model: String,
        pub message: Message,
    }

    impl Result1 {
        pub fn new(message: Message, model: String) -> Self {
            Self { model, message }
        }
    }
}
```

Result: Charon exit 0, Aeneas exit 0; the generated Lean contains `structure model.Result1 where`,
`model : String`, `message : model.Message` and `def model.Result1.new (message : model.Message)
(model : String) : Result model.Result1`, which Lean rejects.

**Draft upstream text.** "Field and parameter names that equal the first segment of a generated
namespace (here `model`, the Rust module) capture later references to that namespace in the
generated Lean (`structure model.S where model : String; m : model.T`). Expected: Aeneas qualifies
such references (`_root_.<ns>.model.T`) or renames the clashing binder, as it does for Lean
keywords (`«meta»`)."

**Retire when:** this reproducer gives Lean-buildable output (MANUAL check); then R1 (with the two
`lib.rs` lines) and R2 can go.

## Not an Aeneas issue: `!=` adds `ne` to every `PartialEq` instance (hunks V1, V2, R3)

As in patch 16 (hunk S2; `aeneas-subscriptions.md`, same heading) and patch 06 (hunk H9, decision
AD3): with `msg.role != Role::Assistant`, `msg.role != Role::User`, `id != &tr.tool_use_id` and
`self.message.role != Role::Assistant`, Aeneas adds `ne` to the translated `PartialEq` instances,
and the template declares four more externals (`ne` of `bool`, `char`, `Arc<T>`, `String` against
`str`; measured 2026-12-03) that `lake build Rmcp` then misses ("failed to set reducibility status,
`CoreCmpPartialEqChar` is not a definition", "Invalid field `ne`"). The hunks write `!(a == b)` with
`#[allow(clippy::nonminimal_bool)]`. No reproducer: the symptom is the interaction with this
repository's models and linkage check.
