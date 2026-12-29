# Translation blockers of the `task.rs` Tasks API (Q01–Q16)

Status: **worked around** by translation patch 10 (`formal/trusted/patches/10-task.patch`, human
decision QD2, 2026-11-29). **No upstream issue filed** as of 2026-11-29; the drafts below are not
filed. Measured 2026-11-29 with Aeneas `nightly-2026.11.24-fb44cb4` (the pin then),
Charon 0.1.324, Rust `nightly-2026-09-17`, Lean `v4.36.0`. The crate measurement translates the
copy of upstream `7caec76` with patches 01–09 (`scripts/apply-patches.sh`) with the options of
`scripts/aeneas-translate.sh`. The standalone reproducers are one-file crates (below; no
dependency), translated with the bundle's `charon cargo --preset=aeneas --dest-file repro.llbc`
and `aeneas -backend lean repro.llbc -dest out` (`RUSTUP_TOOLCHAIN=nightly-2026-09-17`, the
bundle directory first on `PATH`); the scratch directories that held them are not kept. Each was
re-run on 2026-11-29 with the result stated.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `task-1` and `task-2` STILL PRESENT, the same verdict, with
the same Charon and Aeneas exit codes, as in a run with `nightly-2026.12.08-0a8562f` the same day.
The workaround is still needed.

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `task-1`, `task-2` STILL PRESENT, the same verdict as with
`nightly-2026.11.28-b434e6e`. The workaround is still needed.

**Still present with `nightly-2026.11.28-b434e6e`** (re-run 2026-11-29 for the Aeneas upgrade,
human decision AU1; Charon 0.1.329, Rust `nightly-2026-11-25`, Lean `v4.36.0`): both reproducers
give the same result: `toStr "status "failed" and a backslash \\ here"` (Issue 1; Aeneas exit 0)
and the name clash of `P.Insts.CoreOpsFunctionFnOnceTupleU32` (Issue 2; Aeneas exit 1). Patch 10
is still needed.

## Issue 1 (Aeneas, Lean backend): `"` inside a string literal is not escaped

**Effect here.** `impl TryFrom<DetailedTaskWire> for DetailedTask` (Q09, `task.rs` lines
218–245 upstream) builds its three error messages from literals that contain `"`, e.g.
`"task with status \"failed\" is missing `error`".to_owned()`. Aeneas translates the closures
without error, but prints the literal as

```lean
  Str.Insts.AllocBorrowToOwnedString.to_owned (toStr
    "task with status "failed" is missing `error`")
```

and `lake build Rmcp` fails with "unexpected identifier; expected ')', ',' or ':'" at the three
closure bodies of `Rmcp/Funs.lean`. Worked around by moving each literal into a function of the
private module `task::prim` (opaque in the translation; the Lean models in
`formal/trusted/Rmcp/FunsExternal.lean` write the literals with Lean escapes); without the
literals, the closures, `Option::ok_or_else` and `?` translate unchanged.

<!-- repro: id=task-1 patch=10 hunk=T1 crate=repro_escape edition=2024 expect='toStr "status "failed"' -->
**Reproducer.**

`Cargo.toml`:

```toml
[package]
name = "repro_escape"
version = "0.1.0"
edition = "2024"

[lib]
path = "src/lib.rs"
```

`src/lib.rs`:

```rust
pub fn msg() -> &'static str {
    "status \"failed\" and a backslash \\ here"
}
```

Result (exit 0 for both tools; `out/Repro.lean`):

```lean
def msg : Result Str := do
  ok (toStr "status "failed" and a backslash \\ here")
```

The backslash is escaped (`\\`), the double quote is not, so the generated file does not parse.

**Draft issue text.**

> *Lean backend: double quotes in string literals are emitted unescaped*
>
> With Aeneas `nightly-2026.11.24-fb44cb4` and Charon 0.1.324 (and still with
> `nightly-2026.11.28-b434e6e` and Charon 0.1.329), a Rust string literal that
> contains `"` is printed into the Lean output without escaping the quote, while `\` is escaped.
> Minimal crate: `pub fn msg() -> &'static str { "status \"failed\" and a backslash \\ here" }`;
> `charon cargo --preset=aeneas` then `aeneas -backend lean` produce
> `ok (toStr "status "failed" and a backslash \\ here")`, which Lean rejects ("unexpected
> identifier"). Expected: `"status \"failed\" and a backslash \\ here"`. Escaping `"` (and
> presumably the other characters Lean's string syntax requires, as for `\`) when printing a
> string constant would fix it.

## Issue 2 (Aeneas): the `FnOnce` instances of two function items get the same name

**Effect here.** The closures of hunk T1 call the `prim` functions (`|| prim::missing_error()`),
which clippy reports as `redundant_closure`; patch 10 therefore allows that lint on `try_from`.
Passing the function items instead (`.ok_or_else(prim::missing_error)`) was measured on
2026-11-29 in the crate (patches 01–10 with that variant): Aeneas names the compiler-provided
`FnOnce` impls of the three items after the trait instance only,
`P.Insts.CoreOpsFunctionFnOnceTupleString.call_once`, reports "Name clash detected" for them and
exits with an error. Patch 09 (hunk M1) recorded a related failure for a method item
(`Value::as_str`, "Unimplemented"). The closures are therefore kept.

<!-- repro: id=task-2 patch=none
     note="alternative form not adopted (function items for the closures of hunk T1 of patch 10);
     retirement of T1 depends on task-1"
     crate=repro_fnitem edition=2024 expect='Name clash detected' -->
**Reproducer** (one-file crate, same commands as Issue 1; re-run on 2026-11-29 with the pinned
bundle: Charon exit 0, Aeneas exit 1).

`Cargo.toml`:

```toml
[package]
name = "repro_fnitem"
version = "0.1.0"
edition = "2024"

[lib]
path = "src/lib.rs"
```

`src/lib.rs`:

```rust
mod prim {
    pub(super) fn a() -> u32 {
        1
    }

    pub(super) fn b() -> u32 {
        2
    }
}

pub fn f(x: Option<u32>, y: Option<u32>) -> Result<u32, u32> {
    let x = x.ok_or_else(prim::a)?;
    let y = y.ok_or_else(prim::b)?;
    Ok(x + y)
}
```

Result (Aeneas; the two long lines wrapped before `::call_once`):

```text
[Error] Name clash detected: the following identifiers are bound to the same name
"P.Insts.CoreOpsFunctionFnOnceTupleU32.call_once" (the generated code will be incorrect):
- repro_fnitem::prim::{impl core::ops::function::FnOnce<(), u32> for repro_fnitem::prim::a}
  ::call_once
- repro_fnitem::prim::{impl core::ops::function::FnOnce<(), u32> for repro_fnitem::prim::b}
  ::call_once
```

followed by the same clash for the instances themselves (`P.Insts.CoreOpsFunctionFnOnceTupleU32`)
and "Error when registering the name".

**Draft issue text.**

> *Name clash for the `FnOnce` instances of function items*
>
> With Aeneas `nightly-2026.11.24-fb44cb4` and Charon 0.1.324 (and still with
> `nightly-2026.11.28-b434e6e` and Charon 0.1.329), passing two function items of the
> same signature where a closure is expected (`x.ok_or_else(prim::a)`, `y.ok_or_else(prim::b)`,
> both `fn() -> u32`) makes Aeneas name both compiler-provided `FnOnce` impls
> `P.Insts.CoreOpsFunctionFnOnceTupleU32` (and their `call_once` likewise), report "Name clash
> detected" and exit 1. Expected: names that include the function item (e.g.
> `prim.a.Insts.CoreOpsFunctionFnOnceTupleU32`), as for closures.
