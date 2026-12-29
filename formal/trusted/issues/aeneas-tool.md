# Translation blockers of the `tool.rs` Tool builders (L01–L18)

Status: **worked around** by translation patch 11 (`formal/trusted/patches/11-tool.patch`,
human decision LD1, 2026-11-30). **No upstream issue filed** as of
2026-11-30; the draft below is not filed. Measured 2026-11-30 with Aeneas
`nightly-2026.11.28-b434e6e` (the pin until 2026-12-11), Charon 0.1.329, Rust `nightly-2026-11-25`,
Lean `v4.36.0`. The crate measurement translates the copy of upstream `7caec76` with patches 01–10
(`scripts/apply-patches.sh`) and the 18 start points L01–L18, with the options of
`scripts/aeneas-translate.sh`. The standalone reproducer is a one-file crate (`[package] name =
"mini"`, `edition = "2021"`, dependencies `serde = "1"` and `serde_json = "1"` (1.0.154), an
empty `[workspace]`), translated with the bundle's
`charon cargo --preset=aeneas --dest-file mini.llbc --opaque serde_json --opaque serde_core --exclude serde -- --config profile.dev.overflow-checks=true`
and `aeneas -backend lean -dest out mini.llbc` (`RUSTUP_TOOLCHAIN=nightly-2026-11-25`; on macOS
`DYLD_FALLBACK_LIBRARY_PATH=/usr/lib`), as `scripts/aeneas-issues.sh` runs it; the scratch
directory that held it is not kept. It was run on 2026-11-30 with the result stated.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `tool-1` STILL PRESENT, the same verdict, with the same
Charon and Aeneas exit codes, as in a run with `nightly-2026.12.08-0a8562f` the same day. The
workaround is still needed.

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `tool-1` STILL PRESENT, the same verdict as with
`nightly-2026.11.28-b434e6e`. The workaround is still needed.

Measurement (2026-11-30). With the unmodified `tool.rs`, Charon translates every target (exit 0);
Aeneas aborts on L18 `Tool::schema_as_json_value` (below, exit 2). With L18 removed from
`start_from`, L01–L17 translate with real bodies and `lake build Rmcp` needs no new external for
them (`Option::unwrap_or`, `Default for Option` and the `Into` instances come from the Aeneas
library or the caller). With patch 11, L18 translates too and calls three external functions:
`AsRef` of `Arc`, `Clone` of `serde_json::Map<String, Value>` and the opaque
`tool::prim::object_value`.

## Issue 1 (Aeneas): building `Value::Object` of the opaque crate `serde_json`

This is Issue 4 of [`aeneas-meta.md`](aeneas-meta.md) (`meta-4`, `Value::String`) for another
variant of the same enum; a fix of one is expected to fix both, and the reproducer below is kept so
that hunk L1 of patch 11 has a reproducer of its own constructor.

**Effect here.** `Tool::schema_as_json_value` (L18, `tool.rs` lines 256–258 upstream) returns
`Value::Object(self.input_schema.as_ref().clone())`; with `serde_json` opaque (signatures only)
Aeneas aborts with `Fatal error: exception Invalid_argument("Can't get the list of fields of this
adt: … serde_json::value::Value …")`, exit 2, and `scripts/aeneas-translate.sh` stops. Worked
around by the opaque wrapper `prim::object_value` (hunk L1) and, in the Lean models, by the
hand-written mirror of `Value` (`formal/trusted/Rmcp/TypesExternal.lean`, decision YD1).

<!-- repro: id=tool-1 patch=11 hunk=L1 crate=mini edition=2021 deps=serde=1,serde_json=1.0.154
     cargo="--config profile.dev.overflow-checks=true"
     charon="--opaque serde_json --opaque serde_core --exclude serde"
     expect="Can't get the list of fields of this adt" -->
**Reproducer** (with `--opaque serde_json --opaque serde_core --exclude serde`):

```rust
pub fn object_value(map: serde_json::Map<String, serde_json::Value>) -> serde_json::Value {
    serde_json::Value::Object(map)
}
```

Result: Charon exit 0; Aeneas `Fatal error: exception Invalid_argument("Can't get the list of
fields of this adt: … serde_json::value::Value …")` raised at
`Charon__TypesUtils.type_decl_get_fields`, exit 2.

**Draft issue text** (to be filed together with `meta-4`, or as a comment on it).

> *Fatal "Can't get the list of fields of this adt" when constructing a variant of an opaque
> enum*
>
> With Aeneas `nightly-2026.11.28-b434e6e` and Charon 0.1.329, constructing a variant of an enum
> of a crate marked `--opaque` (here `serde_json::Value::Object(map)` and
> `serde_json::Value::String(s)`) makes Aeneas abort with an uncaught
> `Invalid_argument("Can't get the list of fields of this adt: …")` from
> `TypesUtils.type_decl_get_fields`. Minimal crate: the function above, with
> `charon cargo --preset=aeneas --opaque serde_json --opaque serde_core --exclude serde`, then
> `aeneas -backend lean`. Expected: a call of the constructor of the external type (whose
> definition the user provides in `TypesExternal.lean`), or a clean error message naming the
> function.
