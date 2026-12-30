# Translation blockers of the `model.rs` tool-call API (D01–D11)

Status: **worked around** by translation patch 19 (`formal/trusted/patches/19-toolcall.patch`,
adopted by human decision DD1, 2026-12-04). **No upstream issue filed** as of
2026-12-04; the drafts below are not filed. Measured 2026-12-04 with Aeneas
`nightly-2026.11.28-b434e6e` (the pin until 2026-12-11), Charon 0.1.329, Rust `nightly-2026-11-25`,
Lean `v4.36.0`. The crate measurement translates the copy of upstream `7caec76` with patches 01–18
(`scripts/apply-patches.sh`) and the 11 start points of D01–D11, with the options of
`scripts/aeneas-translate.sh`. The standalone reproducers are one-file crates, translated as
`scripts/aeneas-issues.sh` runs them (`charon cargo --preset=aeneas --dest-file <id>.llbc`, then
`aeneas -backend lean -dest out <id>.llbc`, `RUSTUP_TOOLCHAIN=nightly-2026-11-25`; on macOS
`DYLD_FALLBACK_LIBRARY_PATH=/usr/lib`); each was run on 2026-12-04 with the result stated.

**Still present with `nightly-2026.12.24-e70d34e`** (`scripts/aeneas-issues.sh`, run 2026-12-29 for
the Aeneas upgrade of 2026-12-29, human decisions AU11–AU14; Charon 0.1.343, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `toolcall-1`, `toolcall-2` and `toolcall-3` STILL PRESENT,
the same verdict, with the same Charon and Aeneas exit codes, as in a run with
`nightly-2026.12.08-0a8562f` the same day. The workaround is still needed. The hunk of the patch
that no reproducer names, H1, was re-measured on 2026-12-29 with this toolchain by re-translating
without it (record only, human decision of 2026-12-29): as on 2026-12-12, the translation succeeds,
but the template gains the blanket `ToString` and `Display for serde_json::Value` and the `lake
build` fails (4 errors), so H1 is kept; no retirement candidate (`../evidence/README.md`,
"Hunk-deletion trials of 2026-12-29 (step 8, Aeneas nightly-2026.12.24-e70d34e)").

**Still present with `nightly-2026.12.08-0a8562f`** (`scripts/aeneas-issues.sh`, run 2026-12-11 for
the Aeneas upgrade of 2026-12-11, human decisions AU5–AU8; Charon 0.1.338, Rust
`nightly-2026-11-25`, Lean `v4.36.0`): `toolcall-1`, `toolcall-2`, `toolcall-3` STILL PRESENT, the
same verdict as with `nightly-2026.11.28-b434e6e`. The workaround is still needed. The hunks of the
patch that no reproducer names were re-measured on 2026-12-12 with the same toolchain by
re-translating without each (human decision AU7; record only, human decision AU10): H1 translates
without it, but the template gains the blanket `ToString` and `Display for serde_json::Value` and
the `lake build` fails (4 errors), so it is kept; no retirement candidate (`../evidence/README.md`,
"Hunk-deletion trials of 2026-12-12 (AU7)").

Measurement (2026-12-04). With the unmodified `model.rs` and the 11 start points, Charon exits 0
and Aeneas reports "Internal error, please file an issue" on `CallToolResult::into_typed` (the
`match` of `model.rs` lines 4375–4386 at `7caec76`; Issue 1), generates its body as `sorry` and
exits 1; the other ten targets have real bodies. `CallToolResult::{structured, structured_error}`
translate, but call `alloc.string.ToString.Blanket.to_string` with the `Display` instance of the
external `serde_json::Value`, which has no exact model (see "Not an Aeneas issue" below). With the
`match` replaced by a `match` on `structured_content` and one on `content.first()` that still
returns the borrowed text (the form of Issue 2), the internal error remains. With early returns
(hunk T1, first part), Aeneas stops with the fatal "Can't get the list of fields of this adt" on
`serde_json::Value::Null` (Issue 3). With patch 19 (hunks H1 and T1) Charon and Aeneas exit 0, the
11 targets have real bodies, no `sorry` is generated, and the template declares four new
externals (`serde_json::from_value`, `serde_json::from_str` and the two `prim` wrappers), with
models in the section "`model.rs` tool-call API" of `formal/trusted/Rmcp/FunsExternal.lean`;
`lake build --wfail Defs Proofs Specs Rmcp RmcpExternal` exits 0.

Starting from the custom `impl Deserialize for CallToolResult` (`model.rs` lines 4177–4225) as a
probe, Charon reports errors (exit 1 of the translate script, "charon reported errors"): its
`Helper` struct derives `Deserialize` with a field `Vec<ContentBlock>`, and the derived
`Deserialize` of the internally tagged enum `ContentBlock` (`model/content.rs` line 255) gives
"Could not compute the value of {impl#522}… ::Error" warnings marked as errors on the
`ContentDeserializer` code of `serde`. Not a target (human decision DD3, 2026-12-04); no reproducer
drafted.

## Issue 1 (Aeneas): `match` on a pair of a moved option and a borrowed `first()` (hunk T1)

**Effect here.** `CallToolResult::into_typed` matches on `(self.structured_content,
&self.content.first())`, returns early from the first arm and binds a `&String` borrowed from the
content in the second; Aeneas reports "Internal error, please file an issue" (`interp/Interp.ml`
line 686) for the span of the inner `if let` and does not translate the body. Hunk T1 replaces
the `match` by `if let Some(value) = self.structured_content { return .. }` followed by `if let
Some(contents) = self.content.first() && let Some(text) = contents.as_text() { return
serde_json::from_str(&text.text); }`, which translates.

<!-- repro: id=toolcall-1 patch=19 hunk=T1 crate=repro edition=2024
     expect="Internal error, please file an issue" -->
**Reproducer** (whole-crate translation):

```rust
pub struct Text {
    pub text: String,
}

pub enum Block {
    Text(Text),
    Image(u8),
}

impl Block {
    pub fn as_text(&self) -> Option<&Text> {
        match self {
            Block::Text(t) => Some(t),
            _ => None,
        }
    }
}

pub struct Res {
    pub structured: Option<String>,
    pub content: Vec<Block>,
}

pub fn decode(s: &str) -> usize {
    s.len()
}

impl Res {
    pub fn into_typed(self) -> usize {
        let raw_text = match (self.structured, &self.content.first()) {
            (Some(value), _) => return value.len(),
            (None, Some(contents)) => {
                if let Some(text) = contents.as_text() {
                    let text = &text.text;
                    Some(text)
                } else {
                    None
                }
            }
            (None, None) => None,
        };
        if let Some(text) = raw_text {
            return decode(text);
        }
        0
    }
}
```

Result: Charon exit 0, Aeneas exit 1: `[Error] Internal error, please file an issue` (source
span of the inner `if let`), and `into_typed` is generated as `sorry`.

**Draft upstream text.** "Translating a function that matches on a tuple of a moved `Option<T>`
and a borrowed `&Option<&U>` (`&v.first()`), returns early from one arm and returns a reference
derived from the borrowed element from another, makes Aeneas report 'Internal error, please file
an issue' (`interp/Interp.ml` line 686) instead of translating it. The same logic written with
early returns (`if let Some(x) = opt { return .. } if let Some(b) = v.first() && let Some(t) =
b.as_text() { return .. }`) translates."

**Retire when:** this reproducer and `toolcall-2` are FIXED; then the first part of hunk T1 can go
back to the upstream `match` (the `Value::Null` part depends on Issue 3).

## Issue 2 (Aeneas): an option of a borrowed text joined from two branches (alternative form)

**Effect here.** The form closest to upstream that splits the pair, `let raw_text = match
self.content.first() { Some(contents) => if let Some(text) = contents.as_text() { Some(&text.text)
} else { None }, None => None }; if let Some(text) = raw_text { return serde_json::from_str(text);
}`, after an early return on `structured_content`, gives the same internal error. Not adopted;
hunk T1 returns from inside the branch instead.

<!-- repro: id=toolcall-2 patch=none crate=repro edition=2024
     note="form not adopted; hunk T1 (first part) retires with toolcall-1"
     expect="Internal error, please file an issue" -->
**Reproducer** (whole-crate translation):

```rust
pub struct Text {
    pub text: String,
}

pub enum Block {
    Text(Text),
    Image(u8),
}

impl Block {
    pub fn as_text(&self) -> Option<&Text> {
        match self {
            Block::Text(t) => Some(t),
            _ => None,
        }
    }
}

pub struct Res {
    pub structured: Option<String>,
    pub content: Vec<Block>,
}

pub fn decode(s: &str) -> usize {
    s.len()
}

impl Res {
    pub fn into_typed(self) -> usize {
        if let Some(value) = self.structured {
            return value.len();
        }
        let raw_text = match self.content.first() {
            Some(contents) => {
                if let Some(text) = contents.as_text() {
                    let text = &text.text;
                    Some(text)
                } else {
                    None
                }
            }
            None => None,
        };
        if let Some(text) = raw_text {
            return decode(text);
        }
        0
    }
}
```

Result: Charon exit 0, Aeneas exit 1: `[Error] Internal error, please file an issue`.

## Issue 3 (Aeneas): building `Value::Null` of the opaque crate `serde_json` (hunk T1)

**Effect here.** `into_typed` ends with `serde_json::from_value(serde_json::Value::Null)`; with
`serde_json` opaque (signatures only) Aeneas aborts with the fatal "Can't get the list of fields of
this adt" (the same failure as Issue 4 of [`aeneas-meta.md`](aeneas-meta.md), `meta-4`, for
`Value::String`, and Issue 1 of [`aeneas-tool.md`](aeneas-tool.md), `tool-1`, for
`Value::Object`), exit 2, no file written. Hunk T1 builds the value in the opaque
`prim::null_value()`, modelled as `ok Value.Null`.

<!-- repro: id=toolcall-3 patch=19 hunk=T1 crate=mini edition=2021 deps=serde=1,serde_json=1.0.154 cargo="--config profile.dev.overflow-checks=true" charon="--opaque serde_json --opaque serde_core --exclude serde" expect="Can't get the list of fields of this adt" -->
**Reproducer** (with `--opaque serde_json --opaque serde_core --exclude serde`):

```rust
pub fn null_value() -> serde_json::Value {
    serde_json::Value::Null
}
```

Result: Charon exit 0, Aeneas exit 2: `Fatal error: exception Invalid_argument("Can't get the list of
fields of this adt: … serde_json::value::Value …")`.

**Draft issue (Aeneas).** As `meta-4`: a fatal "Can't get the list of fields of this adt" when
constructing a variant (here a unit variant) of an enum of an opaque crate; expected a call of
the constructor of the external type or a clean error.

**Retire when:** `toolcall-3` (and `meta-4`) are FIXED and the build of the constructor of the
hand-written mirror of `serde_json::Value` is checked; then `prim::null_value` can go.

## Not an Aeneas issue: `Value::to_string` (hunk H1)

`CallToolResult::{structured, structured_error}` call `value.to_string()`, which Charon translates
as `alloc::string::ToString::to_string` of the blanket impl over `Display`, with the `Display`
instance of `serde_json::Value`. That instance belongs to the opaque crate `serde_json` and writes
through `core::fmt::Formatter`, which the Aeneas library models without the written text (as
`content-1` of [`aeneas-content.md`](aeneas-content.md) for `str`), so a model of the generic
`to_string` cannot be exact. Hunk H1 moves the expression unchanged into the opaque
`prim::value_to_string(&value)`, modelled exactly by the compact JSON text
(`ExtModel.jsonText`). No reproducer: this hunk stays while `serde_json` is opaque, as the serde
wrappers of patches 09 and 17.
