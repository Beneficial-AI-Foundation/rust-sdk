# Differential test of translation patch 30

Evidence for the claim of `../../patches/30-mcp-param-headers.patch` that its rewrites of
`crates/rmcp/src/transport/common/mcp_headers.rs` keep the behaviour: three copies of the file run
side by side on generated inputs, and their results must be equal.

- `upstream`: the unmodified file of upstream `7caec76`;
- `orig`: the copy with patches 01–29 (patch 07 rewrites the header-value encoding);
- `patched`: the copy with patches 01–30.

Each copy is cut before its test module and followed by `api.rs.in`, private accessors that
expose the functions under test. The constants of `http_header.rs` that the file uses are copied
from the repository by `make.sh`. The crate depends on `serde_json 1.0.157` with the features of
the translated configuration (`alloc`, `default` and `std`, as `cargo tree -e features` shows for
both; no `arbitrary_precision`), `http 1.6.0` and `base64 0.23.1`, pinned by `Cargo.lock`.

`src/diff.rs` holds four tests with a fixed-seed xorshift generator (schemas of depth up to 4
with the keywords of the off-chain scan, annotation values of every JSON type, tokens and
non-tokens, case variants, a space at either end or alone, the types
`string`/`integer`/`number`/`boolean` and others; keys with a space at either end; requests with
each of the 36 method constants of `model.rs` at `7caec76` and three methods outside them; header
maps built from the standard headers with values dropped or changed), and a fifth test on four
parsed number texts:

| Test | Inputs | Compared |
|---|---|---|
| `annotation_functions_agree` | 200 000 schemas | `validate_param_header_annotations` (each of its seven messages reached), `has_off_chain_annotation` with both flags, `property_annotations` (paths, and the schema and header by address), `param_header_annotations` |
| `value_at_agrees` | 200 000 values and paths | `value_at` (by address) |
| `extract_name_and_primitive_to_string_agree` | 200 000 | `extract_name`, `primitive_to_string` (integers, floats, `-0.0`, `i64::MIN`) |
| `request_header_functions_agree` | 50 000 | `standard_request_headers`, `validate_request_headers` (both untouched by patch 30, but they call PA04, PA08, PA09 and PA10) |
| `parsed_numbers_agree` | `1.50`, `1E2`, `-0`, `18446744073709551616` through `serde_json::from_str` | `primitive_to_string`: `1.5`, `100.0`, `-0.0`, `1.8446744073709552e+19` on each copy |

Run (from the repository root; the two work copies as described in `make.sh`):

```
formal/trusted/evidence/pa-param-headers-diff/make.sh . <work-01-29> <work-01-30> <new dir>
(cd <new dir> && RUSTUP_TOOLCHAIN=nightly-2026-11-25 cargo test --release --offline)
python3 -I formal/trusted/evidence/pa-param-headers-diff/mutants.py <new dir>
```

Recorded run (2026-12-28, after the second translation follow-up review; `mcp_headers.rs` blobs
9882884 upstream, 29b0e77 with patches 01–29 and 2aca670 with patches 01–30, the committed patch 30;
fix round 3 and the fixes after the two follow-up reviews change only test code of patch 02, which
`make.sh` cuts off, so the crate is byte for byte that of fix round 3): the five tests pass (no
difference between the three copies; `--nocapture` counts: `validate` 80 600 `Ok` and 119 400 `Err`,
each of the seven messages at least 298 times, 97 650 schemas with annotations; `value_at` 1 622
values found on a nonempty path; `extract_name` 5 091 names; `validate_request_headers` 34 067
`Ok`); `mutants.py`: the 14 mutants of patch 30 are all killed (exit 0): ten of the translation
stage, three that the reviewers of translation review round 1 proposed (a method added to a pattern
of hunk N, the key trimmed in hunk G, the string trimmed in hunk P) and one of round 2 (the method
`notifications/subscriptions/acknowledged` added to the `uri` pattern of hunk N). Human decision
PAD7 puts the vector `a/b` in place of one vector of the scout's draft (the worker's item 4; wording
PAD9). All vectors, those of the translation stage and those added in translation fix rounds 1 and 2
for review findings T1-1, T1-3, T1-14 and T2-1, were signed off with the translation (PAD12); fix
round 3 and the fixes after the two follow-up reviews change no vector, method or test here. The
runs of the translation stage (2026-12-25, four tests, ten mutants), of fix round 1 (five tests, 13
mutants), of fix rounds 2 and 3 and after the first follow-up review (the same counts as this one)
are replaced by this one.

What it does not show: equality on inputs the generator does not produce (schemas beyond its
depth bound of 4, long strings, non-ASCII keys beyond the few listed); the behaviour of builds
with `serde_json/arbitrary_precision` (rmcp's dev-dependencies enable it; this crate does not);
the stack use of the recursions that patch 30 introduces.
