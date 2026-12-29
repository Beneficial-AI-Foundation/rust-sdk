# The claims for a VeriLib certificate

VeriLib certifies the theorems in `Challenge.lean` and the files that it imports,
`Challenge/<Category>/<Topic>.lean`. Each claim is a statement that is proved in this project, under the
same name:

```lean
/-- What is guaranteed, in plain words, with its conditions and what is not covered. -/
theorem Theorems.mcp_headers.isBareHeaderValue_encode_header_value (value : Str) … := sorry
```

VeriLib checks that the proved theorem has the same statement and that its proof is complete. `:= sorry`
only marks where the proof goes. These files are in no Lake library, so `lake build` never reads them.

## What holds for every claim

The text above a claim is shown with the certificate. It does not repeat this:

- The proofs are about a translation of the Rust code to Lean by Charon and Aeneas, for one
  configuration (64-bit Linux on x86, a fixed set of features, overflow checks on).
- What other libraries do is described by hand-written models. Some values are left open on purpose, such
  as HMAC-SHA256, SHA-256, the clock and what the `url` library answers.
- Running out of memory is not covered, and neither are texts with 2^61 bytes or more where a hash is made.

What has to be trusted is listed in [`../docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md). For functions
that Aeneas cannot translate as written, the translation is made from a copy with small changes
([`../trusted/patches/README.md`](../trusted/patches/README.md)); each text says whether this is so.

## Changing a claim

- Copy the statement from its file in `specs/Specs/` or `proofs/Proofs/Internal/`, without changes. Import
  only `Rmcp.Funs`, `Defs…` and `Proofs.Defs…`: the other modules declare the same names. The file has to
  be imported in `Challenge.lean`.
- `scripts/lean-guard.sh sources` fails when the statement of a claim and that of its theorem differ. Then
  copy the new statement and read the text above it again. The guard compares words, so it does not see:
  - that a definition behind the statement has changed: read the text above the claim again then too;
  - that the claim no longer compiles, for example because a definition has moved. To try it, after
    `lake build`, in `formal/`: `lake env lean SPEC/Challenge/Correctness/Headers.lean` (its only message is
    about the missing proof);
  - that a statement with a `match` differs although the words agree. Lean makes a helper definition for a
    `match`, and in the project's file it can reuse the helper of an earlier theorem, which has another name.
    This happens with `Theorems.skill.SkillResource.verify_from_bytes`, so it cannot be a claim as it stands.
    Only a comparison of the two statements in Lean shows it.
- VeriLib allows only letters, digits and `_` in these file names, so the category *Privacy & Security* is
  the folder `Privacy_and_Security`.
