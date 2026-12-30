# The claims for a VeriLib certificate

VeriLib certifies the theorems in `Challenge.lean` and the files that it imports,
`Challenge/<Category>/<Topic>.lean`. Each claim is a statement that is proved in this project, under the
same name:

```lean
/-- What is guaranteed, in plain words, with its conditions and what is not covered. -/
theorem Theorems.mcp_headers.isBareHeaderValue_encode_header_value (value : Str) … := sorry
```

VeriLib is to check that the proved theorem has the same statement and that its proof is complete.
`:= sorry` only marks where the proof goes. These files are in no Lake library, so `lake build` never
reads them.

## What holds for every claim

The text above a claim is shown with the certificate. Its last sentence points here, because it does not
repeat the following:

- The proofs are about a translation of the Rust code to Lean by Charon and Aeneas, for one
  configuration: 64-bit Linux on x86, a fixed set of features, overflow checks and debug assertions on.
- What other libraries do is described by hand-written models. Some values are left open on purpose, such
  as HMAC-SHA256, SHA-256, the clock and what the `url` library answers. The functions of the `url`
  library are assumed to return and not to panic.
- The clock is one value that is read once: no claim says anything about two calls that read the clock.
- Logging is not modelled.
- Not covered: running out of memory; an input of SHA-256 of 2^61 bytes or more; and for HMAC-SHA256 a
  transcript of 2^61 − 64 bytes or more or a key of 2^61 bytes or more.
- Each text says whether the claim is about the SDK's own code or about a copy with changes
  ([`../trusted/patches/README.md`](../trusted/patches/README.md)). Most changes are small and work
  around something that Aeneas cannot translate. Patch 01, in the copy of the request state code, is a
  refactor.

What has to be trusted is listed in full in [`../docs/TRUSTED_BASE.md`](../docs/TRUSTED_BASE.md).

## Changing a claim

A claim or its description changes only with the spec owner's sign-off.

- **The statement** is copied from its file in `specs/Specs/` or `proofs/Proofs/Internal/`, without
  changes, under the full name of the theorem (with its namespace, without `_root_`).
- **The file** has a fixed form: imports of `Rmcp.Funs`, `Defs…` and `Proofs.Defs…` only (the other modules
  declare the same names), `set_option autoImplicit false`, then only `open` lines and claims, each
  directly after its description. It needs the `open`s that the theorem has where it is restated, those of
  an `open … in` and of its `namespace` included. `Challenge.lean` imports every claim file.
- **`scripts/lean-guard.sh sources`** checks this form and compares the text of a claim with that of the
  one theorem of this name in the files that the libraries build. Comments and line breaks do not count.
- **`scripts/lean-guard.sh claims`**, after `lake build`, compiles the files and compares each claim with
  the proved theorem in Lean: the same type, up to the names and kinds of bound variables, and accepted
  by the kernel. It sees what a comparison of texts cannot, for example an `open` that gives a name another
  meaning. CI runs both.
- **When one of them fails** because a statement has changed, the claim needs a new sign-off, like the
  statement itself. Do not only copy the new statement.
- **Neither sees** that a definition behind a statement has changed. Read the text above the claim again
  then too.

A statement with a `match` can differ although the words agree. Lean makes a helper definition for a
`match` and names it after the theorem, but reuses one that an earlier theorem of the file has made. So
such a claim has to stand after the claim whose helper it reuses, in the same file:
`Theorems.skill.SkillResource.verify_from_bytes`, for example, after
`Theorems.skill.SkillResource.verify`. `scripts/lean-guard.sh claims` fails otherwise.

VeriLib allows only letters, digits and `_` in these file names, so the category *Privacy & Security* is
the folder `Privacy_and_Security`.
