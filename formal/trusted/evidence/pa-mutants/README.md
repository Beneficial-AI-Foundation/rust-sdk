# Mutants of the x-mcp-header annotation checks (PA01–PA10, translation patch 30)

The mutation check of the `pa_*` tests of patch 02 (module `param_header_boundary_tests` of
`transport/common/mcp_headers.rs`), recorded so that it can be re-run exactly. Results and what
they do not show: [`../README.md`](../README.md), "`mcp_headers.rs` x-mcp-header annotation
checks".

- `mutants.py`: the mutants, data only (92: 63 of the translation stage, origin `worker`; 12 of
  translation review round 1, findings T1-1 to T1-3, 3 of round 2, findings T2-1 and T2-2, 6 of
  round 3, findings T3-1 and T3-2 (human decision PAD8), 3 of the translation follow-up review,
  finding TF-1 (human decision PAD10), and 5 of the second translation follow-up review, finding
  TG-1 (human decision PAD11: N-20 to N-22, P-10 and P-11), origin `review`, the reviewers'
  surviving mutants with duplicates merged and the reviewers' ids in the descriptions). Each is an
  exact replacement in the copy with patches 01–30: an id, its origin, the hunk (`N`, `G`, `P`, `C`,
  `H`, `V`, `A` or `O` of patch 30, `prim` for a function that patch 30 adds to the module `prim` of
  patch 07, `none` for code that no hunk rewrites: the root and off-chain checks at the head of
  `validate_param_header_annotations`), the file (`mcp_headers.rs`), the old text (it occurs exactly
  once outside the test modules), the new text, a description and the expected outcome (all
  `killed`).
- `run.py`: applies each mutant alone to a copy of the patched source, runs the cargo test line of
  `formal/CONTRIBUTING.md` filtered to `param_header_boundary_tests`, restores the file and
  compares the outcome with the expected one. The test modules it leaves alone are those whose
  attribute line is `#[cfg(test)]` or `#[cfg(all(test, ...))]` (the PA module is gated by
  `all(test, feature = "client-side-sse")`, the upstream `mod tests` by `all(test, ...)` too). It
  writes only into the scratch directory it is given, which must not exist yet and must not be the
  copy or lie inside it; it refuses to run when a file it would mutate resolves (through a symbolic
  link) outside that directory. Both tests compare directories by device and inode, so a path that
  differs only in case on a case-insensitive volume is caught too. Exit status 0 if and only if
  every mutant has its expected outcome.

From the repository root (the first command builds the patched copy in `<llbc>/work`):

```
RMCP_LLBC_DIR=<new scratch directory> RUSTUP_TOOLCHAIN=nightly-2026-11-25 \
  scripts/aeneas-translate.sh --check-deps
python3 -I -B formal/trusted/evidence/pa-mutants/run.py \
  <that directory>/work <another new scratch directory> --jobs 3
```

Ids given after the directories run only those mutants. Each job copies the source once and builds
its own target directory (about 0.75 GB each).
