# Mutants of the enterprise-managed checks (EM01–EM04, translation patch 28)

The mutation check of the `em_*` tests of patch 02 (module `enterprise_boundary_tests` of
`transport/auth/enterprise.rs`), recorded so that it can be re-run exactly. Results and what they
do not show: [`../README.md`](../README.md), "Enterprise-managed checks".

- `mutants.py`: the mutants, data only (70). Each is an exact replacement in the copy with patches
  01–28: an id, its origin (the translation stage; translation review round 1 for `S1-16`; round 2
  for `E1-28`, `E1-29`, `S1-17`, `S1-18`, `R-7` and `R-8`; the follow-up review of the round-2
  fixes, finding T3-f1, for `S1-19`, `S1-20`, `S1-21` and `R-9`), the hunk (`E1` or `S1` of patch
  28, `prim` for a function of the module `prim` that S1 calls, `none` for a line that no hunk
  changes), the file (`enterprise.rs`), the old text (it occurs exactly once outside the
  `#[cfg(test)]` modules), the new text, a description and the expected outcome (`killed`, or
  `equivalent` with the reason).
- `run.py`: applies each mutant alone to a copy of the patched source, runs the cargo test line of
  `formal/CONTRIBUTING.md` as it was at the EM cycle (without the feature `skills-fs` that SCD2
  added later, so that a run reproduces the recorded evidence) filtered to
  `enterprise_boundary_tests`, restores the file and compares
  the outcome with the expected one. It writes only into the scratch directory it is given, which
  must not exist yet and must not be the copy or lie inside it; it refuses to run when a file it
  would mutate resolves (through a symbolic link) outside that directory. Both tests compare
  directories by device and inode, so a path that differs only in case on a case-insensitive volume
  is caught too. Exit status 0 if and only if every mutant has its expected outcome.

From the repository root (the first command builds the patched copy in `<llbc>/work`):

```
RMCP_LLBC_DIR=<new scratch directory> RUSTUP_TOOLCHAIN=nightly-2026-11-25 \
  scripts/aeneas-translate.sh --check-deps
python3 -I -B formal/trusted/evidence/em-mutants/run.py \
  <that directory>/work <another new scratch directory> --jobs 4
```

Ids given after the directories run only those mutants. Each job copies the source once and builds
its own target directory (about 0.75 GB each).
