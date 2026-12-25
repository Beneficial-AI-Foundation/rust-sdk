# Mutants of the protocol-header hunks (PH01–PH11, translation patch 27)

The mutation check of the `ph_*` tests of patch 02 (module `protocol_header_boundary_tests` of
`tower.rs`), recorded so that it can be re-run exactly. Results and what they do not show:
[`../README.md`](../README.md), "Protocol-header check externals".

- `mutants.py`: the 136 mutants, data only. Each is an exact replacement in the copy with patches
  01–27: an id, its origin (the translation stage, reviewer a or b of translation review round 1, 2
  or 3, or the reviewer of the follow-up review after round 3), the hunk (`none` for a line that no
  hunk changes), the file (`tower.rs` or `service.rs`), the old text (it occurs exactly once outside
  the `#[cfg(test)]` modules), the new text, a description and the expected outcome (`killed`, or
  `equivalent` with the reason).
- `run.py`: applies each mutant alone to a copy of the patched source, runs the cargo test line of
  `formal/CONTRIBUTING.md` as it was at the PH cycle (without the features `auth-enterprise-managed`
  and `skills-fs` that EMD2 and SCD2 added later, so that a run reproduces the recorded evidence)
  filtered to
  `protocol_header_boundary_tests`, restores the file and
  compares the outcome with the expected one. It writes only into the scratch directory it is given,
  which must not exist yet and must not be the copy or lie inside it; it refuses to run when a file
  it would mutate resolves (through a symbolic link) outside that directory. Both tests compare
  directories by device and inode, so a path that differs only in case on a case-insensitive volume
  is caught too. Exit status 0 if and only if every mutant has its expected outcome.

From the repository root (the first command builds the patched copy in `<llbc>/work`):

```
RMCP_LLBC_DIR=<new scratch directory> RUSTUP_TOOLCHAIN=nightly-2026-11-25 \
  scripts/aeneas-translate.sh --check-deps
python3 -I formal/trusted/evidence/ph-mutants/run.py <that directory>/work \
  <another new scratch directory> --jobs 4
```

Ids given after the directories run only those mutants. Each job copies the source once and builds
its own target directory (about 1.2 GB each).
