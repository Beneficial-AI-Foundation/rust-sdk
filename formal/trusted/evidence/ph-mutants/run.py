"""Run each PH mutant of mutants.py alone against the `ph_*` tests (see README.md).

Usage: python3 -I run.py COPY SCRATCH [--jobs N] [ID ...]

COPY is a copy of the repository with translation patches 01-27 applied (the `work` directory of
`RMCP_LLBC_DIR=<dir> scripts/aeneas-translate.sh --check-deps`). SCRATCH must not exist and must
not be COPY or lie inside it; the script creates it, copies COPY into it once per job (without
`target`) and writes only there: it refuses to run when a mutated file of a copy (its real path,
symbolic links resolved) lies outside SCRATCH. Both tests compare directories by device and inode,
so a path that differs only in case on a case-insensitive volume is caught too.
Each mutant replaces its `old` text (exactly once, outside the `#[cfg(test)] mod` blocks) in the
copy, runs the cargo test line of formal/CONTRIBUTING.md as it was at the PH cycle (FEATURES
below: the translated features before human decisions EMD2 of 2026-12-21 and SCD2 of 2026-12-23,
without `auth-enterprise-managed` and `skills-fs`, kept so that a run reproduces the recorded PH
evidence; these features only add `transport/auth/enterprise.rs` and
`handler/server/skill_catalog.rs`, which no PH mutant changes) filtered to
`protocol_header_boundary_tests`, and restores the file. Outcomes: killed (tests listed),
survived, invalid (does not compile), bad-pattern, refused (the file resolves outside SCRATCH).
Exit status 0 if and only if every mutant has its expected outcome (killed, or survived for an
equivalent one).
"""

import os
import queue
import shutil
import subprocess
import sys
import threading

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mutants import MUTANTS  # noqa: E402

FILES = {
    "T": "crates/rmcp/src/transport/streamable_http_server/tower.rs",
    "S": "crates/rmcp/src/service.rs",
}
FEATURES = (
    "request-state,server,client,client-side-sse,transport-streamable-http-server,"
    "transport-streamable-http-client,auth,macros"
)
TOOLCHAIN = "nightly-2026-11-25"


def test_ranges(text):
    """The ranges of the `#[cfg(test)]` modules (a `mod` line after the attribute, up to the next
    `}` at column 0)."""
    out, pos = [], 0
    while True:
        k = text.find("\n#[cfg(test)]\nmod ", pos)
        if k < 0:
            return out
        e = text.find("\n}\n", k)
        out.append((k, e + 3))
        pos = e + 3


def within(path, directory):
    """Whether `path` or one of its ancestors is `directory`, compared by device and inode, so
    that a spelling that differs only in case on a case-insensitive volume is caught too."""
    target = os.stat(directory)
    p = os.path.realpath(path)
    while True:
        if os.path.exists(p) and os.path.samestat(os.stat(p), target):
            return True
        parent = os.path.dirname(p)
        if parent == p:
            return False
        p = parent


def mutate(text, old, new):
    ranges = test_ranges(text)
    hits = []
    i = text.find(old)
    while i >= 0:
        if not any(a <= i < b for a, b in ranges):
            hits.append(i)
        i = text.find(old, i + 1)
    if len(hits) != 1:
        return None
    return text[: hits[0]] + new + text[hits[0] + len(old):]


def run_one(root, target, logdir, mutant, scratch):
    mid, _origin, _hunk, key, old, new, _desc, _expected = mutant
    path = os.path.join(root, FILES[key])
    if not within(path, scratch):
        return "refused", "outside the scratch directory"
    with open(path) as f:
        original = f.read()
    mutated = mutate(original, old, new)
    if mutated is None:
        return "bad-pattern", ""
    try:
        with open(path, "w") as f:
            f.write(mutated)
        env = dict(os.environ, RUSTUP_TOOLCHAIN=TOOLCHAIN, CARGO_TARGET_DIR=target)
        log = os.path.join(logdir, mid + ".log")
        with open(log, "w") as out:
            r = subprocess.run(
                ["cargo", "test", "--locked", "--no-default-features", "--features", FEATURES,
                 "--lib", "protocol_header_boundary_tests"],
                cwd=os.path.join(root, "crates/rmcp"), env=env, stdout=out,
                stderr=subprocess.STDOUT)
    finally:
        with open(path, "w") as f:
            f.write(original)
    with open(log) as f:
        body = f.read()
    if "test result:" not in body:
        return "invalid", ""
    if r.returncode == 0:
        return "survived", ""
    failed = sorted(
        line.split("::")[-1].split(" ")[0]
        for line in body.splitlines()
        if line.startswith("test ") and line.endswith("FAILED")
    )
    return "killed", ",".join(failed)


def main():
    args = sys.argv[1:]
    jobs = 1
    if "--jobs" in args:
        k = args.index("--jobs")
        jobs = int(args[k + 1])
        del args[k:k + 2]
    if len(args) < 2:
        sys.exit(__doc__)
    copy, scratch, only = os.path.abspath(args[0]), os.path.abspath(args[1]), set(args[2:])
    if os.path.exists(scratch):
        sys.exit(f"refused: {scratch} exists (give a new directory)")
    for key in FILES.values():
        if not os.path.isfile(os.path.join(copy, key)):
            sys.exit(f"refused: {copy} has no {key}")
    if within(scratch, copy):
        sys.exit(f"refused: {scratch} is {copy} or lies inside it")
    todo = [m for m in MUTANTS if not only or m[0] in only]
    unknown = only - {m[0] for m in MUTANTS}
    if unknown:
        sys.exit(f"unknown ids: {sorted(unknown)}")
    logdir = os.path.join(scratch, "logs")
    os.makedirs(logdir)
    roots = []
    for w in range(1, jobs + 1):
        root = os.path.join(scratch, f"copy-{w}")
        shutil.copytree(copy, root, symlinks=True, ignore=shutil.ignore_patterns("target"))
        for key in FILES.values():
            if not within(os.path.join(root, key), scratch):
                sys.exit(f"refused: {os.path.join(root, key)} resolves outside {scratch}")
        roots.append((root, os.path.join(scratch, f"target-{w}")))
    q = queue.Queue()
    for m in todo:
        q.put(m)
    results, lock = {}, threading.Lock()

    def worker(root, target):
        while True:
            try:
                m = q.get_nowait()
            except queue.Empty:
                return
            outcome, note = run_one(root, target, logdir, m, scratch)
            with lock:
                results[m[0]] = (outcome, note)
                print(f"{m[0]}\t{outcome}\t{note}", flush=True)

    threads = [threading.Thread(target=worker, args=r) for r in roots]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    bad = 0
    with open(os.path.join(scratch, "results.tsv"), "w") as f:
        for m in todo:
            outcome, note = results[m[0]]
            want = "killed" if m[7] == "killed" else "survived"
            ok = outcome == want
            bad += not ok
            f.write(f"{m[0]}\t{m[1]}\t{m[2]}\t{outcome}\t{note}\t{m[6]}\t"
                    f"{'as expected' if ok else 'UNEXPECTED, expected ' + m[7]}\n")
    counts = {}
    for outcome, _ in results.values():
        counts[outcome] = counts.get(outcome, 0) + 1
    print(f"{len(todo)} mutants: {counts}; unexpected: {bad}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
