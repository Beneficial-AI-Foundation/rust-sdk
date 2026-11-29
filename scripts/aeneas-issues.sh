#!/usr/bin/env bash
# Re-run the standalone reproducers of the drafted Aeneas/Charon issues against the installed
# bundle, to see which workaround hunks of the translation patches can be retired
# (formal/trusted/patches/README.md, "On an Aeneas/Charon upgrade").
#
# The reproducers live in formal/trusted/issues/*.md. Each runnable one is marked by an HTML
# comment directly before its description (invisible when the Markdown is rendered):
#
#   <!-- repro: id=task-1 patch=10 hunk=T1 crate=repro_escape edition=2024
#        expect='toStr "status "failed"' -->
#
# (on one line in the files). The fields are shell words (parsed with shlex):
#   id       unique name, printed in the report
#   patch    the translation patch (and `hunk`, the hunk) that works around the issue, or
#            `none` with a `note` naming the other workaround
#   crate    crate name (default repro); edition: Rust edition (default 2024)
#   deps     comma-separated `name=version` crates.io dependencies (default none)
#   charon   extra `charon cargo` options (e.g. --opaque serde_json); cargo: extra cargo
#            arguments passed after `--` (e.g. --config profile.dev.overflow-checks=true)
#   aeneas   extra Aeneas options (e.g. -split-files)
#   expect   a Python regular expression for the recorded symptom; may be given several times
#            (all must match). It is searched in the Charon and Aeneas logs (colour codes
#            removed) and in every generated .lean file.
# The source is the first ```rust fenced block after the marker (written to src/lib.rs); the
# Cargo.toml is generated from the fields (with an empty [workspace]). An issue heading
# (`## Issue N`) with no marker is reported as SKIPPED (no standalone reproducer).
#
# Each reproducer is translated in a scratch directory outside the repository with the bundle
# of the Aeneas rev in formal/lakefile.toml (.aeneas/<tag>/, installed by
# scripts/aeneas-install.sh): `charon cargo --preset=aeneas --dest-file <id>.llbc <charon> --
# <cargo>`, then `aeneas -backend lean <aeneas> -dest out <id>.llbc`, with RUSTUP_TOOLCHAIN set
# to the bundle's Rust channel and the bundle first on PATH (on macOS also
# DYLD_FALLBACK_LIBRARY_PATH=/usr/lib). The result per reproducer:
#   STILL PRESENT  every expect pattern matches
#   FIXED          no pattern matches, and Charon and Aeneas both exit 0 (the workaround named
#                  by patch/hunk is a retirement candidate: confirm by re-translating rmcp
#                  without the hunk, as the patches README says)
#   ERROR          anything else (a partial match, another failure, a missing tool), with the
#                  exit codes and the patterns that matched
# The script writes nothing into the repository. A reproducer with crates.io dependencies needs
# the crates.io index (network or a warm cargo cache).
#
# Usage:
#   scripts/aeneas-issues.sh                 run every reproducer, print the report
#   scripts/aeneas-issues.sh --list          list the reproducers found, run nothing
#   scripts/aeneas-issues.sh --work DIR      use DIR (new or empty, outside the repository;
#                                            kept afterwards)
#   scripts/aeneas-issues.sh --keep          keep the temporary scratch directory
#   scripts/aeneas-issues.sh --tag TAG       use .aeneas/TAG instead of the lakefile's rev
#   scripts/aeneas-issues.sh ID...           run only these reproducers
# Exit status: 0 when no reproducer is ERROR, 1 otherwise, 2 on a usage or setup error.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
die() { echo "aeneas-issues: $*" >&2; exit 2; }

WORK=""
OWN_WORK=1
KEEP=0
LIST=0
TAG=""
IDS=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --work) [[ $# -ge 2 ]] || die "--work needs a directory"; WORK="$2"; OWN_WORK=0; shift 2 ;;
    --keep) KEEP=1; shift ;;
    --list) LIST=1; shift ;;
    --tag) [[ $# -ge 2 ]] || die "--tag needs a tag"; TAG="$2"; shift 2 ;;
    -h|--help) sed -n '2,/^set -euo/p' "${BASH_SOURCE[0]}" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
    -*) die "unknown option $1" ;;
    *) IDS+=("$1"); shift ;;
  esac
done

# The pinned tag: the `rev` of the aeneas [[require]] block (same awk as aeneas-translate.sh).
if [[ -z "$TAG" ]]; then
  TAG="$(awk '
    /^[[:space:]]*\[/ { in_req = ($0 ~ /^[[:space:]]*\[\[require\]\]/); is_aeneas = 0; rev = ""; next }
    in_req && /^[[:space:]]*name[[:space:]]*=[[:space:]]*"aeneas"/ { is_aeneas = 1 }
    in_req && /^[[:space:]]*rev[[:space:]]*=/ { rev = $0 }
    in_req && is_aeneas && rev != "" { sub(/^[^"]*"/, "", rev); sub(/".*$/, "", rev); print rev; exit }
  ' "$ROOT/formal/lakefile.toml")"
  [[ -n "$TAG" ]] || die "no Aeneas rev in formal/lakefile.toml"
fi

if [[ "$LIST" -eq 0 ]]; then
  BUNDLE="$ROOT/.aeneas/$TAG"
  [[ -x "$BUNDLE/charon" && -x "$BUNDLE/aeneas" && -f "$BUNDLE/rust-toolchain" ]] \
    || die "no installed bundle at .aeneas/$TAG (run scripts/aeneas-install.sh)"
  RUST_CHANNEL="$(sed -n 's/^channel[[:space:]]*=[[:space:]]*"\(.*\)"/\1/p' "$BUNDLE/rust-toolchain")"
  [[ -n "$RUST_CHANNEL" ]] || die "no channel in $BUNDLE/rust-toolchain"

  if [[ -z "$WORK" ]]; then
    WORK="$(mktemp -d "${TMPDIR:-/tmp}/aeneas-issues.XXXXXX")"
  else
    mkdir -p "$WORK"
    [[ -z "$(ls -A "$WORK")" ]] || die "$WORK is not empty"
  fi
  WORK="$(cd "$WORK" && pwd -P)"
  ROOT_REAL="$(cd "$ROOT" && pwd -P)"
  case "$WORK/" in
    "$ROOT_REAL"/*) die "the scratch directory $WORK lies inside the repository" ;;
  esac
  case "$ROOT_REAL/" in
    "$WORK"/*) die "the scratch directory $WORK contains the repository" ;;
  esac
  if [[ "$(uname -s)" == "Darwin" ]]; then
    export DYLD_FALLBACK_LIBRARY_PATH="/usr/lib${DYLD_FALLBACK_LIBRARY_PATH:+:$DYLD_FALLBACK_LIBRARY_PATH}"
  fi
  export BUNDLE RUST_CHANNEL
fi

set +e
python3 -I - "$ROOT" "$TAG" "$LIST" "${WORK:-}" "${IDS[@]+"${IDS[@]}"}" <<'PY'
import glob, os, re, shlex, subprocess, sys

root, tag, list_only, work = sys.argv[1], sys.argv[2], sys.argv[3] == "1", sys.argv[4]
only = set(sys.argv[5:])
issue_dir = os.path.join(root, "formal", "trusted", "issues")
MARK = re.compile(r"<!--\s*repro:(.*?)-->", re.S)
HEAD = re.compile(r"^## (Issue \d+[^\n]*)$", re.M)
ANSI = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]")  # colour codes of the tool logs
FENCE = re.compile(r"^```rust[^\n]*\n(.*?)^```", re.S | re.M)

repros, skipped = [], []
for path in sorted(glob.glob(os.path.join(issue_dir, "*.md"))):
    text = open(path, encoding="utf-8").read()
    rel = os.path.relpath(path, root)
    heads = [(m.start(), m.group(1)) for m in HEAD.finditer(text)]
    marks = list(MARK.finditer(text))
    for i, (pos, title) in enumerate(heads):
        end = heads[i + 1][0] if i + 1 < len(heads) else len(text)
        if not any(pos <= m.start() < end for m in marks):
            skipped.append((rel, title.split(":")[0]))
    for m in marks:
        fields = {"expect": []}
        for word in shlex.split(m.group(1).replace("\n", " ")):
            if "=" not in word:
                sys.exit(f"aeneas-issues: {rel}: bad marker word {word!r}")
            k, v = word.split("=", 1)
            if k == "expect":
                fields["expect"].append(v)
            else:
                fields[k] = v
        if "id" not in fields or not fields["expect"]:
            sys.exit(f"aeneas-issues: {rel}: a marker needs id= and expect=")
        src = FENCE.search(text, m.end())
        if not src:
            sys.exit(f"aeneas-issues: {rel}: no ```rust block after marker {fields['id']}")
        fields["source"] = src.group(1)
        fields["file"] = rel
        title = [t for p, t in heads if p < m.start()]
        fields["issue"] = title[-1].split(":")[0] if title else "?"
        repros.append(fields)

ids = [r["id"] for r in repros]
dups = {i for i in ids if ids.count(i) > 1}
if dups:
    sys.exit(f"aeneas-issues: duplicate ids {sorted(dups)}")
if only:
    unknown = only - set(ids)
    if unknown:
        sys.exit(f"aeneas-issues: unknown ids {sorted(unknown)}")
    repros = [r for r in repros if r["id"] in only]
    skipped = []

def where(r):
    if r.get("patch", "none") == "none":
        return "no patch" + (f" ({r['note']})" if r.get("note") else "")
    p = f"patch {r['patch']}"
    return p + (f" hunk {r['hunk']}" if r.get("hunk") else "")

if list_only:
    for r in repros:
        print(f"{r['id']:<14} {r['file']} {r['issue']} ({where(r)})")
    for f, t in skipped:
        print(f"{'-':<14} {f} {t} (no standalone reproducer)")
    sys.exit(0)

bundle, channel = os.environ["BUNDLE"], os.environ["RUST_CHANNEL"]
env = {k: v for k, v in os.environ.items()
       if not (k.startswith(("CARGO_", "RUSTC", "RUSTDOC", "CHARON_", "AENEAS_"))
               or k in ("RUSTFLAGS", "RUSTUP_TOOLCHAIN"))}
if "CARGO_HOME" in os.environ:
    env["CARGO_HOME"] = os.environ["CARGO_HOME"]
env["RUSTUP_TOOLCHAIN"] = channel
env["PATH"] = bundle + os.pathsep + env.get("PATH", "")

def run(cmd, cwd, log):
    with open(log, "w", encoding="utf-8") as fh:
        p = subprocess.run(cmd, cwd=cwd, env=env, stdout=fh, stderr=subprocess.STDOUT)
    return p.returncode

print(f"Aeneas bundle {tag} (Rust {channel}); scratch directory {work}")
errors = 0
for r in repros:
    d = os.path.join(work, r["id"])
    os.makedirs(os.path.join(d, "src"))
    crate = r.get("crate", "repro")
    deps = [x for x in r.get("deps", "").split(",") if x]
    manifest = (f'[package]\nname = "{crate}"\nversion = "0.1.0"\n'
                f'edition = "{r.get("edition", "2024")}"\n\n[lib]\npath = "src/lib.rs"\n\n'
                "[dependencies]\n")
    for dep in deps:
        n, v = dep.split("=", 1)
        manifest += f'{n} = "{v}"\n'
    manifest += "\n[workspace]\n"
    open(os.path.join(d, "Cargo.toml"), "w").write(manifest)
    open(os.path.join(d, "src", "lib.rs"), "w").write(r["source"])
    llbc = f"{r['id']}.llbc"
    ccmd = [os.path.join(bundle, "charon"), "cargo", "--preset=aeneas", "--dest-file", llbc]
    ccmd += shlex.split(r.get("charon", ""))
    cargo = shlex.split(r.get("cargo", ""))
    if cargo:
        ccmd += ["--"] + cargo
    crc = run(ccmd, d, os.path.join(d, "charon.log"))
    arc = None
    if os.path.exists(os.path.join(d, llbc)):
        acmd = [os.path.join(bundle, "aeneas"), "-backend", "lean"]
        acmd += shlex.split(r.get("aeneas", "")) + ["-dest", "out", llbc]
        arc = run(acmd, d, os.path.join(d, "aeneas.log"))
    hay = ""
    for name in ("charon.log", "aeneas.log"):
        p = os.path.join(d, name)
        if os.path.exists(p):
            hay += ANSI.sub("", open(p, encoding="utf-8", errors="replace").read()) + "\n"
    for p in sorted(glob.glob(os.path.join(d, "out", "**", "*.lean"), recursive=True)):
        hay += open(p, encoding="utf-8", errors="replace").read() + "\n"
    hits = [bool(re.search(e, hay)) for e in r["expect"]]
    codes = f"charon {crc}, aeneas {'-' if arc is None else arc}"
    if all(hits):
        verdict = "STILL PRESENT"
    elif not any(hits) and crc == 0 and arc == 0:
        verdict = f"FIXED (retirement candidate: {where(r)})"
    else:
        verdict = f"ERROR ({codes}; patterns matched {sum(hits)}/{len(hits)}; logs in {d})"
        errors += 1
    print(f"{r['id']:<14} {verdict:<15} {r['file']} {r['issue']}; {where(r)}; {codes}")
for f, t in skipped:
    print(f"{'-':<14} {'SKIPPED':<15} {f} {t}: no standalone reproducer")
sys.exit(1 if errors else 0)
PY
rc=$?
set -e
if [[ "$LIST" -eq 0 ]]; then
  if [[ "$KEEP" -eq 1 || "$OWN_WORK" -eq 0 ]]; then
    echo "scratch directory kept: $WORK"
  else
    rm -rf -- "$WORK"
  fi
fi
exit "$rc"
