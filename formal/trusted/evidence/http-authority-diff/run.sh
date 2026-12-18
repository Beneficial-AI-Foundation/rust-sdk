#!/usr/bin/env bash
# Differential check of the exact `Authority` model against the `http` crate (README.md). Not part
# of any build or CI job.
#
# Usage: run.sh <formal-dir> <scratch-dir>
#   <formal-dir>   the formal/ directory, after `lake build RmcpExternal`
#   <scratch-dir>  a new or empty directory for the inputs, the outputs and the cargo target
# Writes only inside <scratch-dir> and deletes nothing. Exits 1 on a mismatch. The Rust program is
# built with the nightly pinned in scripts/aeneas-translate.sh unless RUSTUP_TOOLCHAIN is set.
set -euo pipefail
export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-nightly-2026-11-25}"
[ $# -eq 2 ] || { echo "usage: run.sh <formal-dir> <scratch-dir>" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
formal=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
case "$out" in /|"$HOME"|"$formal"|"$formal"/*)
  echo "run.sh: refusing scratch dir $out" >&2; exit 2;; esac
[ -z "$(ls -A "$out")" ] || { echo "run.sh: $out is not empty" >&2; exit 2; }
cp -R "$here/rdiff" "$out/rdiff"
{ cargo --version; rustc --version; python3 --version; } | tee "$out/toolchain.txt"
python3 -I "$here/gen.py" > "$out/inputs.txt"
(cd "$out/rdiff" && cargo build --release --quiet --locked --target-dir "$out/target")
"$out/target/release/rdiff" < "$out/inputs.txt" > "$out/rust.txt"
(cd "$formal" && lake env lean --run "$here/Diff.lean.in" "$out/inputs.txt") > "$out/lean.txt"
if ! cmp -s "$out/rust.txt" "$out/lean.txt"; then
  echo "MISMATCH, first lines (< crate, > model):"
  diff "$out/rust.txt" "$out/lean.txt" > "$out/diff.txt" || true
  head -10 "$out/diff.txt"
  exit 1
fi
echo "category: inputs (accepted)"
awk '{ n[$1]++; if ($3 == "ok") k[$1]++ } END { for (c in n) print c ": " n[c] " (" k[c]+0 ")" }' \
  "$out/rust.txt" | LC_ALL=C sort
echo "total: $(wc -l < "$out/rust.txt" | tr -d ' ') comparisons, 0 mismatches"
