#!/usr/bin/env bash
# Build the differential-test crate of translation patch 30 in a new directory.
#
# Usage: make.sh <repo> <work-01-29> <work-01-30> <dest>
#   <repo>        the repository (for crates/rmcp/src/transport/common/{mcp_headers,http_header}.rs
#                 at upstream 7caec76, unmodified)
#   <work-01-29>  a work copy with patches 01-29 applied (scripts/apply-patches.sh with patch 30
#                 moved out of formal/trusted/patches, or RMCP_LLBC_DIR of an earlier run)
#   <work-01-30>  a work copy with patches 01-30 applied (<llbc>/work after
#                 scripts/aeneas-translate.sh --check-deps)
#   <dest>        a directory that does not exist yet; the crate is created there
# Then: (cd <dest> && RUSTUP_TOOLCHAIN=nightly-2026-11-25 cargo test --release --offline)
set -euo pipefail
[[ $# -eq 4 ]] || { echo "usage: $0 <repo> <work-01-29> <work-01-30> <dest>" >&2; exit 2; }
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$1"; W29="$2"; W30="$3"; DEST="$4"
F=crates/rmcp/src/transport/common/mcp_headers.rs
H=crates/rmcp/src/transport/common/http_header.rs
for f in "$REPO/$F" "$REPO/$H" "$W29/$F" "$W30/$F"; do
  [[ -f "$f" ]] || { echo "missing $f" >&2; exit 1; }
done
[[ ! -e "$DEST" ]] || { echo "$DEST exists; give a new directory" >&2; exit 1; }
mkdir -p "$DEST/src/transport"
cp "$HERE/Cargo.toml" "$HERE/Cargo.lock" "$DEST/"
cp "$HERE/src/lib.rs" "$HERE/src/diff.rs" "$DEST/src/"
{
  echo "pub mod http_header {"
  grep -E '^pub const (HEADER_MCP_METHOD|HEADER_MCP_NAME|HEADER_MCP_PARAM_PREFIX|BASE64_HEADER_PREFIX|BASE64_HEADER_SUFFIX):' "$REPO/$H" \
    | sed 's/^/    /'
  echo "}"
  echo "pub mod orig;"
  echo "pub mod patched;"
  echo "pub mod upstream;"
} > "$DEST/src/transport/mod.rs"
[[ "$(grep -c '^    pub const' "$DEST/src/transport/mod.rs")" -eq 5 ]] || { echo "constants not found" >&2; exit 1; }
# Each copy without its test module, followed by the accessors of api.rs.in.
cut_tests() {
  local n
  n="$(grep -n '^#\[cfg(all(test, feature = "client-side-sse", feature = "server-side-http"))\]' "$1" | cut -d: -f1)"
  [[ -n "$n" ]] || { echo "no test module in $1" >&2; exit 1; }
  head -n "$((n - 1))" "$1"
  cat "$HERE/api.rs.in"
}
cut_tests "$REPO/$F" > "$DEST/src/transport/upstream.rs"
cut_tests "$W29/$F" > "$DEST/src/transport/orig.rs"
cut_tests "$W30/$F" > "$DEST/src/transport/patched.rs"
echo "created $DEST"
