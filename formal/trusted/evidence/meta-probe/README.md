# meta-probe: patch-09 and patch-20 models in the translated configuration

`cargo test` of rmcp enables `serde_json/arbitrary_precision` through rmcp's dev-dependencies, so
the `y09_*` tests of `02-phase2-tests.patch` run with another `serde_json::Number` than the
translated configuration. This crate runs the same vectors (and the `Number` representation facts
the Lean models of `formal/trusted/Rmcp/FunsExternal.lean` rely on) against the patched copy with
serde_json 1.0.157 without that feature (`no_arbitrary_precision` checks it). Human decision YD6;
evidence in `formal/trusted/evidence/README.md`, "`_meta` helper externals". CI:
`.github/workflows/patched-tests.yml`, step "Run the meta probe". Locally, from the repository root:

```bash
scripts/aeneas-translate.sh --check-deps   # patched copy in .llbc/work/, its Cargo.lock checked
cd formal/trusted/evidence/meta-probe
cp ../../../../.llbc/work/Cargo.lock .        # seed the lock (git-ignored), as CI does
RUSTUP_TOOLCHAIN=nightly-2026-11-25 CARGO_TARGET_DIR=../../../../.llbc/target-meta-probe \
  cargo test --no-default-features --features rmcp/request-state,rmcp/server,rmcp/client,rmcp/client-side-sse,rmcp/transport-streamable-http-server,rmcp/transport-streamable-http-client,rmcp/auth,rmcp/auth-enterprise-managed,rmcp/skills-fs \
  --config profile.dev.overflow-checks=true --config profile.dev.debug-assertions=true
```

This recipe runs the tests only. The CI step also refuses a `.cargo/config(.toml)`, runs with
`--frozen`, and checks the lock, the dependency graph, the sources, the `PINNED_DEPS` versions and
that this crate's `rust-version` and resolver equal the workspace's before it builds anything; a
pass of the recipe is not a pass of the CI step (list in `formal/trusted/evidence/README.md`,
"`_meta` helper externals").
