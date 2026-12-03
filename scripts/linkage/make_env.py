"""Create a Lake workspace <dir> that builds four translation modules Rmcp.{TypesExternal,Types,
FunsExternal,Funs} against the Aeneas version of formal/lakefile.toml, reusing the packages already
fetched and built in formal/.lake/packages (packagesDir), so nothing but the four modules is built.
Usage: make_env.py <repo-root> <dir> <Types.lean> <Funs.lean> <TypesExternal> <FunsExternal>"""
import json, os, shutil, sys, tomllib
root, d, types, funs, text, fext = sys.argv[1:]
formal = os.path.join(root, "formal")
pkgs = os.path.join(formal, ".lake", "packages")
# Fail fast unless the packages are built (review a6-4): otherwise Lake would build them inside
# formal/.lake/packages, outside the scratch directory.
for olean in (("aeneas", "backends", "lean", ".lake", "build", "lib", "lean", "Aeneas.olean"),
              ("mathlib", ".lake", "build", "lib", "lean", "Mathlib.olean")):
    if not os.path.isfile(os.path.join(pkgs, *olean)):
        sys.exit(f"[linkage] error: formal/.lake/packages/{'/'.join(olean)} is missing: run "
                 "`lake exe cache get && lake build Aeneas` (or `lake build`) in formal first")
cfg = tomllib.load(open(os.path.join(formal, "lakefile.toml"), "rb"))
req = [r for r in cfg["require"] if r["name"] == "aeneas"]
if len(req) != 1:
    sys.exit("[linkage] error: formal/lakefile.toml must require aeneas exactly once")
r = req[0]
os.makedirs(os.path.join(d, "src", "Rmcp"))
shutil.copy(os.path.join(formal, "lean-toolchain"), d)
m = json.load(open(os.path.join(formal, "lake-manifest.json")))
m["packagesDir"], m["name"] = pkgs, "rmcp_linkage_env"
json.dump(m, open(os.path.join(d, "lake-manifest.json"), "w"), indent=1)
open(os.path.join(d, "lakefile.toml"), "w").write(
    f'name = "rmcp_linkage_env"\npackagesDir = {json.dumps(pkgs)}\n'
    f'[[require]]\nname = "aeneas"\ngit = {json.dumps(r["git"])}\nrev = {json.dumps(r["rev"])}\n'
    f'subDir = {json.dumps(r.get("subDir", "."))}\n'
    '[[lean_lib]]\nname = "Rmcp"\nsrcDir = "src"\n'
    'roots = ["Rmcp.TypesExternal", "Rmcp.Types", "Rmcp.FunsExternal", "Rmcp.Funs"]\n'
    # As formal/lakefile.toml builds Rmcp (human decisions XD3 and OD3, 2026-12-03): an undeclared name is an error,
    # not an automatically bound implicit variable.
    'leanOptions = { autoImplicit = false }\n')
for src, name in ((types, "Types"), (funs, "Funs"), (text, "TypesExternal"), (fext, "FunsExternal")):
    shutil.copy(src, os.path.join(d, "src", "Rmcp", name + ".lean"))
# Rust's f32 and f64, which the pinned Aeneas prints as `F32` and `F64` in Types.lean and Funs.lean
# but declares in no template (human decisions XD3 and OD3, 2026-12-03; formal/trusted/Rmcp/TypesExternal.lean defines
# them over opaque carriers). Both environments get the same two root declarations, appended to
# the template used as TypesExternal, so that a translation using them elaborates; generated code
# never inspects a value of them.
if os.path.basename(text).endswith("_Template.lean"):
    with open(os.path.join(d, "src", "Rmcp", "TypesExternal.lean"), "a", encoding="utf-8") as f:
        f.write("\n/-- Linkage environment: Rust's `f32` (human decision XD3). -/\nopaque F32 : Type\n"
                "\n/-- Linkage environment: Rust's `f64` (human decision XD3). -/\nopaque F64 : Type\n")
