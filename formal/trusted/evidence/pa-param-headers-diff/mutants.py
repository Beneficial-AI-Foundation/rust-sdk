"""Mutants of translation patch 30 for the differential test of this directory.

Usage: python3 -I mutants.py <crate made by make.sh> [ids...]
Each mutant is one exact replacement in src/transport/patched.rs (the copy with patches 01-30); it
is applied alone, `cargo test --release --offline` runs, the file is restored, and the outcome must
be a failing test (killed). Writes only <crate>/src/transport/patched.rs (restored after each
mutant) and <crate>/target. Exit status 0 if and only if every mutant is killed.
"""
import os
import subprocess
import sys

MUTANTS = [
    ("O-1", "O: the recursion of entries_have_off_chain_annotation dropped (only the first entry)",
     "            }) || entries_have_off_chain_annotation(entries, on_chain)",
     "            })"),
    ("A-1", "A: every error ignored",
     "        check_annotation(&annotation, &mut seen)?;\n",
     "        let _ = check_annotation(&annotation, &mut seen);\n"),
    ("H-1", "H: an empty header is kept",
     "            Some(header) if !header.is_empty() => {",
     "            Some(header) => {"),
    ("V-1", "V: a missing step keeps the current value",
     "            Some(value) => value_at_keys(value, keys),\n            None => None,",
     "            Some(value) => value_at_keys(value, keys),\n            None => Some(value),"),
    ("C-1", "C: the annotation pushed after the nested ones",
     "        push_property_annotation(path, schema, out);\n"
     "        collect_property_annotations(value_get(schema, \"properties\"), path, out);",
     "        collect_property_annotations(value_get(schema, \"properties\"), path, out);\n"
     "        push_property_annotation(path, schema, out);"),
    ("N-1", "N: tools/call and prompts/get read params.uri",
     '    let key = if matches!(method, "tools/call" | "prompts/get") {\n        "name"',
     '    let key = if matches!(method, "tools/call" | "prompts/get") {\n        "uri"'),
    ("O-2", "O: array items scanned on the chain",
     "            subschema_has_off_chain_annotation(item, false)\n",
     "            subschema_has_off_chain_annotation(item, true)\n"),
    ("P-1", "P: the boolean text negated",
     "        Some(prim::bool_to_string(b))",
     "        Some(prim::bool_to_string(!b))"),
    ("O-3", "O: `||` of schemas_have_off_chain_annotation as `&&`",
     "            subschema_has_off_chain_annotation(schema, on_chain)\n                || schemas_have",
     "            subschema_has_off_chain_annotation(schema, on_chain)\n                && schemas_have"),
    ("A-2", "A: integer refused",
     '        Some("string" | "integer" | "boolean") => Ok(()),',
     '        Some("string" | "boolean") => Ok(()),'),
    # Translation review round 1 (findings T1-1 and T1-3; the ids of ../pa-mutants/mutants.py).
    ("N-7", "N: prompts/list added to the `name` methods",
     '    let key = if matches!(method, "tools/call" | "prompts/get") {',
     '    let key = if matches!(method, "tools/call" | "prompts/get" | "prompts/list") {'),
    ("G-3", "G: the key trimmed before the lookup",
     "        Some(map) => map.get(key),\n",
     "        Some(map) => map.get(key.trim()),\n"),
    ("P-7", "P: a string trimmed",
     "        Some(s.to_owned())\n",
     "        Some(s.trim().to_owned())\n"),
    # Translation review round 2 (finding T2-1; the id of ../pa-mutants/mutants.py).
    ("N-10", "N: notifications/subscriptions/acknowledged added to the `uri` methods",
     '        "resources/read" | "resources/subscribe" | "resources/unsubscribe"\n',
     '        "resources/read" | "resources/subscribe" | "resources/unsubscribe"'
     ' | "notifications/subscriptions/acknowledged"\n'),
]


def main() -> int:
    if len(sys.argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    crate = os.path.realpath(sys.argv[1])
    ids = set(sys.argv[2:])
    path = os.path.join(crate, "src", "transport", "patched.rs")
    if os.path.realpath(path) != path or not os.path.isfile(path):
        print(f"{path}: not a regular file inside the crate", file=sys.stderr)
        return 2
    with open(path, encoding="utf-8") as f:
        pristine = f.read()
    env = dict(os.environ, RUSTUP_TOOLCHAIN="nightly-2026-11-25")
    bad = 0
    try:
        for mid, desc, old, new in MUTANTS:
            if ids and mid not in ids:
                continue
            if pristine.count(old) != 1:
                print(f"{mid}: old text occurs {pristine.count(old)} times")
                bad += 1
                continue
            with open(path, "w", encoding="utf-8") as f:
                f.write(pristine.replace(old, new))
            r = subprocess.run(["cargo", "test", "--release", "--offline"], cwd=crate, env=env,
                               capture_output=True, text=True)
            killed = r.returncode != 0
            print(f"{mid}: {'killed' if killed else 'SURVIVED'} ({desc})")
            bad += 0 if killed else 1
    finally:
        with open(path, "w", encoding="utf-8") as f:
            f.write(pristine)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
