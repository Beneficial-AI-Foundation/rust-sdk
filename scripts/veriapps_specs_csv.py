#!/usr/bin/env python3
"""Generate specs.csv (the VeriApps / VeriLib "What's verified" list) from the guarantee index.

    python3 -I scripts/veriapps_specs_csv.py            # writes specs.csv at the repository root
    python3 -I scripts/veriapps_specs_csv.py --check    # fails if specs.csv is out of date

The rows are the "Public guarantees" tables of formal/specs/README.md: the statements about the
top-level public rmcp API, one CSV row per restated theorem `Theorems.…` in formal/specs/Specs/.
Column C is the index's signed-off English (Rust function, guarantee, assumptions), column D the
full Lean name of the restated theorem. The script fails unless every theorem of formal/specs/Specs/
is listed exactly once and every link in the tables resolves to exactly one of them.

Columns (read by position): Folder, Topic, Specification description, Lean name.
Every statement is functional correctness of the translated call (it does not panic and returns
what the statement says), so every row is in the Correctness folder; the other folders are empty.
"""
import csv
import glob
import io
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
README = os.path.join(ROOT, "formal", "specs", "README.md")
SPECS = os.path.join(ROOT, "formal", "specs", "Specs")
OUT = os.path.join(ROOT, "specs.csv")
FOLDERS = ["Security", "Privacy", "Stability", "Correctness"]


def theorem_names():
    names = set()
    for f in sorted(glob.glob(os.path.join(SPECS, "**", "*.lean"), recursive=True)):
        text = open(f, encoding="utf-8").read()
        names.update(re.findall(r"^\s*theorem (?:_root_\.)?(Theorems\.[^\s:({]+)", text, re.M))
    return names


def resolve(link, names, prev):
    if link in names:
        return link
    if link.startswith("…"):
        tail = link[1:]
        if tail.startswith("_") and prev:  # `…_101` after `…X.f_of_length_eq_100`: same stem
            stem = prev.rsplit("_", 1)[0]
            cand = stem + tail
            if cand in names:
                return cand
        cands = [n for n in names if n.endswith("." + tail)]
        if len(cands) == 1:
            return cands[0]
        raise SystemExit(f"ambiguous or unknown link {link!r}: {sorted(cands)}")
    raise SystemExit(f"unknown theorem {link!r}")


def plain(s):
    s = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", s)  # Markdown links: keep the text
    s = s.replace("`", "").replace("**", "")
    return re.sub(r"\s+", " ", s).strip()


def rows():
    names = theorem_names()
    lines = open(README, encoding="utf-8").read().split("\n")
    start, end = lines.index("## Public guarantees"), lines.index("## Internal guarantees")
    topic, rust_prev = "JSON-RPC messages and sampling content", ""
    topics, seen = {}, {}
    for line in lines[start:end]:
        m = re.match(r"^\*\*(.+?)\*\*", line)
        if m and "top-level public API" in m.group(1):
            topic = plain(m.group(1).split(",")[0])
        if not line.startswith("| ") or line.startswith("| ID ") or line.startswith("|---"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split(" | ")]
        if len(cells) != 5:
            raise SystemExit(f"unexpected table row: {line[:120]}")
        rid, rust, guarantee, assumptions, lean = cells
        rust = plain(rust)
        if rust.startswith("("):  # "(failing case)", "(at 100, 101 values)", "(corollary)": the row above
            rust = f"{rust_prev} {rust}"
        else:
            rust_prev = rust
        label = f"{rid} {rust}" if re.match(r"^[A-Z]\d", rid) else rust  # "M13 …": other rows cite IDs
        text = f"{label}: {plain(guarantee)}"
        if not text.endswith("."):
            text += "."
        if plain(assumptions).lower() != "none":
            text += f" Assumptions: {plain(assumptions)}."
        prev = None
        for link in re.findall(r"\[`([^`]+)`\]", lean):
            name = resolve(link, names, prev)
            prev = name
            if name in seen:
                raise SystemExit(f"{name} is listed twice ({seen[name]} and {rid})")
            seen[name] = rid
            topics.setdefault(topic, []).append((text, name))
    missing = names - set(seen)
    if missing:
        raise SystemExit(f"theorems of formal/specs/Specs/ missing from the index: {sorted(missing)}")
    return topics


def render(topics):
    buf = io.StringIO()
    w = csv.writer(buf, lineterminator="\n")
    w.writerow(["Folder", "Topic", "Specification description", "Lean name"])
    for folder in FOLDERS:
        w.writerow([folder, "", "", ""])
        if folder != "Correctness":
            continue
        for topic, specs in topics.items():
            w.writerow(["", topic, "", ""])
            for text, name in specs:
                w.writerow(["", "", text, name])
    return buf.getvalue()


def main():
    out = render(rows())
    if "--check" in sys.argv[1:]:
        have = open(OUT, encoding="utf-8").read() if os.path.exists(OUT) else ""
        if have != out:
            raise SystemExit("specs.csv is out of date: run python3 -I scripts/veriapps_specs_csv.py")
        print("specs.csv is up to date")
        return
    open(OUT, "w", encoding="utf-8").write(out)
    print(f"wrote {OUT}: {out.count(chr(10)) - 1} rows")


if __name__ == "__main__":
    main()
