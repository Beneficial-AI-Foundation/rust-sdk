"""Positive and negative controls of the XD2 rules of scripts/check-original-linkage.sh (human
decision XD2, 2026-11-28; review findings TR4 and TR10 of the patch-08 translation round 1), and
of the token-wise comparison (lexer tokens, comments dropped, string literals exact) of the
head of a std trait instance that becomes `impl_def` (human decision YD2, 2026-11-29, patch 09).

Usage: python3 -I scripts/linkage/controls.py <linkage-dir> <controls-dir>
  <linkage-dir>   the scratch directory of a passing run of scripts/check-original-linkage.sh on
                  the current commit (out/Rmcp, env0 and env1 dumps, instance-fields.json and the
                  Widen.lean results); not modified.
  <controls-dir>  outside the repository; new, empty, or an earlier run's (marker
                  .rmcp-linkage-controls). Every case writes only below it.

Six groups, each case with its expected outcome (exit status and a message):
 A. the text step (step 4, the Python of check-original-linkage.sh, extracted from the script, so
    the controls test the code that runs), on copies of the unmodified-source and committed
    translations with one edit: the binder rule XD2(a) (`let`, `let mut`, `have`, named argument
    `(x :=`, structure-instance fields; a value, a type or an application before `:=` stays a
    lookup) and the instance rule XD2(b), with its head compared as a token stream (YD2, review
    finding MR1: a rewrapped head passes; a changed, split or joined token, a token moved into or
    out of a `--` comment, white space changed inside a string literal, a rewrapped head without
    a self-reference, or a rewrapped head that stays `def`, fails);
 B. compare_env.py on the dumps and Widen.lean results of the run, edited: the instance exception
    of step 5 and the TR4 rule (definitionally equal, or projected by nothing);
 C. Widen.lean end to end on a synthetic translation built with make_env.py (three environments
    as in step 5): a committed-only field that is definitionally equal (passes), one that differs
    but is projected by nothing (passes), and ones projected by a definition of env0, by a `match`
    of env0, and by a hand-written external model only (each fails).
 D. the text step again, on copies with an edited External template: the allowance of the
    SDK blocks of SDK_EXTERNAL of check-original-linkage.sh accepts exactly those three blocks, of
    the opaque types InputRequest (human decision QD1, 2026-11-29), PromptRoute (human decision
    PRRD2, 2026-12-15) and Extensions (human decision MHD2, 2026-12-05), in Aeneas's order; it
    refuses another SDK type, a fourth SDK block, the blocks without InputRequest or without
    Extensions, Extensions before InputRequest, the InputRequest or the Extensions block with
    another type or other source lines or in the functions template, and a block of the opaque SDK
    type ToolRoute (human decision TRRD2, 2026-12-14), which no unmodified-source start point
    reaches; and the PromptRoute block missing, with other source lines, with another type, after
    Extensions, or in the functions template;
 E. the Charon settings check of scripts/aeneas-translate.sh (extracted from the script), on
    synthetic translation.json files: the impl start points `{impl Trait for Type}::method` (human
    decision QD2, 2026-11-29: implpath, the trait arguments dropped, nested ones included; exactly
    one local function) pass for one impl (a closure below its method is no second hit, a fn-type
    trait argument with `->` is normalised) and fail for two impls of the trait for the type (also
    when one has a fn-type argument), for a non-local function only, for another type, for a type
    with arguments and for another method; the impl glob `{impl Trait for _}::method` (IMPL_MULTI,
    decision BD2; B30 of content.rs: no Charon pattern names the impl for `()`) passes for exactly
    its listed impls and fails with a further impl of the trait, with a listed impl missing or not
    local, and for a `for _` pattern not listed in IMPL_MULTI; an impl pattern with a type listed in
    IMPL_MULTI (V01-V10 of mrtr.rs: Charon's --start-from refuses trait arguments) passes for
    exactly its listed impls and fails with a further or a missing impl.
 F. the linkage environment of make_env.py (human decision OD3, 2026-12-03: `autoImplicit =
    false`, `opaque F32 : Type` and `opaque F64 : Type` in the template used as TypesExternal): the
    committed translation with F32 swapped for F64 in the field `cost_priority` of
    ModelPreferences and in its setter fails step 5, and with an undeclared type name in that field
    fails to build.
Since human decision ID2 (2026-12-02), group A also holds eight negative cases of the SDK
forwarding-instance rule of step 4 (a committed-only SDK trait instance, every field `f := P.f`,
`@[reducible]` the only line between docstring and `def`, the docstring closed only at the end of
its last line and with no nested `/-`; reviews IT1, K10); the unedited run is its positive case.
Since the transport cycle (decision TRD6, 2026-12-09), group A also holds the cases of the
`http` instances: the derived `Eq` of `HeaderName` with a changed shared field, from another
version of `http` or from another line of `name.rs` (refused; review TT2-a-6), and the `Debug` of
`http::Error`, copied to both sides (accepted), with
a committed-only field (refused: only the three derived `HeaderName` instances are std-like) and so
with its Source on the derive line of `HeaderName` (refused by the name rule).
Since translation patch 30 (human decision PAD3, 2026-12-25, signed off by PAD12), group A also
holds the `mutual`/`end` frame of the committed mutually recursive groups: a group left open, a
doubled `mutual` and an `end` with no `mutual` (each refused), and, since human decision PAD6
(2026-12-25, signed off by PAD12), a closed `mutual`/`end` pair in Types.lean (refused: only
Funs.lean may have the frame); group B caps the `partial_fixpoint` entries at eleven and the recExt
entries at thirteen.
Exit 0 iff every case has its expected outcome."""
import json, os, re, shutil, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LIN = os.path.join(ROOT, "scripts", "linkage")
if len(sys.argv) != 3:
    sys.exit(__doc__)
LK, CTL = (os.path.realpath(a) for a in sys.argv[1:])
for d in (LK, CTL):
    if d == ROOT or d.startswith(ROOT + os.sep) or ROOT.startswith(d + os.sep) or d in ("/", os.path.realpath(os.path.expanduser("~"))):
        sys.exit(f"[controls] error: {d} must lie outside the repository and not contain it")
if os.path.exists(CTL) and os.listdir(CTL) and not os.path.isfile(os.path.join(CTL, ".rmcp-linkage-controls")):
    sys.exit(f"[controls] error: {CTL} is not empty and has no marker .rmcp-linkage-controls")
os.makedirs(CTL, exist_ok=True)
open(os.path.join(CTL, ".rmcp-linkage-controls"), "w").close()
for need in ("out/Rmcp/Funs.lean", "env0/dump.jsonl", "env1/dump.jsonl", "instance-fields.json",
             "widen-export.json", "widen-committed.json"):
    if not os.path.isfile(os.path.join(LK, need)):
        sys.exit(f"[controls] error: {LK}/{need} missing (run scripts/check-original-linkage.sh first)")

def fresh(name):
    d = os.path.join(CTL, name)
    if os.path.isdir(d):
        shutil.rmtree(d)   # below CTL, which carries the marker
    os.makedirs(d)
    return d

results = []
def report(group, name, ok, detail):
    results.append(ok)
    print(f"[controls] {'PASS' if ok else 'FAIL'} {group} {name}: {detail}")

def outcome(r, expect):
    out = r.stdout + r.stderr
    ok = (r.returncode != 0) == (expect is not None) and (expect is None or expect in out)
    last = out.strip().splitlines()[-1][:200] if out.strip() else ""
    return ok, f"exit {r.returncode}; {last}"

# ---------------------------------------------------------------------------------------------
# A. Text step.
script = open(os.path.join(ROOT, "scripts", "check-original-linkage.sh"), encoding="utf-8").read()
m = re.search(r'^python3 -I - "\$SCR/out/Rmcp" "\$ROOT/formal/translation/Rmcp" "\$SCR/instance-fields.json" <<\'PY\'\n(.*?)^PY$',
              script, re.S | re.M)
if not m:
    sys.exit("[controls] error: the step-4 Python of check-original-linkage.sh was not found")
step4 = os.path.join(CTL, "step4.py")
open(step4, "w", encoding="utf-8").write(m.group(1))
FILES = ("Funs.lean", "Types.lean", "FunsExternal_Template.lean", "TypesExternal_Template.lean")
UNMOD, COMM = os.path.join(LK, "out", "Rmcp"), os.path.join(ROOT, "formal", "translation", "Rmcp")

def text_case(name, sides, old, new, expect):
    d = fresh("text-" + name)
    for side, src in (("unmod", UNMOD), ("comm", COMM)):
        os.makedirs(os.path.join(d, side))
        for f in FILES:
            shutil.copy(os.path.join(src, f), os.path.join(d, side, f))
    # SIDES: the sides edited with OLD -> NEW, or a dict {side: (old, new)} of per-side edits, or
    # {side: [(old, new), ...]} of several edits of one side, applied in order. An edit is of
    # Funs.lean, or (file, old, new) of another of FILES.
    edits = sides if isinstance(sides, dict) else {side: (old, new) for side in sides}
    for side, pairs in edits.items():
        for e in (pairs if isinstance(pairs, list) else [pairs]):
            f, o, w = e if len(e) == 3 else ("Funs.lean",) + tuple(e)
            p = os.path.join(d, side, f)
            s = open(p, encoding="utf-8").read()
            if s.count(o) != 1:
                report("A", name, False, f"the edited text occurs {s.count(o)} times in the {side} {f}")
                return
            open(p, "w", encoding="utf-8").write(s.replace(o, w))
    r = subprocess.run([sys.executable, "-I", step4, os.path.join(d, "unmod"), os.path.join(d, "comm"),
                        os.path.join(d, "w.json")], capture_output=True, text=True)
    report("A", name, *outcome(r, expect))

X34 = "def model.elicitation_schema.EnumSchemaBuilderMultiSelect.single_select"
X34B = X34 + """
  (self : model.elicitation_schema.EnumSchemaBuilder
  model.elicitation_schema.MultiSelect) :
  Result (model.elicitation_schema.EnumSchemaBuilder
    model.elicitation_schema.SingleSelect)
  := do
  ok
    {
      enum_values := self.enum_values,
      titled := self.titled,
      title := self.title,
      description := self.description,
      enum_titles := self.enum_titles,
      min_items := none,"""
OK_LINE = "  := do\n  ok\n    {\n      enum_values"
def body(line):
    """X34 with LINE inserted before its `ok` (both sides edited: the blocks stay equal)."""
    return X34B.replace(OK_LINE, "  := do\n" + line + "\n  ok\n    {\n      enum_values")
SHADOW = "`min_items` in model.elicitation_schema.EnumSchemaBuilderMultiSelect.single_select may resolve"
BOTH = ("unmod", "comm")
text_case("positive (unedited translations)", (), X34, X34, None)
# XD2(a): field names of a structure instance (the real X34) are no lookups; a value is.
text_case("a value shadowed", ("comm",), X34,
          "def model.elicitation_schema.EnumSchemaBuilderMultiSelect.none : Nat := 0\n\n" + X34,
          "`none` in model.elicitation_schema.EnumSchemaBuilderMultiSelect.single_select may resolve")
text_case("a field value changed", ("comm",), X34B, X34B.replace("min_items := none,", "min_items := self.min_items,"),
          "DIFFERS in committed Funs.lean: model.elicitation_schema.EnumSchemaBuilderMultiSelect.single_select")
text_case("a let type", ("unmod",), X34B, body("  let y : min_items := 0"), SHADOW)
text_case("a brace with a colon", ("unmod",), X34B,
          X34B.replace("    {\n      enum_values", "    {\n      x : Nat\n      enum_values"),
          "may resolve to the committed-only declaration")
# XD2(a), review finding TR10: the `let mut`, `have` and named-argument branches.
text_case("a let mut binder", BOTH, X34B, body("  let mut min_items := 0"), None)
text_case("a have binder", BOTH, X34B, body("  have min_items := 0"), None)
text_case("a have type", BOTH, X34B, body("  have h : min_items := 0"), SHADOW)
text_case("a have value", BOTH, X34B, body("  have y := min_items"), SHADOW)
text_case("a named argument", BOTH, X34B, body("  let y ← core.option.Option.unwrap_or (min_items := none) none"), None)
text_case("a named argument value", BOTH, X34B, body("  let y ← core.option.Option.unwrap_or (x := min_items) none"), SHADOW)
text_case("an application before :=", BOTH, X34B, body("  let y ← core.option.Option.unwrap_or (f min_items := none) none"), SHADOW)
text_case("a named argument inside a brace", BOTH, X34B, body("  let y ← f { x := g (min_items := none) }"), None)
text_case("a dotted name in binder position", BOTH, X34B, body("  have model.elicitation_schema.EnumSchemaBuilderMultiSelect.min_items := 0"),
          "may resolve to the committed-only declaration `model.elicitation_schema.EnumSchemaBuilderMultiSelect.min_items`")
# XD2(b): std trait instances.
text_case("b shared field changed", ("comm",),
          "  partialEqInst := Str.Insts.CoreCmpPartialEqStr\n  assert_fields_are_eq :=",
          "  partialEqInst := alloc.string.String.Insts.CoreCmpPartialEqString\n  assert_fields_are_eq :=",
          "DIFFERS in committed Funs.lean: Str.Insts.CoreCmpEq")
text_case("b field only in the unmodified block", ("comm",),
          "  partialEqInst := alloc.string.String.Insts.CoreCmpPartialEqString\n  assert_fields_are_eq :=",
          "  assert_fields_are_eq :=", "DIFFERS in committed Funs.lean: alloc.string.String.Insts.CoreCmpEq")
text_case("b impl_def without a self-reference", ("comm",),
          "def alloc.string.String.Insts.CoreCmpEq : core.cmp.Eq String := {",
          "impl_def alloc.string.String.Insts.CoreCmpEq : core.cmp.Eq String := {",
          "DIFFERS in committed Funs.lean: alloc.string.String.Insts.CoreCmpEq")
text_case("b instance type changed", ("comm",),
          "impl_def Str.Insts.CoreCmpEq : core.cmp.Eq Str := {",
          "impl_def Str.Insts.CoreCmpEq : core.cmp.Eq String := {",
          "DIFFERS in committed Funs.lean: Str.Insts.CoreCmpEq")
# YD2: the head of an instance that becomes `impl_def` is compared token-wise (lex; the committed
# translation has one: `impl_def alloc.string.String.Insts.CoreCmpPartialOrdString :` breaks its
# line before the type, the unmodified `def` after `core.cmp.PartialOrd`).
PORD = "  core.cmp.PartialOrd String String := {\n  partialEqInst := alloc.string.String.Insts.CoreCmpPartialEqString\n  partial_cmp := alloc.string.String.Insts.CoreCmpPartialOrdString.partial_cmp\n  lt :="
text_case("b impl_def head rewrapped", ("comm",),
          "impl_def Str.Insts.CoreCmpEq : core.cmp.Eq Str := {",
          "impl_def Str.Insts.CoreCmpEq :\n  core.cmp.Eq Str\n  := {", None)
text_case("b rewrapped head with a changed token", ("comm",), PORD,
          PORD.replace("PartialOrd String String", "PartialOrd String Str", 1),
          "DIFFERS in committed Funs.lean: alloc.string.String.Insts.CoreCmpPartialOrdString")
text_case("b rewrapped head with a split token", ("comm",), PORD,
          PORD.replace("core.cmp.PartialOrd String", "core.cmp.Partial Ord String", 1),
          "DIFFERS in committed Funs.lean: alloc.string.String.Insts.CoreCmpPartialOrdString")
text_case("b rewrapped head with joined tokens", ("comm",), PORD,
          PORD.replace("PartialOrd String String", "PartialOrd StringString", 1),
          "DIFFERS in committed Funs.lean: alloc.string.String.Insts.CoreCmpPartialOrdString")
text_case("b rewrapped impl_def head without a self-reference", ("comm",),
          "def alloc.string.String.Insts.CoreCmpEq : core.cmp.Eq String := {",
          "impl_def alloc.string.String.Insts.CoreCmpEq :\n  core.cmp.Eq String := {",
          "DIFFERS in committed Funs.lean: alloc.string.String.Insts.CoreCmpEq")
text_case("b rewrapped head that stays def", ("comm",),
          "def alloc.string.String.Insts.CoreCmpEq : core.cmp.Eq String := {",
          "def alloc.string.String.Insts.CoreCmpEq :\n  core.cmp.Eq String := {",
          "DIFFERS in committed Funs.lean: alloc.string.String.Insts.CoreCmpEq")
# MR1: comments are dropped and string literals compared exactly. The same head text up to white
# space, but the comment boundary moved so that a type argument falls into the comment, fails; so
# does white space changed inside the `rust_trait_impl` string. Since the ORIGINAL I03
# ProtocolVersion::has_initialize (its `<` adds `lt` to the PartialOrd instances), the PartialOrd
# instance of String is `impl_def` on both sides, so the two comment cases use the Ord instance of
# String, `def` on the unmodified side and `impl_def` on the committed side (decision ID2,
# 2026-12-02). Since the ORIGINAL transport targets (scope M, 2026-12-08) the Ord instance of
# String sets `min` on both sides and is `impl_def` on both; the cases (and the shared-field,
# type and rewrap cases above) use the Eq instance of str, which is still `def` on the unmodified
# side and `impl_def` on the committed side.
UHEAD = "def Str.Insts.CoreCmpEq : core.cmp.Eq Str := {"
CHEAD = "impl_def Str.Insts.CoreCmpEq : core.cmp.Eq Str := {"
text_case("b comment moved across a token boundary", {
              "unmod": (UHEAD, UHEAD.replace("core.cmp.Eq Str", "core.cmp.Eq -- c\n  Str")),
              "comm": (CHEAD, CHEAD.replace("core.cmp.Eq Str", "core.cmp.Eq -- c Str\n "))},
          None, None, "DIFFERS in committed Funs.lean: Str.Insts.CoreCmpEq")
text_case("b comment kept at its token boundary", {
              "unmod": (UHEAD, UHEAD.replace("core.cmp.Eq Str", "core.cmp.Eq -- c\n  Str")),
              "comm": (CHEAD, CHEAD.replace("core.cmp.Eq Str", "core.cmp.Eq -- c\n  Str"))},
          None, None, None)
ILIT = '"core::cmp::PartialOrd<alloc::string::String, alloc::string::String>"]\nimpl_def'
text_case("b white space changed inside a string literal", ("comm",), ILIT,
          ILIT.replace("String, alloc", "String,  alloc"),
          "DIFFERS in committed Funs.lean: alloc.string.String.Insts.CoreCmpPartialOrdString")
# The derived instances of the pinned `http` crate are compared as the std ones (transport cycle,
# translation patch 23: the `Eq` of `HeaderName` has `assert_fields_are_eq` on the committed side
# only); a changed shared field, or the block from another version of the crate, still differs.
HEQ = "  partialEqInst := http.header.name.HeaderName.Insts.CoreCmpPartialEqHeaderName\n  assert_fields_are_eq :="
text_case("b http instance shared field changed", ("comm",), HEQ,
          HEQ.replace("CoreCmpPartialEqHeaderName\n", "CoreCmpEq\n", 1),
          "DIFFERS in committed Funs.lean: http.header.name.HeaderName.Insts.CoreCmpEq")
text_case("b http instance from another crate version", ("comm",),
          "http-1.6.0/src/header/name.rs', lines 32:16-32:18",
          "http-1.6.1/src/header/name.rs', lines 32:16-32:18",
          "DIFFERS in committed Funs.lean: http.header.name.HeaderName.Insts.CoreCmpEq")
# The same block from another line of the pinned name.rs: HTTP_SRC fixes the file and the line of
# the derive, not only the crate version (review TT2-a-6).
text_case("b http instance from another line", ("comm",),
          "http-1.6.0/src/header/name.rs', lines 32:16-32:18",
          "http-1.6.0/src/header/name.rs', lines 33:16-33:18",
          "DIFFERS in committed Funs.lean: http.header.name.HeaderName.Insts.CoreCmpEq")
# Human decision TRD6 (2026-12-09): only the three derived `HeaderName` instances (HTTP_DERIVED, by
# exact name) of the pinned http sources are std-like. Any other instance block of http, here the
# `Debug` of `http::Error`, with a field only the committed side sets, differs; also when its
# Source is moved to the derive line of `HeaderName` (the name rule alone refuses it). The `Debug`
# instance, its `fmt` and the type `http::Error` are committed-only (patch 23 reaches them), so the
# cases copy the three committed blocks into the unmodified side first (then they name nothing
# committed-only); the positive twin checks that the copy alone passes.
def comm_block(fname, start):
    """The block of the committed FNAME that starts with START ("" if there is none: the edit then
    changes nothing that refuses, and the refusing cases fail, fail-closed)."""
    t = open(os.path.join(COMM, fname), encoding="utf-8").read()
    i = t.find(start)
    return t[i:t.index("\n\n", i)] if i >= 0 else ""
def insert_before(fname, start, anchor):
    return (fname, anchor, comm_block(fname, start) + "\n\n" + anchor)
HDBG_COPY = [
    insert_before("Funs.lean",
                  "/-- Trait implementation: [http::error::{impl core::fmt::Debug for http::error::Error}]",
                  "/-- Trait implementation: [http::header::name::{impl core::cmp::PartialEq<"),
    insert_before("FunsExternal_Template.lean",
                  "/-- [http::error::{impl core::fmt::Debug for http::error::Error}::fmt]",
                  "/-- [core::hash::impls::{impl core::hash::Hash for str}::hash]:"),
    insert_before("TypesExternal_Template.lean", "/-- [http::error::Error]\n",
                  "/-- [http::header::name::HeaderName]\n")]
HDBG = "  fmt := http.error.Error.Insts.CoreFmtDebug.fmt\n}"
HDBG_EXTRA = (HDBG, HDBG.replace("\n}", "\n  extra := http.error.Error.Insts.CoreFmtDebug.fmt\n}", 1))
HDBG_SRC = ("http-1.6.0/src/error.rs', lines 34:0-34:25",
            "http-1.6.0/src/header/name.rs', lines 32:0-32:25")
text_case("b http::Error Debug on both sides (accepted)", {"unmod": HDBG_COPY}, None, None, None)
text_case("b http::Error Debug with a committed-only field",
          {"unmod": HDBG_COPY, "comm": [HDBG_EXTRA]}, None, None,
          "DIFFERS in committed Funs.lean: http.error.Error.Insts.CoreFmtDebug")
text_case("b http::Error Debug at the HeaderName derive line, committed-only field",
          {"unmod": HDBG_COPY + [HDBG_SRC], "comm": [HDBG_SRC, HDBG_EXTRA]}, None, None,
          "DIFFERS in committed Funs.lean: http.error.Error.Insts.CoreFmtDebug")
# A committed-only std trait instance whose field function an unmodified block names. Since the
# ORIGINAL Z05 SubscriptionFilter::supported_by (which passes the Clone instance of String to the
# Clone of Vec) that instance is translated on both sides; the cases restore the earlier situation:
# the unmodified side loses the instance block, and both sides pass the instance built from its
# function instead (the Z05 block stays equal), so unmodified blocks name only the function.
SCLONE = """/-- Trait implementation: [alloc::string::{impl core::clone::Clone for alloc::string::String}]
    Source: '/rustc/library/alloc/src/string.rs', lines 2432:0-2432:21
    Name pattern: [core::clone::Clone<alloc::string::String>] -/
@[reducible, rust_trait_impl "core::clone::Clone<alloc::string::String>"]
def alloc.string.String.Insts.CoreCloneClone : core.clone.Clone String := {
  clone := alloc.string.String.Insts.CoreCloneClone.clone
}

"""
Z05REF = ("    alloc.string.String.Insts.CoreCloneClone) c.resource_subscriptions",
          "    (core.clone.Clone.mk alloc.string.String.Insts.CoreCloneClone.clone))\n    c.resource_subscriptions")
SFIELD = ("  clone := alloc.string.String.Insts.CoreCloneClone.clone\n}",
          "  clone := alloc.string.String.Insts.CoreCmpOrd.cmp\n}")
text_case("b committed-only instance field naming the same function",
          {"unmod": [(SCLONE, ""), Z05REF], "comm": [Z05REF]}, None, None, None)
text_case("b committed-only instance field naming another function",
          {"unmod": [(SCLONE, ""), Z05REF], "comm": [Z05REF, SFIELD]}, None, None,
          "may resolve to the committed-only declaration `alloc.string.String.Insts.CoreCloneClone`")
# A committed-only SDK trait instance whose every field forwards to its own function (human
# decision ID2, 2026-12-02): since patch 17 (I17 passes the derived `Default` instance of
# `MetaObject` to `Option::get_or_insert_default`) that instance block is in the committed
# translation only, while the ORIGINAL `Default` of `RequestMetaObject` and `NotificationMetaObject`
# name its function. The unedited run is the positive case; each edit below makes the instance no
# longer forward exactly or leaves the Aeneas layout (a stacked attribute line: review IT1).
MINST = """@[reducible]
def model.meta.MetaObject.Insts.CoreDefaultDefault : core.default.Default
  model.meta.MetaObject := {
  default := model.meta.MetaObject.Insts.CoreDefaultDefault.default
}"""
MSHADOW = "may resolve to the committed-only declaration `model.meta.MetaObject.Insts.CoreDefaultDefault`"
text_case("b SDK instance field naming another function", ("comm",), MINST,
          MINST.replace("  default := model.meta.MetaObject.Insts.CoreDefaultDefault.default",
                        "  default := model.meta.RequestMetaObject.Insts.CoreDefaultDefault.default"),
          MSHADOW)
text_case("b SDK instance with another attribute", ("comm",), MINST,
          MINST.replace("@[reducible]\n", "@[reducible, simp]\n"), MSHADOW)
text_case("b SDK instance with a stacked attribute line", ("comm",), MINST,
          MINST.replace("@[reducible]\n", "@[instance]\n@[reducible]\n"), MSHADOW)
text_case("b SDK instance with a field that does not forward", ("comm",), MINST,
          MINST.replace("CoreDefaultDefault.default\n}", "CoreDefaultDefault.default\n  extra := 0\n}"),
          MSHADOW)
text_case("b SDK instance field naming a longer name", ("comm",), MINST,
          MINST.replace("  default := model.meta.MetaObject.Insts.CoreDefaultDefault.default",
                        "  default := model.meta.MetaObject.Insts.CoreDefaultDefault.default.x"),
          MSHADOW)
# The docstring must close at the end of the line before `@[reducible]` and nowhere before, and
# open no nested `/-` (review K10). Each case below is refused by exactly one clause of
# sdk_forwarding_instance (only the last adds a `/-`): an attribute line after the
# docstring that ends in ` -/` (a `-/` on an earlier line), a `-/` inside the last docstring line
# (a line comment after the docstring on its line), and a nested `/-` in the docstring.
MDOC = ("rmcp::model::meta::MetaObject}]\n    Source: 'crates/rmcp/src/model/meta.rs', "
        "lines 244:47-244:54 -/\n@[reducible]\n")
text_case("b SDK instance with a line ending in -/ after its docstring", ("comm",), MDOC,
          MDOC.replace(" -/\n@[reducible]\n", " -/\n@[instance] -- x -/\n@[reducible]\n"), MSHADOW)
text_case("b SDK instance docstring closed inside its last line", ("comm",), MDOC,
          MDOC.replace(" -/\n@[reducible]\n", " -/ -- x -/\n@[reducible]\n"), MSHADOW)
text_case("b SDK instance docstring with a nested comment", ("comm",), MDOC,
          MDOC.replace("MetaObject}]\n", "MetaObject}] /- x\n"), MSHADOW)
# The `mutual` and `end` blocks of the mutually recursive groups of translation patch 30 (human
# decision PAD3, 2026-12-25, signed off by PAD12): the unedited run is the positive case; a group
# left open, a doubled `mutual` and an `end` with no `mutual` are refused.
MFRAME = "do not alternate and close"
MEND = "partial_fixpoint\n\nend\n\n/-- [rmcp::transport::common::mcp_headers::property_annotations]"
MOPEN = "\n\nmutual\n\n/-- [rmcp::transport::common::mcp_headers::has_off_chain_annotation]"
MVAL = "\n\n/-- [rmcp::transport::common::mcp_headers::value_at]"
text_case("a mutual group left open", ("comm",), MEND,
          MEND.replace("partial_fixpoint\n\nend\n\n", "partial_fixpoint\n\n"), MFRAME)
text_case("a doubled mutual", ("comm",), MOPEN, MOPEN.replace("\n\nmutual\n\n", "\n\nmutual\n\nmutual\n\n"),
          MFRAME)
text_case("an end with no mutual", ("comm",), MVAL, "\n\nend" + MVAL, MFRAME)
# Only Funs.lean may have the frame (human decision PAD6, 2026-12-25, signed off by PAD12; review
# finding T1-a5 of the patch-30 translation round 1): a closed `mutual`/`end` pair around a block of
# Types.lean is a header block the unmodified source does not have.
MPHANTOM = "def core.marker.PhantomData (T : Type _) := Unit\n\n"
MPDOC = "\n\n/-- [core::marker::PhantomData]"
text_case("a mutual group in Types.lean", {"comm": [
          ("Types.lean", MPDOC, "\n\nmutual" + MPDOC), ("Types.lean", MPHANTOM, MPHANTOM + "end\n\n")]},
          None, None,
          "has a header block the unmodified source does not have: 'mutual'")

# ---------------------------------------------------------------------------------------------
# B. compare_env.py on the run's dumps and Widen.lean results.
CMP = os.path.join(LIN, "compare_env.py")
D0, D1 = os.path.join(LK, "env0", "dump.jsonl"), os.path.join(LK, "env1", "dump.jsonl")
W = json.load(open(os.path.join(LK, "instance-fields.json")))
E = json.load(open(os.path.join(LK, "widen-export.json")))
C = json.load(open(os.path.join(LK, "widen-committed.json")))
lines1 = open(D1, encoding="utf-8").read().splitlines()
# Since the ORIGINAL transport targets the Ord instance of String is equal on both sides; the
# cases use its PartialOrd instance, whose `le` only the committed side sets (`partial_cmp` is
# shared, `gt` set on neither side).
ORD, EQ = "rmcp.alloc.string.String.Insts.CoreCmpPartialOrdString", "rmcp.alloc.string.String.Insts.CoreCmpEq"

def dump_edit(field):
    out = []
    for l in lines1:
        o = json.loads(l)
        if o.get("c") == ORD:
            sp = o["spine"]; i = sp["nparams"] + sp["fields"].index(field)
            sp["args"][i] += " changed"; o["body"] = "changed " + o["body"]
            l = json.dumps(o)
        out.append(l)
    return out

def cmp_case(name, d1, w, e, c, expect, also=None):
    d = fresh("cmp-" + name.replace(" ", "-"))
    p1 = os.path.join(d, "d1.jsonl")
    open(p1, "w").write("\n".join(d1) + "\n")
    args = [D0, p1]
    for x, fn in ((w, "w.json"), (e, "e.json"), (c, "c.json")):
        if x is None:
            break
        json.dump(x, open(os.path.join(d, fn), "w")); args.append(os.path.join(d, fn))
    r = subprocess.run([sys.executable, "-I", CMP] + args, capture_output=True, text=True)
    ok, detail = outcome(r, expect)
    if also and also not in r.stdout + r.stderr:
        ok, detail = False, f"missing {also!r}; " + detail
    report("B", name, ok, detail)

def with_c(f, **kv):
    c = json.loads(json.dumps(C)); c[ORD][f].update(kv); return c
def with_e(f, **kv):
    e = json.loads(json.dumps(E)); e[ORD][f].update(kv); return e
cmp_case("positive (the run)", lines1, W, E, C, None, "6 std trait instance(s) equal up to committed-only fields")
cmp_case("no instance list", lines1, {}, None, None, f"{ORD}: body differs")
cmp_case("shared field partial_cmp changed", dump_edit("partial_cmp"), W, E, C, f"{ORD}: body differs")
cmp_case("listed field le changed", dump_edit("le"), W, E, C, None)
cmp_case("wrong field listed", lines1, {**W, ORD: ["gt"]}, E, C, f"{ORD}: body differs")
cmp_case("unknown instance listed", lines1, {**W, "rmcp.no.such.Inst": ["x"]}, E, C, "no constant")
# TR4: the committed-only fields.
cmp_case("TR4 results missing", lines1, W, None, None, "have no Widen.lean results")
cmp_case("TR4 results incomplete", lines1, W, {ORD: E[ORD]}, C, "results cover")
# `le` is projected in the run (by the Ord instances of env0 and an external model); the case
# removes both projections.
cmp_case("TR4 not defeq, projected by nothing", lines1, W,
         with_e("le", env0_projectors={"count": 0, "first": []}),
         with_c("le", defeq=False, reason="control", ext_projectors={"count": 0, "first": []}),
         None, "no definition of env0 or of the external models projects")
# The external projections are zeroed (review TT1-a-1), so the case tests the env0 rule alone.
cmp_case("TR4 not defeq, projected in env0", lines1, W,
         with_e("le", env0_projectors={"count": 1, "first": ["rmcp.control"]}),
         with_c("le", defeq=False, reason="control", ext_projectors={"count": 0, "first": []}),
         "is not definitionally equal")
cmp_case("TR4 not defeq, projected by an external model", lines1, W,
         with_e("le", env0_projectors={"count": 0, "first": []}),
         with_c("le", defeq=False, reason="control", ext_projectors={"count": 2, "first": ["ExtModel.control"]}),
         "is not definitionally equal")
# The verdict is set explicitly, so that the case tests the rule and not the run (the run's
# verdict for `le` is definitionally equal, projected by the Ord instances and an external model).
cmp_case("TR4 defeq, projected (accepted)", lines1, W,
         with_e("le", env0_projectors={"count": 1, "first": ["rmcp.control"]}),
         with_c("le", defeq=True, reason=""), None, "definitionally equal to the default")
cmp_case("TR4 index differs", lines1, W, with_e("le", index=4), C, "structure or field index differs")
# Extension counts (review HST2-a-2, HST2-b-1): GROW_OK and the GROW_MAX caps of the approved
# `partial_fixpoint` definitions (decision HSD2; ten of translation patch 30, human decision PAD3,
# signed off by PAD12); a twelfth one, a fourteenth recExt entry, a well-founded recursion, or one
# in Types fails.
def ext_edit(module, ext, n):
    out, hit = [], False
    for l in lines1:
        o = json.loads(l)
        if o.get("module") == module and o.get("ext") == ext:
            o["n"], hit = n, True; l = json.dumps(o)
        out.append(l)
    return out if hit else out + [json.dumps({"ext": ext, "module": module, "n": n})]
PF, FM = "Lean.Elab.PartialFixpoint.eqnInfoExt", "Rmcp.Funs"
cmp_case("a twelfth partial_fixpoint", ext_edit(FM, PF, 12), W, E, C, f"exports 12 entries of {PF}")
cmp_case("a fourteenth recExt entry", ext_edit(FM, "recExt", 14), W, E, C, "exports 14 entries of recExt")
cmp_case("a WF recursion", ext_edit(FM, "Lean.Elab.WF.eqnInfoExt", 1), W, E, C,
         "exports 1 entries of Lean.Elab.WF.eqnInfoExt")
cmp_case("a partial_fixpoint in Types", ext_edit("Rmcp.Types", PF, 1), W, E, C,
         f"Rmcp.Types exports 1 entries of {PF}")

# ---------------------------------------------------------------------------------------------
# C. Widen.lean end to end on a synthetic translation.
HEAD = "module\npublic import Aeneas\n{imports}@[expose] public section\nopen Aeneas Aeneas.Std Result\n\nnamespace rmcp\n\n"
TYPES_EXT = HEAD.format(imports="") + "\n\n".join(
    f"structure S{k} where\n  a : Nat\n  f{k} : Nat → Result Nat := fun x => ok x" for k in range(1, 6)) + "\n\nend rmcp\n"
TYPES = HEAD.format(imports="public import Rmcp.TypesExternal\n") + "end rmcp\n"
FUNS_EXT_TEMPLATE = HEAD.format(imports="public import Rmcp.Types\n") + "end rmcp\n"
# The hand-written external models: one projects S4.f4.
FUNS_EXT_MODELS = HEAD.format(imports="public import Rmcp.Types\n") + \
    "def model4 (s : S4) : Result Nat := s.f4 0\n\nend rmcp\n"
USES = ("def uses3 (s : S3) : Result Nat := s.f3 1\n\n"
        "def uses5 (s : S5) : Nat := match s with\n  | { a := a, f5 := _ } => a\n\n")
def funs(committed):
    """Instances inst1..inst5; COMMITTED is the set of k whose field f<k> the committed side sets
    (inst1: `ok (x + 0)`, definitionally `ok x`; the others: `ok (x + 1)`)."""
    out = HEAD.format(imports="public import Rmcp.Types\npublic import Rmcp.FunsExternal\n") + USES
    for k in range(1, 6):
        v = f", f{k} := fun x => ok (x + {0 if k == 1 else 1})" if k in committed else ""
        out += f"def inst{k} : S{k} := {{ a := {k}{v} }}\n\n"
    return out + "end rmcp\n"

def build(name, funs_text, funs_ext):
    d = os.path.join(CTL, "syn-" + name)
    if os.path.isdir(d):
        shutil.rmtree(d)   # below CTL, which carries the marker
    src = fresh("syn-src-" + name)
    for fn, t in (("Types.lean", TYPES), ("Funs.lean", funs_text), ("TypesExternal.lean", TYPES_EXT),
                  ("FunsExternal.lean", funs_ext)):
        open(os.path.join(src, fn), "w").write(t)
    subprocess.run([sys.executable, "-I", os.path.join(LIN, "make_env.py"), ROOT, d] +
                   [os.path.join(src, f) for f in ("Types.lean", "Funs.lean", "TypesExternal.lean", "FunsExternal.lean")],
                   check=True)
    r = subprocess.run(["lake", "build", "Rmcp"], cwd=d, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"[controls] error: synthetic environment {name} does not build:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return d

def lean_run(env, *args):
    subprocess.run(["lake", "env", "lean", "--run", os.path.join(LIN, args[0])] + list(args[1:]),
                   cwd=env, check=True)

ENV0 = []
def synthetic(name, committed, expect, present, absent=()):
    if not ENV0:
        ENV0.append(build("env0", funs(set()), FUNS_EXT_TEMPLATE))
    e0 = ENV0[0]
    e1 = build(name + "-env1", funs(committed), FUNS_EXT_TEMPLATE)
    e2 = build(name + "-env2", funs(committed), FUNS_EXT_MODELS)
    d = fresh("syn-run-" + name)
    fields = {f"rmcp.inst{k}": [f"f{k}"] for k in sorted(committed)}
    fp, ep, cp = (os.path.join(d, x) for x in ("fields.json", "export.json", "committed.json"))
    json.dump(fields, open(fp, "w"))
    for env, out in ((e0, "d0.jsonl"), (e1, "d1.jsonl")):
        lean_run(env, "Dump.lean", os.path.join(d, out))
    lean_run(e0, "Widen.lean", "export", fp, ep)
    lean_run(e2, "Widen.lean", "committed", ep, cp)
    r = subprocess.run([sys.executable, "-I", CMP, os.path.join(d, "d0.jsonl"), os.path.join(d, "d1.jsonl"), fp, ep, cp],
                       capture_output=True, text=True)
    out = r.stdout + r.stderr
    ok, detail = outcome(r, expect)
    miss = [p for p in present if p not in out] + [p for p in absent if p in out]
    if miss:
        ok, detail = False, f"output lacks or has {miss}; " + detail
    report("C", name, ok, detail)

synthetic("first", {1, 2, 3, 4, 5}, "elaborated difference",
          ["rmcp.inst1.f1: the committed value is definitionally equal",
           "rmcp.inst2.f2: the committed value differs from the default",
           "rmcp.inst3.f3: the committed value is not definitionally equal to the default of the unmodified side (not definitionally equal) and rmcp.S3.f3 is projected by 1 definition(s) of env0 ['rmcp.uses3']",
           "rmcp.inst4.f4: the committed value is not definitionally equal to the default of the unmodified side (not definitionally equal) and rmcp.S4.f4 is projected by 0 definition(s) of env0 [] and 1 of the external models ['rmcp.model4']",
           "rmcp.inst5.f5: the committed value is not definitionally equal"],
          ["rmcp.inst1.f1: the committed value is not", "rmcp.inst2.f2: the committed value is not"])
synthetic("positive", {1, 2}, None,
          ["rmcp.inst1.f1: the committed value is definitionally equal",
           "rmcp.inst2.f2: the committed value differs from the default",
           "2 std trait instance(s) equal up to committed-only fields"])

# ---------------------------------------------------------------------------------------------
# D. The InputRequest (QD1), PromptRoute (PRRD2) and Extensions (MHD2) template allowance, on the
# text step of group A.
def tmpl_case(name, edits, expect):
    """EDITS: (file, old, new) applied to both sides (the blocks stay equal, so only the SDK
    template check can fail), or (file, old, new, side) applied to that side only ("unmod" or
    "comm"; for a block whose `Source:` lines differ between the sides, decision PRRD2)."""
    d = fresh("tmpl-" + name)
    for side, src in (("unmod", UNMOD), ("comm", COMM)):
        os.makedirs(os.path.join(d, side))
        for f in FILES:
            shutil.copy(os.path.join(src, f), os.path.join(d, side, f))
        for f, o, w, *only in edits:
            if only and only[0] != side:
                continue
            p = os.path.join(d, side, f)
            t = open(p, encoding="utf-8").read()
            if t.count(o) != 1:
                report("D", name, False, f"the edited text occurs {t.count(o)} times in the {side} {f}")
                return
            open(p, "w", encoding="utf-8").write(t.replace(o, w))
    r = subprocess.run([sys.executable, "-I", step4, os.path.join(d, "unmod"), os.path.join(d, "comm"),
                        os.path.join(d, "w.json")], capture_output=True, text=True)
    report("D", name, *outcome(r, expect))

TX, FX = "TypesExternal_Template.lean", "FunsExternal_Template.lean"
IRB = ("/-- [rmcp::model::mrtr::InputRequest]\n    Source: 'crates/rmcp/src/model/mrtr.rs', lines "
       "66:0-73:1\n    Visibility: public -/\naxiom model.mrtr.InputRequest : Type\n")
SDKX = "declares an SDK item as external"
tmpl_case("the Extensions, PromptRoute and InputRequest blocks accepted", [], None)
tmpl_case("another SDK type refused", [(TX, IRB, IRB.replace("InputRequest", "InputResponse"))], SDKX)
tmpl_case("a fourth SDK block refused", [(TX, IRB, IRB + "\n" + IRB.replace("mrtr::InputRequest",
          "task::Task").replace("mrtr.InputRequest", "task.Task").replace("mrtr.rs", "task.rs"))], SDKX)
tmpl_case("the block with another type refused", [(TX, IRB, IRB.replace(": Type\n", ": Type → Type\n"))],
          SDKX)
tmpl_case("the block with other source lines refused", [(TX, IRB, IRB.replace("73:1", "74:1"))], SDKX)
tmpl_case("the block in the functions template refused",
          [(TX, IRB + "\n", ""), (FX, "open rmcp\n", "open rmcp\n\n" + IRB)], FX + " of the unmodified source " + SDKX)
# Human decision MHD2 (2026-12-05): an allowed block, of the opaque type Extensions, last
# in the template (Aeneas's order since the HS start points, human decision HSD4 of 2026-12-07;
# first before).
EXB = ("/-- [rmcp::model::extension::Extensions]\n    Source: 'crates/rmcp/src/model/extension.rs', "
       "lines 43:0-47:1\n    Visibility: public -/\naxiom model.extension.Extensions : Type\n")
tmpl_case("the blocks without InputRequest refused", [(TX, IRB + "\n", "")], SDKX)
tmpl_case("the blocks without Extensions refused", [(TX, EXB + "\n", "")], SDKX)
tmpl_case("the Extensions block with other source lines refused", [(TX, EXB, EXB.replace("47:1", "48:1"))],
          SDKX)
tmpl_case("the Extensions block with another type refused",
          [(TX, EXB, EXB.replace(": Type\n", ": Type → Type\n"))], SDKX)
# The InputRequest and Extensions blocks are not adjacent in the committed template since patch 25
# (the blocks of the patch-added prim::Notifier, of ToolRoute, opaque by decision TRRD2, and,
# since patch 26, of PromptRoute lie between them), so the move is written as two edits:
# the Extensions block removed, then put before InputRequest (the three blocks out of order).
tmpl_case("the Extensions block before InputRequest refused",
          [(TX, EXB + "\n", ""), (TX, IRB, EXB + "\n" + IRB)], SDKX)
tmpl_case("the Extensions block in the functions template refused",
          [(TX, EXB + "\n", ""), (FX, "open rmcp\n", "open rmcp\n\n" + EXB)], FX + " of the unmodified source " + SDKX)
# Human decision TRRD2 (2026-12-14, translation patch 25): ToolRoute is an opaque SDK type
# (SDK_OPAQUE of check-original-linkage.sh), but no start point of the unmodified-source run reaches
# it, so its block is not allowed there (SDK_EXTERNAL): the block Aeneas emits for it from the
# unmodified source (handler/server/router/tool.rs lines 159:0-163:1), added before InputRequest
# on both sides of the types template, is refused, and the refusal names tool.rs (review TUa,
# round 2: after InputRequest the refusal named mrtr.rs, as for any third block).
TRB = ("/-- [rmcp::handler::server::router::tool::ToolRoute]\n    Source: "
       "'crates/rmcp/src/handler/server/router/tool.rs', lines 159:0-163:1\n    Visibility: public -/\n"
       "axiom handler.server.router.tool.ToolRoute (S : Type _) : Type\n")
tmpl_case("a ToolRoute block refused", [(TX, IRB, TRB + "\n" + IRB)],
          SDKX + " ('crates/rmcp/src/handler/server/router/tool.rs')")
# Human decision HVD2 (2026-12-17, patch 27, signed off by HVD6): prim::SharedSessionStore is a
# type of the patched copy only (hunk D; the module prim of tower.rs), so the template of the
# unmodified source can hold no block for it: one added before InputRequest on both sides is refused,
# and the refusal names tower.rs.
SSB = ("/-- [rmcp::transport::streamable_http_server::tower::prim::SharedSessionStore]\n    Source: "
       "'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 274:4-274:75\n    Visibility: public -/\n"
       "axiom transport.streamable_http_server.tower.prim.SharedSessionStore : Type\n")
tmpl_case("a SharedSessionStore block refused", [(TX, IRB, SSB + "\n" + IRB)],
          SDKX + " ('crates/rmcp/src/transport/streamable_http_server/tower.rs')")
# Human decisions PHD2 and PHD3 (2026-12-18, the PH hunks of patch 27, in review): the prim
# functions of the PH hunks (here prim::request_meta of hunk M, the `_meta` read through Extensions,
# its block as in the committed functions template) exist in the patched copy only, so the functions
# template of the unmodified source can hold no block for them: one added after `open rmcp` on both
# sides is refused, and the refusal names tower.rs.
RMB = ("/-- [rmcp::transport::streamable_http_server::tower::prim::request_meta]:\n    Source: "
       "'crates/rmcp/src/transport/streamable_http_server/tower.rs', lines 373:4-378:5 -/\n"
       "axiom transport.streamable_http_server.tower.prim.request_meta\n"
       "  : model.ClientRequest → Result model.meta.RequestMetaObject\n")
tmpl_case("a prim::request_meta block in the functions template refused",
          [(FX, "open rmcp\n", "open rmcp\n\n" + RMB)],
          FX + " of the unmodified source " + SDKX + " ('crates/rmcp/src/transport/streamable_http_server/tower.rs')")
# Human decisions EMD3 and EMD4 (2026-12-21, translation patch 28, in review): the module prim of
# enterprise.rs (hunk S1; here prim::split_space_set, its block as in the committed functions
# template) exists in the patched copy only, so the functions template of the unmodified source can
# hold no block for it: one added after `open rmcp` on both sides is refused, and the refusal names
# enterprise.rs.
EPB = ("/-- [rmcp::transport::auth::enterprise::prim::split_space_set]:\n    Source: "
       "'crates/rmcp/src/transport/auth/enterprise.rs', lines 829:4-831:5 -/\n"
       "axiom transport.auth.enterprise.prim.split_space_set\n  :\n"
       "  Str → Result (std.collections.hash.set.HashSet Str\n"
       "    std.hash.random.RandomState alloc.alloc.Global)\n")
tmpl_case("a prim::split_space_set block of enterprise.rs in the functions template refused",
          [(FX, "open rmcp\n", "open rmcp\n\n" + EPB)],
          FX + " of the unmodified source " + SDKX + " ('crates/rmcp/src/transport/auth/enterprise.rs')")
# Human decision SCD4 (2026-12-23, translation patch 29, in review; nine functions, SCD6): the
# module prim of skill_catalog.rs (called by hunks P1, U1, T1, M1 and C1; here prim::percent_byte
# of hunk U1, its block as in the functions template of the patched translation) exists in the
# patched copy only, so the functions template of the unmodified source can hold no block for it:
# one added after `open rmcp` on both sides is refused, and the refusal names skill_catalog.rs.
SCB = ("/-- [rmcp::handler::server::skill_catalog::prim::percent_byte]:\n    Source: "
       "'crates/rmcp/src/handler/server/skill_catalog.rs', lines 806:4-808:5 -/\n"
       "axiom handler.server.skill_catalog.prim.percent_byte : Std.U8 → Result String\n")
tmpl_case("a prim::percent_byte block of skill_catalog.rs in the functions template refused",
          [(FX, "open rmcp\n", "open rmcp\n\n" + SCB)],
          FX + " of the unmodified source " + SDKX + " ('crates/rmcp/src/handler/server/skill_catalog.rs')")
# Human decision PRRD2 (2026-12-15, translation patch 26): PromptRoute is an opaque SDK type
# (SDK_OPAQUE) that the ORIGINAL targets PRR01, PRR02, PRR05, PRR06 and PRR12 reach, so its
# abstract-type block (handler/server/router/prompt.rs lines 10:0-14:1 of the unmodified source) is
# the third block of SDK_EXTERNAL, between InputRequest and Extensions; in the committed types
# template it is not next to Extensions. The cases "the blocks without InputRequest" and "the
# blocks without Extensions" above leave the PromptRoute block with the remaining one (refused).
# Each case below changes the PromptRoute block alone, on each side its own block (the committed
# block cites the lines of the patched copy, 28:0-32:1), and is refused.
def prb(lines):
    return ("/-- [rmcp::handler::server::router::prompt::PromptRoute]\n    Source: "
            f"'crates/rmcp/src/handler/server/router/prompt.rs', lines {lines}\n    Visibility: public -/\n"
            "axiom handler.server.router.prompt.PromptRoute (S : Type _) : Type\n")
PRB, PRBC = prb("10:0-14:1"), prb("28:0-32:1")
def both(f, edit):
    """The edit EDIT(block) of each side's own PromptRoute block in file F."""
    return [(f, PRB, edit(PRB), "unmod"), (f, PRBC, edit(PRBC), "comm")]
tmpl_case("the PromptRoute block missing refused",
          [(TX, PRB + "\n", "", "unmod"), (TX, PRBC + "\n", "", "comm")], SDKX)
tmpl_case("the PromptRoute block with other source lines refused",
          [(TX, PRB, PRB.replace("14:1", "15:1"), "unmod"), (TX, PRBC, PRBC.replace("32:1", "33:1"), "comm")],
          SDKX)
tmpl_case("the PromptRoute block with another type refused",
          both(TX, lambda b: b.replace(" (S : Type _) : Type\n", " : Type\n")), SDKX)
tmpl_case("the PromptRoute block after Extensions refused",
          [(TX, PRB + "\n", "", "unmod"), (TX, EXB, EXB + "\n" + PRB, "unmod"),
           (TX, PRBC + "\n", "", "comm"), (TX, EXB, EXB + "\n" + PRBC, "comm")], SDKX)
tmpl_case("the PromptRoute block in the functions template refused",
          [(TX, PRB + "\n", "", "unmod"), (FX, "open rmcp\n", "open rmcp\n\n" + PRB, "unmod"),
           (TX, PRBC + "\n", "", "comm"), (FX, "open rmcp\n", "open rmcp\n\n" + PRBC, "comm")],
          FX + " of the unmodified source " + SDKX)

# ---------------------------------------------------------------------------------------------
# E. The impl start points of the Charon settings check (QD2), on synthetic translations.
tr_script = open(os.path.join(ROOT, "scripts", "aeneas-translate.sh"), encoding="utf-8").read()
m = re.search(r'^python3 -I - "\$OUT/translation.json" "\$meta" <<\'PY\' .*?\n(.*?)^PY$', tr_script,
              re.S | re.M)
if not m:
    sys.exit("[controls] error: the settings-check Python of aeneas-translate.sh was not found")
settings = os.path.join(CTL, "settings.py")
open(settings, "w", encoding="utf-8").write(m.group(1))

def impl_case(name, functions, start, expect):
    """FUNCTIONS: (rust_name, is_local) of bodied functions; START: the start_from list."""
    d = fresh("impl-" + name)
    tj = os.path.join(d, "translation.json")
    json.dump({"functions": [{"rust_name": n, "is_local": loc, "is_opaque": False}
                             for n, loc in functions]}, open(tj, "w"))
    meta = json.dumps({"start_from": start, "exclude": ["serde"], "opaque": ["zeroize"],
                       "hide_marker_traits": True})
    r = subprocess.run([sys.executable, "-I", settings, tj, meta], capture_output=True, text=True)
    report("E", name, *outcome(r, expect))

FROM = "rmcp::m::{impl core::convert::From<rmcp::m::A> for rmcp::m::B}::from"
PFROM = "{impl core::convert::From for rmcp::m::B}::from"
TRY = ("rmcp::m::{impl core::convert::TryFrom<alloc::vec::Vec<rmcp::m::A<u8, u16>>, "
       "alloc::string::String> for rmcp::m::B}::try_from")
PTRY = "{impl core::convert::TryFrom for rmcp::m::B}::try_from"
impl_case("one impl", [(FROM, True)], [PFROM], None)
impl_case("nested trait arguments", [(TRY, True)], [PTRY], None)
impl_case("a closure below the method", [(TRY, True), (TRY + "::{closure}", True)], [PTRY], None)
impl_case("two impls for the type", [(FROM, True), (FROM.replace("m::A>", "m::C>"), True)], [PFROM],
          "matches 2 local functions")
impl_case("a non-local function only", [(FROM, False)], [PFROM], "matches 0 local functions")
impl_case("another type", [(FROM, True)], [PFROM.replace("m::B}", "m::C}")], "matches no translated item")
impl_case("a type with arguments", [(FROM.replace("m::B}", "m::B<u8>}"), True)], [PFROM],
          "matches no translated item")
impl_case("another method", [(FROM, True)], [PFROM.replace("::from", "::into")],
          "matches no translated item")
# QR1: the `>` of a fn type's `->` in a trait argument closes no bracket.
FNARG = "rmcp::m::{impl core::convert::From<fn(u8) -> u8> for rmcp::m::B}::from"
impl_case("a fn-type trait argument", [(FNARG, True)], [PFROM], None)
impl_case("a fn-type trait argument beside another impl", [(FROM, True), (FNARG, True)], [PFROM],
          "matches 2 local functions")
# IMPL_MULTI (B30): `{impl Trait for _}::method` names exactly the listed impls' methods.
IC = "rmcp::model::content::{impl rmcp::model::content::IntoContents for %s}::into_contents"
PIC = "{impl rmcp::model::content::IntoContents for _}::into_contents"
ICS = [IC % t for t in ("()", "alloc::string::String", "rmcp::model::content::ContentBlock")]
impl_case("the IMPL_MULTI impls", [(n, True) for n in ICS], [PIC], None)
impl_case("the IMPL_MULTI impls with a closure below one", [(n, True) for n in ICS]
          + [(ICS[0] + "::{closure}", True)], [PIC], None)
impl_case("an IMPL_MULTI impl more", [(n, True) for n in ICS] + [(IC % "alloc::vec::Vec<u8>", True)],
          [PIC], "(impl pattern) matches [")
impl_case("an IMPL_MULTI impl missing", [(n, True) for n in ICS[1:]], [PIC],
          "(impl pattern) matches [")
impl_case("an IMPL_MULTI impl not local", [(ICS[0], False)] + [(n, True) for n in ICS[1:]], [PIC],
          "(impl pattern) matches [")
impl_case("a `for _` pattern not in IMPL_MULTI", [(FROM, True)],
          ["{impl core::convert::From for _}::from"], "matches no translated item")
# IMPL_MULTI with a type (V01-V10 of mrtr.rs): `{impl Trait for Type}::method` names exactly the
# listed impls of the trait for the type, which differ only in their trait arguments.
GP = "rmcp::model::mrtr::{impl core::convert::From<%s> for rmcp::model::mrtr::GetPromptResponse}::from"
PGP = "{impl core::convert::From for rmcp::model::mrtr::GetPromptResponse}::from"
GPS = [GP % a for a in ("rmcp::model::GetPromptResult", "rmcp::model::mrtr::InputRequiredResult")]
impl_case("the IMPL_MULTI impls of one type", [(n, True) for n in GPS], [PGP], None)
impl_case("an IMPL_MULTI impl of one type more", [(n, True) for n in GPS]
          + [(GP % "rmcp::model::CallToolResult", True)], [PGP], "(impl pattern) matches [")
impl_case("an IMPL_MULTI impl of one type missing", [(GPS[0], True)], [PGP],
          "(impl pattern) matches [")
# The ServerResult entry lists impls of two modules (V03, V07, V10 in mrtr.rs, the 20 ts_union!
# impls in model.rs): the module prefix of an impl is ignored when it is compared with the pattern,
# but each listed name, module included, must match exactly (review finding VT1a-3).
SR, MR = "rmcp::model::ServerResult", "rmcp::model::mrtr::"
SRF = "%s::{impl core::convert::From<%s> for rmcp::model::ServerResult}::from"
PSR = "{impl core::convert::From for rmcp::model::ServerResult}::from"
SRS = ([SRF % ("rmcp::model::mrtr", MR + t) for t in
        ("CallToolResponse", "GetPromptResponse", "ReadResourceResponse")]
       + [SRF % ("rmcp::model", a) for a in (
           "rmcp::model::DiscoverResult", "rmcp::model::InitializeResult",
           "rmcp::model::CompleteResult", "rmcp::model::GetPromptResult",
           "rmcp::model::ListPromptsResult", "rmcp::model::ListResourcesResult",
           "rmcp::model::ListResourceTemplatesResult", "rmcp::model::ReadResourceResult",
           "rmcp::model::SubscriptionsListenResult", "rmcp::model::ListToolsResult",
           "rmcp::model::ListSkillsResult", "rmcp::model::skill::GetSkillResult",
           "rmcp::model::ElicitResult", "rmcp::model::task::CreateTaskResult",
           "rmcp::model::task::GetTaskResult", "rmcp::model::CallToolResult",
           MR + "InputRequiredResult", "rmcp::model::task::TaskAckResult",
           "rmcp::model::EmptyObject", "rmcp::model::CustomResult")])
impl_case("the IMPL_MULTI impls of one type in two modules", [(n, True) for n in SRS], [PSR], None)
impl_case("an IMPL_MULTI impl of one type in another module",
          [(SRS[0].replace("rmcp::model::mrtr::{", "rmcp::model::{"), True)]
          + [(n, True) for n in SRS[1:]], [PSR], "(impl pattern) matches [")

# ---------------------------------------------------------------------------------------------
# F. The linkage environment of make_env.py (human decision OD3, 2026-12-03): `autoImplicit =
# false` and the root declarations `opaque F32 : Type`, `opaque F64 : Type` appended to the template
# used as TypesExternal. The committed translation, edited, built as step 5 builds env1 and
# compared with the run's env0 dump: F32 swapped for F64 in the field `cost_priority` of
# ModelPreferences and in its setter must fail step 5; an undeclared type name in that field must
# fail to build (it would be bound implicitly without `autoImplicit = false`).
TR = os.path.join(ROOT, "formal", "translation", "Rmcp")
def f32_case(name, edits, expect_build_failure, expect):
    d = os.path.join(CTL, "f32-" + name)
    if os.path.isdir(d):
        shutil.rmtree(d)   # below CTL, which carries the marker
    src = fresh("f32-src-" + name)
    for fn in ("Types.lean", "Funs.lean", "TypesExternal_Template.lean", "FunsExternal_Template.lean"):
        t = open(os.path.join(TR, fn), encoding="utf-8").read()
        for f_, old, new in edits:
            if f_ == fn:
                if t.count(old) != 1:
                    report("F", name, False, f"the edited text occurs {t.count(old)} times in {fn}")
                    return
                t = t.replace(old, new)
        open(os.path.join(src, fn), "w", encoding="utf-8").write(t)
    subprocess.run([sys.executable, "-I", os.path.join(LIN, "make_env.py"), ROOT, d] +
                   [os.path.join(src, f) for f in ("Types.lean", "Funs.lean", "TypesExternal_Template.lean",
                                                   "FunsExternal_Template.lean")], check=True)
    subprocess.run([sys.executable, "-I", os.path.join(LIN, "repair_template.py"),
                    os.path.join(d, "src", "Rmcp", "FunsExternal.lean")], check=True, capture_output=True)
    b = subprocess.run(["lake", "build", "Rmcp"], cwd=d, capture_output=True, text=True)
    if expect_build_failure is not None:
        out = b.stdout + b.stderr
        ok = b.returncode != 0 and expect_build_failure in out
        report("F", name, ok, f"build exit {b.returncode}" + ("" if ok else f"; lacks {expect_build_failure!r}"))
        return
    if b.returncode != 0:
        report("F", name, False, f"build exit {b.returncode}: {(b.stdout + b.stderr)[-300:]}")
        return
    dump = os.path.join(d, "dump.jsonl")
    lean_run(d, "Dump.lean", dump)
    r = subprocess.run([sys.executable, "-I", CMP, os.path.join(LK, "env0", "dump.jsonl"), dump,
                        os.path.join(LK, "instance-fields.json"), os.path.join(LK, "widen-export.json"),
                        os.path.join(LK, "widen-committed.json")], capture_output=True, text=True)
    report("F", name, *outcome(r, expect))

f32_case("F32 swapped for F64 in a field and its setter",
         [("Types.lean", "  cost_priority : Option F32\n", "  cost_priority : Option F64\n"),
          ("Funs.lean", "(self : model.ModelPreferences) (cost_priority : F32) :",
           "(self : model.ModelPreferences) (cost_priority : F64) :")],
         None, "elaborated difference")
f32_case("an undeclared type name in a field",
         [("Types.lean", "  cost_priority : Option F32\n", "  cost_priority : Option F16\n")],
         "Unknown identifier `F16`", None)

n_ok = sum(results)
print(f"[controls] {n_ok} of {len(results)} cases have their expected outcome")
sys.exit(0 if n_ok == len(results) else 1)
