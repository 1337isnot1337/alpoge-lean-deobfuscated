"""Build and audit SzpiroRationals, optionally comparing the original project 10 declarations."""
import argparse
import csv
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

import inventory
from inventory import strip_comments
from check_abc import check_reference, declarations

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "data" / "szpiro-rationals.tsv"
PROJECT = "project-10"

# Replayed in full, in this order. P.M07174, P.M71087 and P.M24050 are the imports of P.M44073.
MODULES = ["P.M07174", "P.M71087", "P.M24050", "P.M44073",
           "P.M86726", "P.M72165", "P.M15763", "P.M63382"]
# Replayed in full after the excerpts below, whose declarations they use.
LATE_MODULES = ["P.M15595", "P.M93117", "P.M47223", "P.M45237", "P.M21472", "P.M16585"]
# Replayed in full after the late excerpts below: P.M75345 uses w022911 (P.M74234, lines 58–60).
FINAL_MODULES = ["P.M75345"]
# Every declaration of these modules must appear in the table.
COMPLETE = ["P.M86726", "P.M72165", "P.M15763", "P.M63382", "P.M15595", "P.M93117",
            "P.M47223", "P.M45237", "P.M21472", "P.M16585", "P.M75345"]

# Excerpts: line ranges replayed after MODULES (after LATE_MODULES for those marked `late`), in
# the namespace and with the open commands of their module. `scope` maps a source line number to
# the expected text and the command emitted in the replay. The excerpts use only replayed
# declarations; the rest of each module needs imports outside this replay.
# - P.M66928, lines 14–15: the size root. The rest of the module is not used. Line 11 also opens
#   w439130.w759970, which is not part of this replay and is not used by lines 14–15.
# - P.M22568: the nine definitions used by P.M45237, P.M21472, P.M16585, P.M74488, P.M74234 and
#   P.M47790 (line 47). The rest of the module is not used.
# - P.M72228, lines 13–78: the conductor. Lines 80–94 are not used.
# - P.M47790, P.M38960 and P.M60503: the statements of the conductor comparison. Line 9 of
#   P.M38960 also opens w387988.w304991, which is not part of this replay and is not used by
#   lines 64–67. Lines 24–41 of P.M47790: the Tamagawa product and the Tamagawa bound; lines
#   43–48: the three bounds in terms of the conductor.
# - P.M17286, line 8: the statement proved by P.M75345, lines 63–97. Line 10 needs P.M47790,
#   lines 50–56, which use declarations outside this replay.
# - P.M22359, lines 85–86: the statement of the divisor bound proved in P.M47223. The rest of
#   the module needs imports outside this replay.
# - P.M74488, lines 54–58: the composition of the steps of the analytic bound. The rest of the
#   module is not used.
# - P.M74234, lines 58–60: its application, replayed after LATE_MODULES, whose theorems it uses.
#   The rest of the module needs imports outside this replay.
EXCERPTS = [
    dict(module="P.M66928", ranges=[(14, 15)], end="end w387988",
         scope={9: ("namespace w387988",) * 2,
                11: ("open w351061 w439130.w759970 Real Module NumberField Height UpperHalfPlane "
                     "CongruenceSubgroup",
                     "open w351061 Real Module NumberField Height UpperHalfPlane CongruenceSubgroup"),
                12: ("open scoped MatrixGroups ModularForm Classical",) * 2}),
    dict(module="P.M22568",
         ranges=[(10, 11), (13, 13), (23, 23), (25, 26), (81, 85), (89, 90), (92, 93), (95, 95),
                 (187, 188)], end="end w387988",
         scope={6: ("namespace w387988",) * 2,
                8: ("open w351061 IsDedekindDomain NumberField Real Module MeasureTheory",) * 2}),
    dict(module="P.M72228", ranges=[(13, 78)], end="end w387988.w007212",
         scope={9: ("namespace w387988.w007212",) * 2, 11: ("open WeierstrassCurve",) * 2}),
    dict(module="P.M47790", ranges=[(16, 22), (24, 41), (43, 48), (58, 65)], end="end w387988",
         scope={7: ("namespace w387988",) * 2,
                9: ("open w351061 w387988.w007212 Real WeierstrassCurve CongruenceSubgroup",) * 2,
                10: ("open scoped Classical",) * 2}),
    dict(module="P.M17286", ranges=[(8, 8)], end="end w387988",
         scope={6: ("namespace w387988",) * 2}),
    dict(module="P.M38960", ranges=[(64, 67)], end="end w387988.w007212",
         scope={7: ("namespace w387988.w007212",) * 2,
                9: ("open w351061 w387988.w304991 WeierstrassCurve",
                    "open w351061 WeierstrassCurve")}),
    dict(module="P.M60503", ranges=[(55, 64)], end="end w387988",
         scope={7: ("namespace w387988",) * 2, 9: ("open w387988.w007212 WeierstrassCurve",) * 2}),
    dict(module="P.M22359", ranges=[(85, 86)], end="end w387988",
         scope={7: ("namespace w387988",) * 2,
                9: ("open w351061 IsDedekindDomain NumberField Real Module",) * 2}),
    dict(module="P.M74488", ranges=[(54, 58)], end="end w387988",
         scope={6: ("namespace w387988",) * 2, 8: ("open w351061",) * 2}),
    dict(module="P.M74234", ranges=[(58, 60)], end="end w387988", late=True,
         scope={35: ("namespace w387988",) * 2}),
]
EXCERPT_MODULES = [e["module"] for e in EXCERPTS]
SOURCES = MODULES + EXCERPT_MODULES + LATE_MODULES + FINAL_MODULES

# The Kodaira symbols are an inductive type. A second declaration in the replay would be a
# different type, so the remaining source text uses the reading type through an abbreviation,
# with the reading names for the constructors. Before that, the source inductive (P.M72228,
# lines 13–21) is checked against the reading twice:
# - as text: equal to the whole reading declaration after renaming the type and its eight
#   constructors (`shared_inductive`);
# - in Lean: replayed verbatim in the namespace `OriginalKodaira`, its declared constant is
#   compared with `KodairaSymbol` (parameters, indices, universes, flags, and the constructors
#   in order with their types after the renames; see INDUCTIVE_COMPARE).
INDUCTIVE = ("P.M72228", (13, 21), "w594332", "KodairaSymbol")
CONSTRUCTORS = {"w316087": "typeI", "w795114": "typeII", "w832021": "typeIII",
                "w312668": "typeIV", "w401001": "typeIStar", "w164508": "typeIVStar",
                "w254273": "typeIIIStar", "w977806": "typeIIStar"}
INDUCTIVE_FILE = "SzpiroRationals/Conductor.lean"
INDUCTIVE_NAMESPACE = "OriginalKodaira"
# The lines that must directly precede the reading declaration: its range comment and a
# one-line docstring. No attribute or modifier may stand between them and the header.
INDUCTIVE_RANGE_COMMENT = "-- Project 10 · P.M72228 · lines 13–21"

# Theorems with no source declaration, checked by the axiom audit only.
COMPOSITIONS = ["explicitInvariantPowerBound_of_abcInequality", "conductorComparison_of_tateData",
                "invariantBound_of_abc_of_conductor", "tamagawaProduct_le_of_abc_of_conductor",
                "faltingsHeightInt_le_log_sizeRoot"]

# Compiled in this order with `lake env lean`, as for LogGrowth and PrimeIntervals. A library
# entry in lakefile.toml would change the fingerprint of every recorded edition build.
FILES = ["SzpiroRationals/Basic.lean", "SzpiroRationals/GcdScaledAbc.lean",
         "SzpiroRationals/PrimitivePairs.lean", "SzpiroRationals/MinimalScale.lean",
         "SzpiroRationals/InvariantBound.lean", "SzpiroRationals.lean",
         # Not imported by the root module; see `comparison`.
         "SzpiroRationals/Conductor.lean", "SzpiroRationals/ExponentBounds.lean",
         "SzpiroRationals/ConductorComparison.lean", "SzpiroRationals/ConductorBound.lean",
         "SzpiroRationals/DivisorCount.lean", "SzpiroRationals/TamagawaBound.lean",
         "SzpiroRationals/CurveArea.lean", "SzpiroRationals/CubicIntegrability.lean",
         "SzpiroRationals/CurveAreaLowerBound.lean", "SzpiroRationals/FaltingsHeightIntBound.lean",
         "SzpiroRationals/AnalyticBound.lean", "SzpiroRationals/ThreeConductorBounds.lean"]

RANGE = re.compile(r"-- Project 10 · (P\.M\d+) · lines (\d+)–(\d+)")
# The example checks, which scripts/check_examples.py replays with its own record. It finds
# them with the same pattern, `directory.glob("Check*.lean")`.
EXAMPLE_PATTERN = "Check*.lean"


def uncompiled_files(paths):
    """The paths (relative to ROOT) that are neither in FILES nor example checks."""
    return sorted(p for p in paths
                  if p not in FILES and not PurePosixPath(p).match(EXAMPLE_PATTERN))


def check_compiled_files():
    """Every Lean file of the reading is compiled and audited here, other than the `Check*.lean`
    example checks, which scripts/check_examples.py handles. The guard looks at
    SzpiroRationals.lean and the files directly in SzpiroRationals/, not in subfolders."""
    present = [p.relative_to(ROOT).as_posix()
               for p in [ROOT / "SzpiroRationals.lean", *(ROOT / "SzpiroRationals").glob("*.lean")]]
    if missing := uncompiled_files(present):
        raise SystemExit(f"Lean files missing from FILES: {missing}")


def table_rows():
    with TABLE.open(encoding="utf-8") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def source_index(text):
    # The module system marks one theorem public. The declaration index expects plain commands.
    return re.sub(r"(?m)^public (theorem|lemma|def)", r"\1", text)


def check_reading_side(rows):
    """Check the reading end of each row and the source ranges written in the reading files."""
    lengths = {row["module"]: int(row["lines"]) for row in inventory.indexed_rows()
               if row["project"] == PROJECT and row["module"] in SOURCES}
    drafts, readings = {}, set()
    for row in rows:
        if row["project"] != PROJECT or row["source_module"] not in SOURCES:
            raise SystemExit(f"Unknown source in {TABLE.name}: {row['source_module']}")
        file = row["reading_file"]
        if file not in drafts:
            drafts[file] = declarations(file, (ROOT / file).read_text(encoding="utf-8"))
        check_reference(drafts[file], file, row["reading_line"], row["kind"], row["reading_name"])
        if row["reading_name"] in readings:
            raise SystemExit(f"Repeated reading declaration {row['reading_name']}")
        readings.add(row["reading_name"])
    paths = [ROOT / "SzpiroRationals.lean", *sorted((ROOT / "SzpiroRationals").glob("*.lean"))]
    for path in paths:
        for module, a, b in RANGE.findall(path.read_text(encoding="utf-8")):
            if module not in lengths or not 1 <= int(a) <= int(b) <= lengths[module]:
                raise SystemExit(f"{path.relative_to(ROOT)}: invalid source range {module} {a}–{b}")
    return readings


# A `theorem` or `lemma` command at the start of a line, after indentation, attributes written on
# the same line and modifiers.
THEOREM = re.compile(r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|nonrec|public)[ \t]+)*"
                     r"(?:theorem|lemma)[ \t]+([^\s(:{\[]+)")
SCOPE = re.compile(r"^[ \t]*(namespace|section|end)\b[ \t]*([^\s]*)")


def declared_theorems(file, text):
    """The full names of the theorems and lemmas declared in `text`, with the namespaces opened by
    `namespace` and closed by `end`. Sections are tracked so that their `end` is not taken for
    the end of a namespace."""
    scopes, names = [], []
    for number, line in enumerate(strip_comments(text).splitlines(), 1):
        if match := SCOPE.match(line):
            kind, name = match.groups()
            if kind == "namespace":
                scopes.append(("namespace", name))
            elif kind == "section":
                scopes.append(("section", name))
            elif not scopes or scopes[-1][1] != name:
                raise SystemExit(f"{file}:{number}: unexpected `{line.strip()}`")
            else:
                scopes.pop()
        elif match := THEOREM.match(line):
            name = match.group(1)
            if name.startswith("_root_."):
                names.append(name[len("_root_."):])
            else:
                prefix = [n for kind, n in scopes if kind == "namespace"]
                names.append(".".join([*prefix, name]))
    return names


def check_audit_coverage(rows):
    """Every `theorem` or `lemma` command of the compiled files that THEOREM recognizes is audited:
    its full name has a row or is listed in COMPOSITIONS."""
    audited = set(theorem_names(rows))
    for file in FILES:
        for name in declared_theorems(file, (ROOT / file).read_text(encoding="utf-8")):
            if name not in audited:
                raise SystemExit(f"{file}: {name} is neither in {TABLE.name} nor in COMPOSITIONS")


def check_source_side(rows, sources):
    indexes = {m: declarations(m, source_index(sources[m])) for m in SOURCES}
    seen = set()
    for row in rows:
        module, line = row["source_module"], row["source_line"]
        check_reference(indexes[module], module, line, row["kind"], row["source_name"])
        if (module, line) in seen:
            raise SystemExit(f"Repeated source {module}:{line}")
        seen.add((module, line))
    for excerpt in EXCERPTS:
        module, ranges = excerpt["module"], excerpt["ranges"]
        if any(m == module and not any(a <= int(line) <= b for a, b in ranges)
               for m, line in seen):
            raise SystemExit(f"{module} rows must lie in lines {ranges}")
    expected = {(m, line) for m in COMPLETE for line in indexes[m]}
    if missing := expected - seen:
        raise SystemExit(f"Unmapped declarations in complete modules: {sorted(missing)}")


def rename_constructors(text):
    """Use the reading names of the Kodaira constructors, written with a leading dot."""
    for code, name in CONSTRUCTORS.items():
        text = re.sub(rf"(?<![\w.])\.?{code}\b", "." + name, text)
    return text


def reading_inductive(text, name):
    """The reading declaration of the inductive, checked to stand alone.

    The header must be exactly `inductive NAME where`, directly preceded by a one-line docstring
    and the range comment. The declaration runs through blank lines up to the next line at
    column 0, which must start a comment; so a constructor after a blank line, an attribute or
    modifier above the header, or a `deriving` clause are part of the compared text or rejected.
    `Conductor.lean` may not contain any `attribute`, `deriving` or `instance` command or any
    `@[…]`. The rule applies to every line, comments and docstrings included, so none of them may
    use these words. Instances or attributes for the type declared in other files, or added here
    by a command without these words, are not checked."""
    lines = text.splitlines()
    mentions = [i for i, line in enumerate(lines) if re.search(rf"\binductive {name}\b", line)]
    starts = [i for i in mentions if lines[i] == f"inductive {name} where"]
    if len(mentions) != 1 or len(starts) != 1:
        raise SystemExit(f"{INDUCTIVE_FILE}: expected one line `inductive {name} where`")
    start = starts[0]
    above = lines[max(start - 2, 0):start]
    if (len(above) != 2 or above[0] != INDUCTIVE_RANGE_COMMENT
            or not (above[1].startswith("/-- ") and above[1].endswith(" -/")
                    and above[1].count("-/") == 1)):
        raise SystemExit(f"{INDUCTIVE_FILE}: {name} must follow its range comment and docstring")
    end = start + 1
    while end < len(lines) and (not lines[end] or lines[end][0].isspace()):
        end += 1
    if end < len(lines) and not lines[end].startswith(("-- ", "/--")):
        raise SystemExit(f"{INDUCTIVE_FILE}:{end + 1}: unexpected line after {name}")
    for number, line in enumerate(lines, 1):
        if re.search(r"\b(?:attribute|deriving|instance)\b|@\[", line):
            raise SystemExit(f"{INDUCTIVE_FILE}:{number}: no attribute, deriving or instance "
                             f"is allowed in this file: {line}")
    return "\n".join(lines[start:end]).rstrip("\n ")


def shared_inductive(source):
    """Check the source inductive against the reading text and return the abbreviation that
    replaces it in the rest of the replay.

    The whole declaration must be equal after renaming the type and its eight constructors."""
    _, (a, b), code, name = INDUCTIVE
    text = "\n".join(source.splitlines()[a - 1:b]).replace(code, name)
    for old, new in CONSTRUCTORS.items():
        text = re.sub(rf"\b{old}\b", new, text)
    reading = reading_inductive((ROOT / INDUCTIVE_FILE).read_text(encoding="utf-8"), name)
    if text != reading:
        raise SystemExit(f"The inductive {code} differs from {name} by more than its names")
    return f"abbrev {code} := SzpiroRationals.{name}"


def check_inductive_rows(rows):
    """The only row of kind `inductive` must be the one INDUCTIVE_COMPARE checks."""
    module, (line, _), code, name = INDUCTIVE
    found = [r for r in rows if r["kind"] == "inductive"]
    expected = [r for r in found
                if r["source_module"] == module and r["source_line"] == str(line)
                and r["source_name"].endswith(f".{code}")
                and r["reading_name"] == f"SzpiroRationals.{name}"]
    if len(found) != 1 or len(expected) != 1:
        rows_text = ", ".join(f"{r['source_module']}:{r['source_line']} {r['reading_name']}"
                              for r in found)
        raise SystemExit(f"Expected exactly one inductive row, {module}:{line} {code} -> "
                         f"SzpiroRationals.{name}; found: {rows_text or 'none'}")


def original_inductive(source):
    """The source inductive, verbatim, in a namespace of its own for the Lean comparison."""
    _, (a, b), _, _ = INDUCTIVE
    body = "\n".join(source.splitlines()[a - 1:b])
    return "\n".join([f"namespace {INDUCTIVE_NAMESPACE}", "", body, "", f"end {INDUCTIVE_NAMESPACE}", ""])


def inductive_comparison():
    _, _, code, name = INDUCTIVE
    pairs = ",\n    ".join(f"(`{INDUCTIVE_NAMESPACE}.{code}.{old}, `SzpiroRationals.{name}.{new})"
                          for old, new in CONSTRUCTORS.items())
    return (INDUCTIVE_COMPARE.replace("SOURCE", f"{INDUCTIVE_NAMESPACE}.{code}")
            .replace("READING", f"SzpiroRationals.{name}").replace("CONSTRUCTORS", pairs))


def excerpt_text(excerpt, source):
    """The excerpt inside the namespace and open commands of its module."""
    lines = source.splitlines()
    scope = []
    for number, (expected, emitted) in excerpt["scope"].items():
        if lines[number - 1] != expected:
            raise SystemExit(f"{excerpt['module']}:{number}: expected {expected!r}")
        scope.append(emitted)
    parts = []
    for a, b in excerpt["ranges"]:
        if excerpt["module"] == INDUCTIVE[0]:
            c, d = INDUCTIVE[1]
            if a != c:
                raise SystemExit(f"{INDUCTIVE[0]}: the excerpt must start with the inductive")
            parts.append(shared_inductive(source))
            a = d + 1
        parts.append(rename_constructors(replay_text("\n".join(lines[a - 1:b]))))
    return "\n".join([*scope, "", *parts, "", excerpt["end"], ""])


def replay_text(source):
    """Inline a module-system source file into a single ordinary Lean file."""
    text = re.sub(r"(?m)^(?:module|public import [\w.]+|@\[expose\] public section|public section)$",
                  "", source)
    return re.sub(r"(?m)^public (theorem|lemma|def)", r"\1", text)


AUDIT = """
open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [NAMES] do
    let axioms ← collectAxioms decl
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "{decl} depends on unexpected axioms {unexpected}"
    logInfo m!"{decl} uses {axioms}"
"""

COMPARE = """
-- Private declarations of the replayed sources carry the private prefix of this file.
open Lean Meta in
run_meta do
  let env ← getEnv
  let resolve (n : Name) : MetaM Name := do
    if env.contains n then return n
    let p := mkPrivateName env n
    if env.contains p then return p
    throwError "Unknown original declaration {n}"
  let pairs : Array (Name × Name) := #[PAIRS]
  let mut definitions : Nat := 0
  for (a, b) in pairs do
    let source ← getConstInfo (← resolve a)
    let reading ← getConstInfo b
    unless ← isDefEq source.type reading.type do
      throwError "Different types for {a} and {b}"
    -- `isDefEq` ignores binder annotations. Compare them along the binders that both types
    -- write out.
    let rec binders : Expr → Expr → Bool
      | .forallE _ _ s i, .forallE _ _ r j => i == j && binders s r
      | _, _ => true
    unless binders source.type reading.type do
      throwError "Different binder annotations for {a} and {b}"
    if source.isDefinition then
      definitions := definitions + 1
      unless ← isDefEq (mkConst source.name) (mkConst b) do
        throwError "Different values for {a} and {b}"
  logInfo m!"Matched {pairs.size} declaration types and {definitions} definition values"
"""


INDUCTIVE_COMPARE = """
-- The source inductive, replayed verbatim, against the reading inductive.
open Lean Meta in
run_meta do
  let source := `SOURCE
  let reading := `READING
  let constructors : Array (Name × Name) := #[CONSTRUCTORS]
  let .inductInfo s ← getConstInfo source | throwError "{source} is not an inductive type"
  let .inductInfo r ← getConstInfo reading | throwError "{reading} is not an inductive type"
  unless s.numParams == r.numParams && s.numIndices == r.numIndices do
    throwError "Different numbers of parameters or indices for {source} and {reading}"
  unless s.levelParams == r.levelParams do
    throwError "Different universe parameters for {source} and {reading}"
  unless s.isRec == r.isRec && s.isUnsafe == r.isUnsafe && s.isReflexive == r.isReflexive &&
      s.isNested == r.isNested && s.all.length == 1 && r.all.length == 1 do
    throwError "Different inductive flags for {source} and {reading}"
  unless s.type == r.type do
    throwError "Different types for {source} and {reading}"
  unless s.ctors.length == constructors.size && r.ctors.length == constructors.size do
    throwError "Expected {constructors.size} constructors, found {s.ctors.length} in {source} and {r.ctors.length} in {reading}"
  let rename (e : Expr) : Expr :=
    e.replace fun f => if f.isConstOf source then some (mkConst reading f.constLevels!) else none
  for i in [0:constructors.size] do
    let (a, b) := constructors[i]!
    unless s.ctors[i]! == a && r.ctors[i]! == b do
      throwError "Constructor {i}: expected {a} and {b}, found {s.ctors[i]!} and {r.ctors[i]!}"
    let ta := rename (← getConstInfo a).type
    let tb := (← getConstInfo b).type
    unless ta == tb do
      throwError "Constructor {i}: the type of {a} is {ta} after the renames, the type of {b} is {tb}"
  logInfo m!"Matched the inductive {source} with {reading} and its {constructors.size} constructors in order"
"""


def theorem_names(rows):
    names = [r["reading_name"] for r in rows if r["kind"] in ("theorem", "lemma")]
    return names + [f"SzpiroRationals.{name}" for name in COMPOSITIONS]


# The compiler's warning for a declaration that uses `sorry`. Under `pp.explicit` it names
# `sorryAx` instead.
SORRY = re.compile(r"declaration uses [`']?sorry(?:Ax)?\b")
# Options that can silence or reword that warning. The compiled files may not mention them.
WARNING_OPTIONS = re.compile(r"warn\.sorry|\bpp\.")


def check_warning_options(file, text):
    if match := WARNING_OPTIONS.search(strip_comments(text)):
        raise SystemExit(f"{file}: `{match.group(0)}` may hide the warning for sorry")


def build():
    subprocess.run(["lake", "build", "RationalAbc.Reduction"], cwd=ROOT, check=True)
    for file in FILES:
        check_warning_options(file, (ROOT / file).read_text(encoding="utf-8"))
        olean = ROOT / ".lake/build/lib/lean" / Path(file).with_suffix(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run(["lake", "env", "lean", "-o", str(olean), file], cwd=ROOT,
                                capture_output=True, text=True)
        print(result.stdout, end="")
        print(result.stderr, end="", file=sys.stderr)
        if result.returncode:
            raise subprocess.CalledProcessError(result.returncode, result.args)
        # An `example` or a declaration without a row is not in the axiom audit.
        if SORRY.search(result.stdout + result.stderr):
            raise SystemExit(f"{file} uses sorry")


def comparison(directory):
    sources = {}
    rows = table_rows()
    check_compiled_files()
    check_reading_side(rows)
    check_audit_coverage(rows)
    check_inductive_rows(rows)
    names = ", ".join(f"``{name}" for name in theorem_names(rows))
    # The root module does not import the conductor files, so that the recorded example check
    # of SzpiroRationals/CheckFromPublishedAbc.lean keeps its fingerprint. Import the file that
    # ends the chains of the other files.
    code = ("import SzpiroRationals\nimport SzpiroRationals.ThreeConductorBounds\nimport Lean\n"
            + AUDIT.replace("NAMES", names))
    if directory:
        wanted = [r for r in inventory.indexed_rows()
                  if r["project"] == PROJECT and r["module"] in SOURCES]
        sources = {r["module"]: s.decode("utf-8")
                   for r, s in inventory.verified_sources(directory, wanted)}
        check_source_side(rows, sources)
        # The inductive row is established by INDUCTIVE_COMPARE, not by `isDefEq`.
        pairs = ",\n    ".join(f"(`{r['source_name']}, `{r['reading_name']})" for r in rows
                               if r["kind"] != "inductive")
        code = "\n".join([
            "import Mathlib",
            code,
            "set_option autoImplicit false",
            "set_option relaxedAutoImplicit false",
            "set_option maxSynthPendingDepth 3",
            original_inductive(sources[INDUCTIVE[0]]),
            inductive_comparison(),
            *(replay_text(sources[m]) for m in MODULES),
            *(excerpt_text(e, sources[e["module"]]) for e in EXCERPTS if not e.get("late")),
            *(rename_constructors(replay_text(sources[m])) for m in LATE_MODULES),
            *(excerpt_text(e, sources[e["module"]]) for e in EXCERPTS if e.get("late")),
            *(replay_text(sources[m]) for m in FINAL_MODULES),
            COMPARE.replace("PAIRS", pairs),
        ])
    return code, sources


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path,
                        help="directory containing Arithmetic part 10")
    args = parser.parse_args()
    code, _ = comparison(args.directory)
    build()
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8",
                   cwd=ROOT, check=True)
    if args.directory:
        excerpts = "; ".join(e["module"] + " " + ", ".join(f"{a}–{b}" for a, b in e["ranges"])
                             for e in EXCERPTS)
        rows = table_rows()
        inductives = sum(r["kind"] == "inductive" for r in rows)
        print(f"Replayed {len(MODULES) + len(LATE_MODULES) + len(FINAL_MODULES)}"
              " project 10 modules and the excerpts "
              f"{excerpts}, compared {len(rows) - inductives} declarations with isDefEq and "
              f"{inductives} inductive declaration constructor by constructor.")
    else:
        print(f"Checked {len(table_rows())} table rows. Pass the directory containing archive 10 to compare.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
