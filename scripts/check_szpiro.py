"""Build and audit SzpiroRationals, optionally comparing the original project 10 declarations."""
import argparse
import csv
from pathlib import Path
import re
import subprocess
import sys

import inventory
from check_abc import check_reference, declarations

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "data" / "szpiro-rationals.tsv"
PROJECT = "project-10"

# Replay order. P.M07174, P.M71087 and P.M24050 are the imports of P.M44073.
MODULES = ["P.M07174", "P.M71087", "P.M24050", "P.M44073",
           "P.M86726", "P.M72165", "P.M15763", "P.M63382"]
# Every declaration of these modules must appear in the table.
COMPLETE = ["P.M86726", "P.M72165", "P.M15763", "P.M63382"]
# Partial module: only lines 16–19 of P.M75345 are replayed, after the modules above, in the
# namespace and with the open command of that module (its lines 12 and 14). Those four lines
# use only replayed declarations. The rest of P.M75345 needs imports outside this replay.
PARTIAL = "P.M75345"
PARTIAL_LINES = (16, 19)
PARTIAL_SCOPE = {12: "namespace w387988", 14: "open w351061 Real"}
SOURCES = MODULES + [PARTIAL]

# The theorem with no source declaration, checked by the axiom audit only.
COMPOSITIONS = ["explicitInvariantPowerBound_of_abcInequality"]

# Compiled in this order with `lake env lean`, as for LogGrowth and PrimeIntervals. A library
# entry in lakefile.toml would change the fingerprint of every recorded edition build.
FILES = ["SzpiroRationals/Basic.lean", "SzpiroRationals/GcdScaledAbc.lean",
         "SzpiroRationals/PrimitivePairs.lean", "SzpiroRationals/MinimalScale.lean",
         "SzpiroRationals/InvariantBound.lean", "SzpiroRationals.lean"]

RANGE = re.compile(r"-- Project 10 · (P\.M\d+) · lines (\d+)–(\d+)")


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


def check_source_side(rows, sources):
    indexes = {m: declarations(m, source_index(sources[m])) for m in SOURCES}
    seen = set()
    for row in rows:
        module, line = row["source_module"], row["source_line"]
        check_reference(indexes[module], module, line, row["kind"], row["source_name"])
        if (module, line) in seen:
            raise SystemExit(f"Repeated source {module}:{line}")
        seen.add((module, line))
    a, b = PARTIAL_LINES
    if any(m == PARTIAL and not a <= int(line) <= b for m, line in seen):
        raise SystemExit(f"{PARTIAL} rows must lie in lines {a}–{b}")
    expected = {(m, line) for m in COMPLETE for line in indexes[m]}
    if missing := expected - seen:
        raise SystemExit(f"Unmapped declarations in complete modules: {sorted(missing)}")


def partial_text(source):
    """Lines 16–19 of P.M75345 inside the namespace and open command of that module."""
    lines = source.splitlines()
    for number, expected in PARTIAL_SCOPE.items():
        if lines[number - 1] != expected:
            raise SystemExit(f"{PARTIAL}:{number}: expected {expected!r}")
    a, b = PARTIAL_LINES
    body = replay_text("\n".join(lines[a - 1:b]))
    return "\n".join([PARTIAL_SCOPE[12], PARTIAL_SCOPE[14], "", body, "", "end w387988", ""])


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
    if source.isDefinition then
      definitions := definitions + 1
      unless ← isDefEq (mkConst source.name) (mkConst b) do
        throwError "Different values for {a} and {b}"
  logInfo m!"Matched {pairs.size} declaration types and {definitions} definition values"
"""


def theorem_names(rows):
    names = [r["reading_name"] for r in rows if r["kind"] in ("theorem", "lemma")]
    return names + [f"SzpiroRationals.{name}" for name in COMPOSITIONS]


def build():
    subprocess.run(["lake", "build", "RationalAbc.Reduction"], cwd=ROOT, check=True)
    for file in FILES:
        olean = ROOT / ".lake/build/lib/lean" / Path(file).with_suffix(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["lake", "env", "lean", "-o", str(olean), file], cwd=ROOT, check=True)


def comparison(directory):
    sources = {}
    rows = table_rows()
    check_reading_side(rows)
    names = ", ".join(f"``{name}" for name in theorem_names(rows))
    code = "import SzpiroRationals\nimport Lean\n" + AUDIT.replace("NAMES", names)
    if directory:
        wanted = [r for r in inventory.indexed_rows()
                  if r["project"] == PROJECT and r["module"] in SOURCES]
        sources = {r["module"]: s.decode("utf-8")
                   for r, s in inventory.verified_sources(directory, wanted)}
        check_source_side(rows, sources)
        pairs = ",\n    ".join(f"(`{r['source_name']}, `{r['reading_name']})" for r in rows)
        code = "\n".join([
            "import Mathlib",
            code,
            "set_option autoImplicit false",
            "set_option relaxedAutoImplicit false",
            "set_option maxSynthPendingDepth 3",
            *(replay_text(sources[m]) for m in MODULES),
            partial_text(sources[PARTIAL]),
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
        print(f"Replayed {len(MODULES)} project 10 modules and lines {PARTIAL_LINES[0]}–"
              f"{PARTIAL_LINES[1]} of {PARTIAL}, and compared {len(table_rows())} declarations.")
    else:
        print(f"Checked {len(table_rows())} table rows. Pass the directory containing archive 10 to compare.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
