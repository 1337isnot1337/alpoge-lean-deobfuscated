"""Re-elaborate seventeen complete lattice modules in a separate namespace."""

import csv
import re

from check_abc import ROOT, declarations
from check_local_geometry import PRELUDES, original, rename, slice_body, validate_model

FILE = "RationalAbc/LocalEstimate/GeometryLattices.lean"
TABLE = "abc-lattice-model"
READING = "RationalAbcReading.LocalGeometry"
ISOLATED = "RationalAbcReading.GeometryReplay"

# Include all three anonymous instances under their generated Lean names.
# The source ledger identifies each by its line, before this elaboration step.
ANONYMOUS = {
    "Lattice": "instLatticeSub",
    "BoundedOrder": "instBoundedOrderSub",
    "IsModularLattice": "instIsModularLattice",
}


def index(path, text):
    """Include protected declarations, inductive types and attributed lemmas."""
    text = re.sub(r"^(@\[[^\n]+?\] )?(protected )?", "", text, flags=re.M)
    lines = text.splitlines()
    inductive = set()
    for i, line in enumerate(lines):
        if line.startswith("inductive "):
            lines[i] = line.replace("inductive ", "structure ", 1)
            inductive.add(str(i + 1))
        if line.startswith("instance : "):
            instance = ANONYMOUS[line.split()[2]]
            lines[i] = line.replace("instance :", f"instance {instance} :", 1)
    items = declarations(path, "\n".join(lines))
    # Lean compiles instances of a proposition as theorem declarations.
    for i, (kind, name) in items.items():
        if kind == "instance" and ": IsModularLattice " in lines[int(i) - 1]:
            items[i] = ("theorem instance", name)
    for i in inductive:
        items[i] = ("inductive", items[i][1])
    return items


def support_rows(directory, names):
    """Compute a unique target for every declaration of every complete block."""
    text = (ROOT / FILE).read_text(encoding="utf-8")
    readings = index(FILE, text)
    by_name = {name: (line, kind) for line, (kind, name) in readings.items()}
    if len(by_name) != len(readings):
        raise ValueError("Ambiguous geometry support declarations")
    for module, ranges, _ in PRELUDES["GeometryLattices"]:
        if ranges:
            raise ValueError(f"Expected the complete module {module}")
        source = original(directory, module)
        for line, (kind, name) in index(module, source).items():
            target = READING + "." + rename(name, names, module)
            target_line, target_kind = by_name[target]
            if kind != target_kind:
                raise ValueError(f"Wrong declaration kind for {module}:{line}")
            if kind in {"instance", "theorem instance"} and source.splitlines()[int(line)-1].startswith("instance : "):
                name = name.rsplit(".", 1)[0] + f".<anonymous:{line}>"
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=target,
                       reading_file=FILE, reading_line=target_line)


# An inductive carrier declared twice has two distinct kernel names.
# Align just the two namespace prefixes, including private references
# and the structure name in an Expr.proj. Keep the remaining expression
# unchanged. Compare types and unfolded values, and check constructors
# separately so the type of a record alone cannot certify its fields.
TRANSPORT = """
open Lean Meta in
set_option maxHeartbeats 8000000 in
run_meta do
  let src := `RationalAbcReading.GeometryReplay
  let dst := `RationalAbcReading.LocalGeometry
  let env ← getEnv
  let priv := env.constants.fold (init := ({} : NameMap Name)) (fun r n _ =>
    if let some n' := privateToUserName? n then r.insert n' n else r)
  let lookup (n : Name) := (priv.find? n).getD n
  let rename (n : Name) : Name :=
    let user := (privateToUserName? n).getD n
    if src.isPrefixOf user then lookup (user.replacePrefix src dst) else n
  let align (e : Expr) : MetaM Expr := Core.transform e (post := fun
    | .const n us => return .done (.const (rename n) us)
    | .proj n i x => return .done (.proj (rename n) i x)
    | t => return .done t)
  let compareDecl (a b : Name) : MetaM Unit := do
    unless rename a == b do throwError "Unaligned names {a} and {b}"
    let x ← getConstInfo a
    let y ← getConstInfo b
    unless x.levelParams.length == y.levelParams.length do
      throwError "Different universe parameters for {b}"
    let params := x.levelParams.map Level.param
    let ty ← align x.type
    unless Lean.Kernel.isDefEqGuarded env {} ty (y.type.instantiateLevelParams y.levelParams params) do
      throwError "Different types for {a} and {b}"
    match x.value?, y.value? with
    | some aVal, some bVal =>
      let val ← align aVal
      unless Lean.Kernel.isDefEqGuarded env {} val (bVal.instantiateLevelParams y.levelParams params) do
        throwError "Different definitions for {a} and {b}"
    | none, none => pure ()
    | _, _ => throwError "Definition mismatch for {b}"
  let names : Array Name := #[NAMES]
  let provedInstances : Array Name := #[THEOREM_INSTANCES]
  let mut definitions : Nat := 0
  let mut constructors : Nat := 0
  for name in names do
    let a := lookup (name.replacePrefix dst src)
    let b := lookup name
    compareDecl a b
    let x ← getConstInfo a
    if provedInstances.contains name then
      unless x.isTheorem && (← getConstInfo b).isTheorem do
        throwError "Expected a theorem instance for {b}"
    if x.isDefinition then definitions := definitions + 1
    if let .inductInfo left := x then
      let .inductInfo right ← getConstInfo b | throwError "Expected inductive {b}"
      unless left.ctors.length == right.ctors.length do
        throwError "Wrong number of constructors for {b}"
      for ca in left.ctors, cb in right.ctors do
        compareDecl ca cb
        constructors := constructors + 1
  unless definitions == EXPECTED_VALUES do
    throwError "Value count differs from the lattice ledger"
  logInfo m!"Matched {names.size} declaration types, {definitions} values and {constructors} constructors"
"""


def comparisons(directory):
    names = validate_model(directory)
    rows = list(support_rows(directory, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check lattice declaration coverage against the support ledger")
    blocks = ["noncomputable section", "namespace " + ISOLATED]
    for module, ranges, close in PRELUDES["GeometryLattices"]:
        source = slice_body(directory, module, ranges, close)
        blocks.extend(["section", rename(source, names, module), "end"])
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    proved = ", ".join("`" + row["reading_name"] for row in rows if row["kind"] == "theorem instance")
    values = sum(row["kind"] in {"def", "abbrev", "instance"} for row in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", proved)
    blocks.extend(["end " + ISOLATED, "end", check.replace("EXPECTED_VALUES", str(values))])
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
