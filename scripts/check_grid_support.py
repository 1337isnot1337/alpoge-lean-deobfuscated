"""Check the conditional grid adapters. No whole-module coverage is inferred."""

import argparse
from pathlib import Path
import re
import subprocess

from check_abc import CHECK_PAIRS, ROOT, original
from check_local_geometry import rename
from check_slot_polynomial import GRID

MODULES = [
    "GaussianData", "ThresholdBlocks", "GridInputs", "BlockMotion", "SpectralRank",
    "SpectralTransport", "SpectralLaws", "SpectralGrid", "SingleTwist", "GridCancellation",
    "MotionResidues", "GridSampling", "BlockPairings", "BlockCancellation",
    "BlockIncidence", "BlockCells",
]

# P.M73559. The original d : w704127 packages the sampling data, block maps,
# and source geometry. Each row below checks the stated conclusion with
# explicit hypotheses from the adapted interfaces, including the extra
# conditions on the Gaussian model (a) and coordinate cancellations (h).
# This does not check that w704127 produces these hypotheses.
SHARED = {
    "w075803": "ResidueGeometry", "w745122": "ResidueFamily", "w630197": "PrimeModel",
    "w131897": "Sample", "w369767": "UniformSample", "w807418": "down",
    "v663616": "first", "v598741": "second", "w340883": "pairSum", "v957874": "weightedSum",
}
DEFS = {"w436391": "twistResidues", "w304597": "pairedWeights", "w616670": "twistedFiltration"}
CLAIMS = [
    (134, 134, "w303764", "d.uniform_twist z"),
    (162, 162, "w622778", "d.twist_first z β"),
    (167, 167, "w544277", "d.twist_second z β"),
    (171, 172, "w657668", "d.twist_add z s t s' t'"),
    (179, 180, "w012684", "d.twist_smul z c s t"),
    (187, 190, "w414950", "a.twist_induction z zero add left right s t"),
    (211, 212, "w043260", "h.cancels_off β w z hs"),
    (228, 229, "w928108", "h.distinct ne w w'"),
    (260, 261, "w544667", "h.cancels_sum β w hF"),
    (274, 274, "w855168", "(a.Y_eq 0 s t c).symm.trans (a.model.zero_eq_cell s t c)"),
    (309, 309, "v062926", "a.twist_fixed z hst"),
]


def grid_examples(directory):
    def part(start, end):
        return original(directory, "P.M73559", (start, end)).strip().replace("W.M.F", "W.M.UnitFiltration")

    yield "section"
    yield rename(part(18, 27), SHARED, "P.M73559")
    yield "variable (d : BlockImages ζ κ j E) (a : d.ModelInputs) (h : a.CoordinateCancellation)"
    # Re-elaborate the private singleton lemma. The linearity component
    # of the source hypothesis d.ex.zeta is a direct field of BlockImages.
    single = part(149, 151) + """
  let i : Unit ↪ σ × Bool := ⟨fun _ => (β, b), fun _ _ _ => rfl⟩
  refine (d.linear.sub _ i (pairedWeights n j s t) (d.uniform_twist z) ?_).trans (congrArg _ (funext fun q => ?_))
  · intro q hq
    have ne : q.1 ≠ (β, b) := fun e' => hq ⟨(), e'.symm⟩
    simp only [pairedWeights, e, ite_eq_right ne, ite_self]
  · change pairedWeights n j s t ((β, b), q.2) = _
    rw [pairedWeights, e, ite_eq_left rfl]
    simp [Pi.single_apply, Prod.ext_iff, Fin.ext_iff]
"""
    yield rename(single, SHARED | DEFS, "P.M73559")
    for start, end, name, application in CLAIMS:
        text = part(start, end)
        header, marker, _ = text.partition(" :=")
        if not marker or not re.match(rf"^(private )?theorem {name} ", header):
            raise ValueError(f"Expected {name} at P.M73559:{start}")
        statement = header.split(name, 1)[1].replace("d.C.", "a.model.C.")
        statement = statement.replace("(h : β ≠ β')", "(ne : β ≠ β')").replace("(h : s ≤ t)", "(hst : s ≤ t)")
        statement = statement.replace("(d.v663616 β w).w746031", "cancelsAlong (d.first β w)")
        statement = statement.replace("(d.v663616 β w).w911999", "cancelsAt (d.first β w)")
        # The original proofs also use d in clauses whose types do not mention it.
        deps = "a" if application.startswith("(") else application[0]
        yield "include " + deps + " in\nexample" + rename(statement, SHARED | DEFS, "P.M73559") + " := " + application
    for line, field, proof in [
        (58, "w562258", "a.first_cell"), (59, "w131698", "h.first_down"),
        (60, "w361322", "a.second_cell"), (61, "w740434", "h.second_down"),
    ]:
        label, typ = part(line, line).split(" : ", 1)
        if label != field:
            raise ValueError(f"Expected {field} at P.M73559:{line}")
        yield "include " + proof[0] + " in\nexample : " + rename(typ.replace("∀ β a,", "∀ β r,").replace("a ≤", "r ≤").replace(".step a", ".step r").replace("C.cell", "a.model.C.cell"), SHARED, "P.M73559") + " := " + proof
    yield "end"


# The line, hyperplane and cross-block calculations use only selected
# projections of P.M30832. Both disjuncts of P.M73559:97–98 are checked.
BLOCK = {
    "w943200": "BlockSubmodule", "v663444": "basisVector",
    "w530770": "RationalAbcReading.Lifts.MetricCone.coneInner",
}
BLOCK_DEFS = {
    "w415338": "BlockSubmodule.ContainsTail", "w480725": "BlockSubmodule.Admissible",
    "w339841": "BlockSubmodule.logIndex",
}


def block_examples(directory):
    yield "section\nvariable {p m : ℕ}"
    yield rename(original(directory, "P.M30832", (18, 22)), BLOCK, "P.M30832")
    yield "end\nsection"
    yield rename(original(directory, "P.M73559", (18, 19)), SHARED, "P.M73559")
    yield "variable (d : BlockImages ζ κ j E) (H : d.PairingLaws)"
    names = BLOCK | BLOCK_DEFS
    for i, (label, field) in enumerate([
        ("top", "top"), ("mod", "modular"), ("w361286", "finite"),
        ("w107468", "mixed"), ("w871252", "tails"),
    ], 66):
        key, typ = original(directory, "P.M30832", (i, i)).strip().split(" : ", 1)
        if key != label:
            raise ValueError(f"Expected {label} at P.M30832:{i}")
        typ = typ.replace("ζ ", "d.assign β ").replace("p m,", "p (j β),")
        yield f"include H in\nexample (β : σ) : {rename(typ, names, 'P.M30832')} := H.{field} β"
    cross = original(directory, "P.M30832", (98, 99)).split("w775305 : ", 1)[1]
    for i, var in [("β", "N"), ("β'", "N'")]:
        expr = f"w322504.w842033 (φ {i}) (w553964 {i} Unit) ((X {i}).ζ {var})"
        cross = cross.replace(expr, f"d.ambient {i} {var}")
    yield "include H in\nexample : " + rename(cross.strip(), names, "P.M30832") + " := H.cross"
    for start, end, name, proof in [
        (66, 67, "w150964", "d.first_span β w"),
        (70, 70, "w695135", "by simpa using d.first_span β 0"),
        (72, 72, "w434737", "H.first_down β w"),
        (73, 73, "w465397", "d.second_line β"),
        (76, 76, "w525890", "H.second_down β"),
        (91, 92, "w220507", "H.other ne w hN"),
        (97, 98, "w220565", "H.incidence β w hN e"),
    ]:
        typ = original(directory, "P.M73559", (start, end)).split("private theorem " + name, 1)[1].split(" :=", 1)[0]
        typ = typ.replace("d.Z", "d.ambient").replace("hyp 1 ", "BlockSubmodule.hyperplane p (j β) ")
        typ = typ.replace("(d.v663616 β w).w746031", "cancelsAlong (d.first β w)")
        prefix = "include H in\n" if proof.startswith("H.") else ""
        yield prefix + "example" + rename(typ, names | SHARED, "P.M73559") + " := " + proof
    # Keep the original record separate and prove both conversions.
    raw = original(directory, "P.M73559", (57, 62))
    raw = raw.replace("(d.v663616 β 0).w911999", "cancelsAt (d.first β 0)")
    raw = raw.replace("(d.v598741 β).w911999", "cancelsAt (d.second β)")
    raw = raw.replace("C.w911999", "C.RespectsCells")
    yield rename(raw, SHARED | {"w420018": "MeasureLattice", "v080436": "PairSample"}, "P.M73559")
    yield """
example (C : MeasureLattice (PairSample σ) (W.M.Sub Unit)) : w195637 d C ↔ d.SignedCells C :=
  ⟨fun s => ⟨s.w562258, s.w131698, s.w361322, s.w740434, s.w990904⟩,
   fun s => ⟨s.first_up, s.first_down, s.second_up, s.second_down, s.split⟩⟩
"""
    typ = original(directory, "P.M73559", (118, 118)).split("w957648 : ", 1)[1].split(" :=", 1)[0]
    yield "include H in\nexample : " + typ.replace("d.w195637", "w195637 d") + """ := by
  have s := H.signedCells_joint
  exact ⟨H.jointCells, s.first_up, s.first_down, s.second_up, s.second_down, s.split⟩"""
    yield "end"


def comparisons(directory):
    modules = ["RationalAbc.LocalEstimate." + mod for mod in MODULES]
    pairs = DEFS | BLOCK_DEFS | {"w600712": "BlockImages.twist_single",
                    "w837866": "SlotTransport.intCast_coeff_eq_of_residue_eq"}
    names = ",\n    ".join(f"(`{GRID}.GridReplay.{a}, `{GRID}.{b})" for a, b in pairs.items())
    # The coefficient calculation uses no block data.
    coeff = original(directory, "P.M90351", (30, 36)).replace("w702044", "PrimeFieldClosure")
    return "\n\n".join([
        "\n".join("import " + mod for mod in modules), "import Lean", module_audit(modules),
        "noncomputable section\nopen scoped NNReal RationalAbcReading.Lifts.MetricCone",
        "namespace " + GRID + ".GridReplay\nopen Sampling Filter",
        *grid_examples(directory), *block_examples(directory),
        "variable {p : ℕ} [Fact p.Prime]", coeff, "end " + GRID + ".GridReplay\nend",
        CHECK_PAIRS.replace("PAIRS", names),
    ])


def module_audit(modules):
    return """
/- Audit each constant from the imported implementation modules. Source
   comparisons are separate. Inspecting module data includes private names,
   generated declarations and instances outside the reading namespace. -/
open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let expected : Array Name := #[GRID_MODULES]
  let importedNames := env.header.moduleNames
  let mut modules := 0
  let mut total := 0
  for i in [:env.header.moduleData.size] do
    let modName := importedNames[i]!
    if expected.contains modName then
      let names := env.header.moduleData[i]!.constNames
      if names.isEmpty then
        throwError "No constants found in {modName}"
      for decl in names do
        let _ ← getConstInfo decl
        let axioms ← collectAxioms decl
        let unexpected := axioms.filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{modName} declaration {decl} depends on unexpected axioms {unexpected}"
      modules := modules + 1
      total := total + names.size
      logInfo m!"{modName} passed the axiom audit for {names.size} constants"
  unless modules == expected.size do
    throwError "Found only {modules} of {expected.size} implementation modules"
  logInfo m!"Audited {total} constants from {modules} grid support modules"
""".replace("GRID_MODULES", ", ".join("`" + mod for mod in modules))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing Arithmetic parts 10 and 11")
    args = parser.parse_args()
    code = comparisons(args.directory)
    targets = ["RationalAbc.LocalEstimate." + mod for mod in MODULES]
    subprocess.run(["lake", "build", *targets], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8", cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
