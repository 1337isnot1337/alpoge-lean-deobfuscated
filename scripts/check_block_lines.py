"""Compare all of P.M61352 with explicit block laws and cut operators."""

import csv

from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename
from check_slot_polynomial import GRID, support

TABLE = "abc-block-lines"
MODULE = "P.M61352"
FILES = ["RationalAbc/LocalEstimate/" + stem + ".lean"
         for stem in ("BlockLines", "SlotPolynomial", "SlotEstimates")]
NAMES = {
    "w248723": "BlockLaws", "w291032": "perturbed_opposite", "v836415": "perturbedPair",
    "w284285": "twistedPair", "w744189": "twistedPair_up", "w152944": "twistedPair_down",
    "w755072": "slotMonomial", "v897839": "SlotPolynomial", "w891323": "SlotApproximation",
    "w322504": "ValuedSpace", "w816164": "OppositePair", "w617383": "BlockVector",
    "w560912": "LatticeFiltration", "w880964": "IsOpposite", "w702044": "PrimeFieldClosure",
    "v663444": "basisVector", "v642264": "levelSpan", "w807418": "down",
    "w803227": "invCoeffs", "w582376": "poly", "w267827": "inverse_poly",
    "w067924": "commutes", "w006465": "stable", "Stab": "Stabilizes", "w692588": "defect",
}


def block(directory):
    # Only the assignment and P.M30832:62–70 are used from X.
    text = original(directory, MODULE, (17, 18), (22, 26))
    text = text.replace("(X : w248723 m Ω κ)",
                        "{Z : BlockSubmodule p m → Ω.UnitFiltration} (X : BlockLaws m κ Z)")
    text = text.replace("theorem w248723.w291032", "include X in\ntheorem w248723.w291032")
    i = text.index("def w248723.v836415")
    text = text[:i] + """  have c := erased_complement v
  rw [LatticeFiltration.IsOpposite, X.modular _ _ (.inl (Submodule.fg_span_singleton _))
    (.inr (tail_hyperplane _ _ _)), c.sup_eq_top, c.inf_eq_bot, X.top, X.bot, box_zero]
""" + text[i:]
    text = text.replace("hyp 1 0", "hyperplane p m 0").replace("X.ζ", "Z")
    # Keep all local references in the isolated namespace.
    for key in ("w291032", "v836415", "w284285"):
        text = text.replace("X." + key, "w248723." + key + " X")
    text = text.replace(", v642264]", ", level_full, basisVector, Finsupp.smul_single]")
    return rename(text, NAMES, MODULE)


def approximation(directory):
    # P.M94311:198–200 replaces the inequalities for a unit action by
    # the two step inclusions packaged in MovesSteps.
    text = original(directory, MODULE, (39, 50))
    text = text.replace("[Fact p.Prime]", "{p n : ℕ} [Fact p.Prime] (C : SlotCalculus M)")
    text = text.replace("v879065 M", "M.toSubmoduleModel.endomorphismAlgebra")
    text = text.replace("v897839 (L 0) D", "v897839 M (C.cut (L 0) p D)")
    text = text.replace("(L z).w697109", "C.commutesWith (L z)").replace("(L z).w911999", "cancelsAt (L z)")
    for unit in ("((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε))", "(U z)"):
        text = text.replace(f"w623087 (w287216 {unit} • (L 0).up)", f"MovesSteps {unit} (L 0).up")
    return rename(text, NAMES, MODULE)


def ledger(source):
    targets = {}
    for path in FILES:
        for loc, decl in index(path, (ROOT / path).read_text()).items():
            if decl in targets:
                raise ValueError(f"Repeated target {decl}")
            targets[decl] = path, loc
    for line, (kind, name) in index(MODULE, source).items():
        dest = GRID + "." + rename(name.removeprefix("w357961.w560388."), NAMES, MODULE)
        path, loc = targets[(kind, dest)]
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=dest, reading_file=path,
                   reading_line=loc)


def comparisons(directory):
    rows = list(ledger(original(directory, MODULE)))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check block lines ledger")
    names = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", names).replace("THEOREM_INSTANCES", "")
    isolated = GRID.replace(READING, ISOLATED)
    return "\n".join([
        "noncomputable section", "namespace " + isolated,
        "open RationalAbcReading.Lifts.MetricCone",
        f"open {READING}.LinearSystems {READING}.LinearSystems.Coordinates",
        f"open {GRID} (PrimeFieldClosure basisVector BlockSubmodule BlockVector BlockLaws erased_complement levelSpan "
        "SlotCalculus MovesSteps Stabilizes cancelsAt)",
        f"open {GRID}.BlockSubmodule",
        "section", block(directory), "end",
        "section", support(directory), "end",
        "variable {K : Type} [Field K] {M : ValuedSpace.{0} K}",
        approximation(directory),
        "end " + isolated, "end", check.replace("EXPECTED_VALUES", "3"),
    ])


SUITES = {TABLE: comparisons}
