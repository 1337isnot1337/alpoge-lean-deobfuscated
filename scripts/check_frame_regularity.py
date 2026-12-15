"""Replay all of P.M12741 uniformly in the interpolation operators."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-frame-regularity"
FILE = "RationalAbc/LocalEstimate/BlockFrameRegularity.lean"
MODULE = "P.M12741"
NAMES = {
    "w224517": "opposite", "w990904": "cancels_on_steps", "w943628": "cancels_of_le",
    "w071880": "cancels_of_ge", "w161072": "box_disjoint",
    "w480590": "sum_of_codisjoint", "w802354": "sq_norm", "w143768": "orthogonalPairs",
    "w640404": "normal_of_admissible", "v570375": "no_atoms",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates.GaussianGrid",
    "w903466": "MetricCone", "w225675": "coneNorm", "w044525": "coneInner_comm",
    "w206583": "coneInner_self", "w661912": "box_comm", "w360789": "box_zero",
    "w880964": "IsOpposite", "w746031": "CancelsOnSteps",
    "w995239": "frameHyperplane_containsTail", "w546812": "isCompl_line_hyperplane",
    "w679818": "logIndex_split", "w322504": "ValuedSpace", "v645707": "CenteredGaussian",
    "v099498": "frameVector", "w702044": "PrimeFieldClosure", "v008408": "distribution",
    "w107468": "mixed", "w199202": "BlockLaws", "w234091": "BlockFrame",
    "w339841": "logIndex", "w361286": "finite", "w415338": "ContainsTail",
    "w469112": "OrthogonalPairs", "w480725": "Admissible",
    "w528022": "exists_diagonal_frame", "w560912": "LatticeFiltration",
    "w584887": "cancelsOnSteps_iff", "w760996": "FrameLaws", "w871252": "tails",
    "w943200": "BlockSubmodule", "hyp": "frameHyperplane",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w903466 w080701", "open MetricCone BlockSubmodule")
    text = text.replace("w080701.v099498", "frameVector").replace("M.F", "M.UnitFiltration")
    text = text.replace("h.mod ", "h.modular ")
    text = text.replace("  w224517 l :=", "  opposite l :=")
    text = text.replace("  w990904 l l' :=", "  cancels_on_steps l l' :=")
    text = text.replace("variable (h : w760996 m κ ζ)",
                        "variable {ops : FrameOperations M} (h : w760996 m κ ζ ops)")
    text = text.replace("hN).v570375 h0 a", "hN).no_atoms h0 a")
    return "\n".join(["noncomputable section", "namespace " + READING,
                      "open RationalAbcReading.Lifts",
                      rename(text, SHARED | NAMES if teaching else SHARED, MODULE),
                      "end " + READING, "end\n"])


def ledger(source):
    return source_rows(FILE, {MODULE: source}, SHARED | NAMES)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check frame regularity ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
