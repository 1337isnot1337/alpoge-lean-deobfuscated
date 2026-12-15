"""Replay centering and finite-level pairing with the original filtration constructors."""

import csv

import check_filtration_indicators as indicators
from check_abc import ROOT, original
from check_filtration_cone import cone_source
from check_geometry_support import ISOLATED, TRANSPORT

TABLE = "abc-filtration-centering"
FILE = "RationalAbc/LocalEstimate/FiltrationCentering.lean"
MODULES = ("P.M88122", "P.M09622")
NAMES = {
    "w281695": "geodesic", "w773463": "cn_inequality", "w248048": "abs_coneInner_le",
    "w603083": "coneNorm_nonneg",
    "w432460": "firstMoment_subtractFirstMoment",
    "w859308": "subtractFirstMoment_translate", "w549154": "subtractFirstMoment_idempotent",
    "w988900": "subtractFirstMoment_const", "w401340": "coneInner_centered",
    "w643623": "coneNorm_centered_sq", "w633724": "dist_sq_centered_add",
    "w473092": "dist_centered_le", "w026391": "coneNorm_centered_le_dist_const",
    "w257955": "coneNorm_centered_le", "w663079": "dist_const_sq_centered",
    "w695728": "coneNorm_centered_mid_sq_le",
    "w080701": "FiniteLevels", "w936444": "Pairings",
    "w032032": "InRange", "w322661": "OnGrid",
    "w624076": "inRange_zero", "w152656": "coneNorm_le_of_inRange",
    "w345654": "coneNorm_indicator_le_one", "w188553": "abs_coneInner_indicator_le",
    "w491130": "abs_moment_le_norm", "w880064": "coneInner_grid_sum",
    "w433358": "onGrid_discretize", "w370961": "hMesh", "w497879": "partition",
    "w189907": "one_interval",
}


def archive(directory):
    # Replay the two predicates from P.M47483 and compare both bodies.
    initial = original(directory, "P.M47483", (1, 16)) + "\nend w357961.w080701"
    return {"P.M47483": initial} | {m: original(directory, m) for m in MODULES}


def comparisons(directory):
    names, blocks = indicators.inputs(directory)
    blocks.append(cone_source({"P.M71103": original(directory, "P.M71103")}, names, ISOLATED))
    names.update(NAMES)
    source = archive(directory)
    rows = list(indicators.source_rows(FILE, source, names))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if [r for r in rows if r["source_module"] in MODULES] != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the filtration centering ledger")
    blocks.append(cone_source(source, names, ISOLATED))
    targets = ",\n    ".join("`" + row["reading_name"] for row in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    blocks.append(check.replace("EXPECTED_VALUES", "2"))
    return "\n".join(blocks)


SUITES = {TABLE: comparisons}
