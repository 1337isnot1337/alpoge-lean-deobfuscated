"""Replay all of P.M04798 on the shared valued space."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-power-filtrations"
FILE = "RationalAbc/LocalEstimate/PowerFiltrations.lean"
MODULE = "P.M04798"
NAMES = {
    "w704282": "jointMeasure_powerFiltration", "w187806": "distribution_powerFiltration",
    "w806421": "powerFiltration_box", "w590117": "powerFiltration_zero",
    "w901900": "opposite_powerFiltration", "w530824": "powerFiltration_unit",
    "w859260": "exists_projectors_for_powers", "w880382": "cancelsOnIndicator_map",
    "w405950": "cancelsOnIndicator_comap", "w029264": "cancelsOnIndicator_generated",
}
SHARED = {
    "w357961": "LinearSystems", "w904066": "Endomorphisms", "v747052": "SubmoduleModel",
    "w322504": "ValuedSpace", "w903466": "MetricCone", "w560912": "LatticeFiltration",
    "w663959": "jointMeasure", "w860461": "powerFiltration", "w562734": "jointMeasure_unique",
    "w076839": "jointMeasure_Ici_prod_Ici", "w518136": "step_powerFiltration", "w620820": "Sub.pow_inf",
    "w230914": "val_eq_dim", "w814998": "length_pow", "v008408": "distribution",
    "w773403": "distribution_box", "w919496": "ValuedLattice", "w088851": "eq_of_le_of_val_le",
    "w212221": "distribution_Ici", "w139756": "step_box_le", "w671133": "Sub.pow_mono",
    "w570824": "inf_le_step_box", "w767154": "step_zero", "w594939": "Sub.pow_top",
    "w263093": "Sub.pow_bot", "w880964": "IsOpposite", "w972527": "Sub.pow_unit",
    "tov747052": "toSubmoduleModel", "w775052": "endomorphismAlgebra",
    "w911999": "CancelsOnIndicator", "v945542": "mapEnd", "w009068": "exists_projector_of_isCompl",
    "v538817": "isCompl_of_no_atom", "w388351": "mapEnd_le_iff_split", "w575873": "mapEnd_top_pow",
    "w023243": "cancelsOnIndicator_iff_split", "w312588": "mapEnd_map", "v146988": "map_mono2",
    "v663963": "comap2", "w122697": "map_le_iff_le_comap2", "w316784": "Endomorphisms.mapEnd_mono",
    "v142627": "Sub.map_comap_le", "v968609": "Generated", "w426676": "cancelsOnIndicator_closed",
}


def body(source, teaching=False):
    text = stripped(source).replace("M.F", "M.UnitFiltration")
    return "\n".join(["noncomputable section", "namespace " + READING, "open RationalAbcReading.Lifts",
                      rename(text, SHARED | NAMES if teaching else SHARED, MODULE),
                      "end " + READING, "end\n"])


def ledger(source):
    return source_rows(FILE, {MODULE: source}, SHARED | NAMES)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check power filtrations ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
