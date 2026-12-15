"""Replay all of P.M09775 on the shared valued space."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_geometry_support import READING, index
from check_local_geometry import rename, stripped

TABLE = "abc-rank-operators"
FILE = "RationalAbc/LocalEstimate/RankOperators.lean"
MODULE = "P.M09775"
RANK = "RationalAbc/LocalEstimate/SpectralRank.lean"
TRACE = "RationalAbc/LocalEstimate/TraceModel.lean"
NAMES = {
    "v420153": "exists_projector_for_opposite_steps", "w584887": "cancelsOnIndicator_iff_split_of_mean_zero",
    "v857391": "operatorRank", "w445682": "operatorRank_nonneg", "w794152": "operatorRank_eq_zero",
    "w776086": "operatorRank_add_le", "w561639": "operatorRank_neg", "w606456": "operatorRank_mul_le",
    "w672522": "operatorRank_add_orthogonal", "w902777": "latticeDistance_mapEnd_le",
    "w777323": "exists_operator_limit", "w346554": "rankSeminorm", "w509447": "exists_sum_in_rank",
    "w353791": "exists_length_hom_of_unit", "w074632": "exists_cell_action",
    "w029264": "cancelsOnIndicator_generated", "w530824": "powerFiltration_unit",
}
SHARED = {
    "w357961": "LinearSystems", "w904066": "Endomorphisms", "v747052": "SubmoduleModel",
    "w322504": "ValuedSpace", "w903466": "MetricCone", "w560912": "LatticeFiltration",
    "tov747052": "toSubmoduleModel", "w775052": "endomorphismAlgebra", "v945542": "mapEnd",
    "w880964": "IsOpposite", "v008408": "distribution", "v463997": "firstMoment",
    "w009068": "exists_projector_of_isCompl", "v538817": "isCompl_of_no_atom",
    "w911999": "CancelsOnIndicator", "w023243": "cancelsOnIndicator_iff_split",
    "w553964": "subspaceLength", "w924329": "image_top_eq_bot_iff",
    "w694147": "CompleteValuedLattice", "w974805": "eq_bot_of_val_nonpos",
    "w629957": "dim_bot", "w168669": "length_mono", "w588601": "mapEnd_add_le",
    "w617414": "length_sup_le_add", "w676411": "mapEnd_neg", "w571547": "mapEnd_top_mul_le",
    "w135733": "mapEnd_mul", "w047163": "length_image_le", "w681963": "he'",
    "w651581": "disjoint_idempotent_images", "w863387": "length_modular",
    "w919496": "ValuedLattice", "v560712": "latticeDistance", "w685047": "relative_image_bound",
    "w189959": "distance_eq_sum", "w645728": "exists_limit_in_rank", "w289513": "PreservesLength",
    "w345205": "length_mapEnd_of_injective", "w420018": "MeasureLattice",
    "w356107": "exists_cell_projectors", "w752735": "projector_univ", "w106372": "projector_inter",
    "w963592": "projector_union", "w762596": "respectsCells_iff_stable",
    "v968609": "Generated", "w860461": "powerFiltration",
}


def body(source, teaching=False):
    text = stripped(source).replace("M.F", "M.UnitFiltration")
    text = text.replace("C.w911999", "C.RespectsCells").replace("v747052.w353791", "v747052.exists_hom_of_unit")
    text = text.replace("w904066.w029264", "w904066.cancelsOnIndicator_generated")
    text = text.replace("w904066.w530824", "w904066.powerFiltration_unit")
    return "\n".join(["noncomputable section", "namespace " + READING, "open RationalAbcReading.Lifts",
                      rename(text, SHARED | NAMES if teaching else SHARED, MODULE),
                      "end " + READING, "end\n"])


def ledger(source):
    targets = {path: {item: line for line, item in index(path, (ROOT / path).read_text()).items()}
               for path in [FILE, TRACE, RANK]}
    for line, (kind, name) in index(MODULE, source).items():
        n = int(line)
        path = TRACE if n == 68 else RANK if 24 <= n <= 33 or 49 <= n <= 61 else FILE
        target = READING + "." + rename(name, SHARED | NAMES, MODULE)
        loc = targets[path].pop((kind, target))
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=path, reading_line=loc)
    if targets[FILE]:
        raise ValueError("Unexpected declaration in " + FILE)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check operator rank ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
