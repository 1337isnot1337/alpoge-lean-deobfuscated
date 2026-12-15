"""Replay all of P.M89363 on the shared opposite pair."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-dyadic-limits"
FILE = "RationalAbc/LocalEstimate/DyadicLimits.lean"
MODULE = "P.M89363"
NAMES = {
    "w683415": "dyadicResolution", "w403186": "dyadicDiagonal", "w552988": "dyadicGraded",
    "v755777": "DiagonalLimit", "w832109": "GradedLimit",
    "w354497": "dyadicResolution_proj", "w428317": "dyadicResolution_atLeast",
    "w858774": "dyadicResolution_below_le", "w606318": "stable_dyadicStep",
    "w130626": "stable_dyadicProj", "w082643": "dyadicDiagonal_eq",
    "w107398": "dyadicGraded_eq", "w883122": "dyadicGraded_mono",
    "w306747": "length_dyadicGraded", "w835283": "dyadicGraded_of_cancels",
    "w610656": "dyadicDiagonal_mul", "w043363": "mapEnd_dyadicDiagonal_le",
    "v122109": "one", "v665726": "zero", "w878232": "of_tendsto", "w574338": "of_cancels",
    "w515097": "dyadicGraded_le_shifted_step", "w339146": "tendsto_val_shifted_step",
    "w607196": "of_distribution_box_eq", "w755880": "countableFibers_Ici",
    "w821586": "countableFibers_Iio", "w611188": "spectralEval_Ici_idempotent",
    "w205713": "image_complement_Ici_le", "w669519": "image_complement_Ici_of_no_atom",
    "w306043": "indicator_Ici", "v688623": "spectralEval", "w926360": "tendsto_mapEnd",
    "v791575": "unitAction", "w552533": "mapsSteps_of_limits",
    "w474705": "stepError_of_limits",
}
SHARED = {
    "w911999": "CancelsAt",
    "w902777": "latticeDistance_mapEnd_le", "w788968": "operatorRank_sub_projector_le",
    "w744529": "operatorRank_triangle", "w828040": "operatorRank_sub_symm",
    "w146814": "operatorRank_smul_le", "w116906": "blockDiagonal_one",
    "w888148": "blockDiagonal_zero", "w173500": "blockDiagonal_add",
    "w940004": "blockDiagonal_sub", "w919274": "blockDiagonal_smul",
    "w716544": "image_blockDiagonal_le", "w340235": "operatorRank_blockDiagonal_le",
    "w510641": "mapEnd_blockDiagonal_unit", "w903466": "MetricCone",
    "v556251": "FiberInduction", "v371112": "indicator_one", "w084300": "of_dense_rays",
    "w152476": "tendsto_operatorRank_cellEval_sub", "w570824": "inf_le_step_box",
    "w746031": "CancelsOnSteps", "w472739": "cancels_left", "w527326": "undo_shift",
    "w212221": "distribution_Ici", "v747052": "SubmoduleModel", "w322504": "ValuedSpace",
    "v945542": "mapEnd", "w473026": "rel_mono_left", "w919496": "ValuedLattice",
    "v560712": "latticeDistance", "w694147": "CompleteValuedLattice",
    "w678893": "valDist_nonneg", "w445792": "valDist_self", "w640794": "valDist_comm",
    "w654087": "distance_triangle", "w313745": "le_of_tendsto_of_le",
    "w630051": "tendsto_val_iInf", "v857391": "operatorRank",
    "w445682": "operatorRank_nonneg", "w794152": "operatorRank_eq_zero",
    "w776086": "operatorRank_add_le", "w606456": "operatorRank_mul_le",
    "w551292": "isCompl_mapEnd_idempotent", "w472516": "length_add_of_isCompl",
    "v825352": "operatorImage", "w675749": "operatorImage_mul_le",
    "w291878": "mapEnd_le_operatorImage", "w067741": "IntegerResolution",
    "v494659": "atLeast", "v269580": "below", "w746417": "image_le_below",
    "w481656": "CountableFibers", "w932676": "exists_cell_eval", "w571012": "cellEval",
    "w165171": "cellEval_one", "w409202": "cellEval_mul", "w086005": "cellEval_add",
    "w148283": "cellEval_smul", "w816164": "OppositePair", "w095933": "operatorImage_Ici",
    "w114777": "operatorImage_Iic_neg", "v879065": "SpectralOperator",
    "w287216": "unitAction", "w769543": "step_unitAction", "w316784": "mapEnd_mono",
    "w481802": "eq_of_le_of_length_ge", "w553964": "subspaceLength",
    "w230914": "val_eq_dim", "v008408": "distribution", "v121055": "sub",
    "v205952": "spectralCells", "v378646": "assemble", "v538817": "isCompl_of_no_atom",
    "v780494": "floorProjector", "w006465": "stableRay", "w079682": "GaussianGrid",
    "w217093": "valDist_of_le", "w224517": "opposite", "w285976": "limTarget",
    "w357961": "LinearSystems", "w364845": "third_pos", "w387477": "rel_le_latticeDistance",
    "w484530": "limThreshold", "w522434": "spectralEval_stable", "w560388": "Coordinates",
    "w560912": "LatticeFiltration", "w623087": "StepError", "w633124": "MapsSteps",
    "w652736": "ψ₀", "w807418": "hdown", "w867545": "cancels_box", "w881442": "triangle",
    "w931247": "exists_floor_resolution", "w992271": "SpectralRays",
    "Stab": "ResolutionStable",
}
BLOCKS = {
    "w403186": "blockDiagonal", "w552988": "associatedGraded", "w883122": "associatedGraded_mono",
    "w306747": "length_associatedGraded", "w835283": "associatedGraded_of_stable",
    "w610656": "blockDiagonal_mul_of_stable", "w043363": "mapEnd_blockDiagonal_le",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w903466 w357961.w080701", "open MetricCone GaussianGrid")
    text = text.replace("M.F", "M.UnitFiltration").replace(".w807418", ".down")
    for key, target in BLOCKS.items():
        text = text.replace("w079682." + key, "GaussianGrid." + target)
    text = text.replace("Stab.v122109", "ResolutionStable.one").replace("Stab.v665726", "ResolutionStable.zero")
    text = text.replace("v755777.v688623", "v755777.spectralEval").replace("v688623", "spectralEval")
    text = text.replace("noncomm_ring", "rw [sub_mul, mul_sub]; abel")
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
            raise ValueError("Check dyadic limits ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED | {"v688623": "spectralEval"}, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
