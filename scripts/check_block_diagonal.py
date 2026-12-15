"""Replay all of P.M62154 on the shared integer resolution."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-block-diagonal"
FILE = "RationalAbc/LocalEstimate/BlockDiagonal.lean"
MODULE = "P.M62154"
NAMES = {
    "w544785": "mapEnd_of_le_projector", "w794135": "le_kernel_iff_mapEnd_eq_bot",
    "w685047": "rel_mapEnd_le", "w902777": "latticeDistance_mapEnd_le",
    "w387477": "rel_le_latticeDistance", "w721502": "length_mapEnd_le_rel_of_kills",
    "w788968": "operatorRank_sub_projector_le", "w744529": "operatorRank_triangle",
    "w828040": "operatorRank_sub_symm", "w146814": "operatorRank_smul_le",
    "w403186": "blockDiagonal", "w936964": "blockDiagonal_mul_proj",
    "w116906": "blockDiagonal_one", "w888148": "blockDiagonal_zero",
    "w173500": "blockDiagonal_add", "w940004": "blockDiagonal_sub",
    "w919274": "blockDiagonal_smul", "w187483": "proj_mul_projectOnto_succ",
    "w396931": "projectOnto_left_of_stable", "w038812": "proj_mul_projectOnto_of_stable",
    "w610656": "blockDiagonal_mul_of_stable", "w189907": "gradedPiece",
    "w552988": "associatedGraded", "w883122": "associatedGraded_mono",
    "w376058": "gradedPiece_le_image", "w235364": "atLeast_inf_kernel",
    "w299117": "length_gradedPiece", "w568264": "length_gradedPiece_Ico",
    "w306747": "length_associatedGraded", "w835283": "associatedGraded_of_stable",
    "w588416": "associatedGraded_top", "w043363": "mapEnd_blockDiagonal_le",
    "w716544": "image_blockDiagonal_le", "w340235": "operatorRank_blockDiagonal_le",
    "w510641": "mapEnd_blockDiagonal_unit",
}
SHARED = {
    "v747052": "SubmoduleModel", "w322504": "ValuedSpace", "v945542": "mapEnd",
    "w884235": "comapEnd", "w702029": "gc_mapEnd_comapEnd", "w135733": "mapEnd_mul",
    "w588601": "mapEnd_add_le", "w919496": "ValuedLattice", "v560712": "latticeDistance",
    "w694147": "CompleteValuedLattice", "w858848": "rel_nonneg",
    "w759258": "rel_eq_val_sup_sub", "w189959": "distance_eq_sum",
    "w140345": "inf_iSup_directed", "w446637": "tendsto_val_iSup",
    "w630051": "tendsto_val_iInf", "v857391": "operatorRank",
    "w776086": "operatorRank_add_le", "w561639": "operatorRank_neg",
    "w457725": "mapEnd_le_iff", "w772535": "mapEnd_sup", "w245241": "mapEnd_smul_le",
    "w275936": "mem_mapEnd_top_iff_fixed", "w454661": "length_mapEnd_sub_le",
    "w989222": "mapEnd_iSup", "v825352": "operatorImage", "w221558": "length_mapEnd_unit",
    "w613999": "operatorImage_mul", "w305339": "operatorImage_eq_bot",
    "w210015": "operatorImage_le_iff_mul", "w291878": "mapEnd_le_operatorImage",
    "w832570": "length_operatorImage", "w067741": "IntegerResolution", "v494659": "atLeast",
    "w061948": "ext_columns", "w020030": "projectOnto_idempotent",
    "w537022": "projectOnto_difference", "w390620": "atLeast_eq_image",
    "w474072": "antitone_atLeast", "w773080": "image_le_atLeast",
    "w746417": "image_le_below", "w660976": "iSup_atLeast", "w914411": "iInf_atLeast",
    "v879065": "SpectralOperator", "w316784": "mapEnd_mono", "w168669": "length_mono",
    "w481802": "eq_of_le_of_length_ge", "w553964": "subspaceLength",
    "w863387": "length_modular", "w629957": "dim_bot", "w230914": "val_eq_dim",
    "w193360": "dim_eq_endo_add_ker", "w079682": "GaussianGrid",
    "w080701": "Coordinates.GaussianGrid", "v538817": "isCompl_atLeast_below",
    "v780494": "projectOnto", "w206673": "RankBounds", "w681963": "hidem",
    "w357961": "LinearSystems", "w775305": "orthogonal", "w560388": "Coordinates",
    "w821279": "disjoint", "v378646": "assemble", "w936783": "projectOnto_mul_proj",
    "Stab": "Stabilizes",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w357961.w080701", "open SubmoduleModel")
    text = text.replace("w038812       h", "w038812 h")
    text = text.replace("w919496.rel (v825352", "w919496.rel (L := M.Sub Unit) (v825352")
    text = text.replace("by noncomm_ring", "by rw [sub_mul, one_mul, mul_sub, mul_one]; abel")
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
            raise ValueError("Check block diagonal ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
