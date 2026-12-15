"""Replay all of P.M36623 for arbitrary integer grading functions."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-regular-weights"
FILE = "RationalAbc/LocalEstimate/RegularWeights.lean"
MODULE = "P.M36623"
NAMES = {
    "w876644": "reindexCoordinates", "w226364": "reindexCoordinates_basis",
    "w477203": "reindexCoordinates_comp", "w081225": "reindexCoordinates_comp_id",
    "w848297": "map_reindex_support_le", "w441866": "le_univ_support",
    "w937666": "mem_inter_support", "w420888": "PreservesWeights",
    "w476728": "reindex_preservesWeights", "v121055": "sub", "w756613": "RegularWeight",
    "v376620": "of_agree", "w806026": "of_regularAt", "w555182": "regularAt",
    "w475112": "of_constant_weight", "v906890": "bot", "v036057": "inter_coordinateSupport",
    "w639897": "map_disjoint_same_weight", "w494352": "map_disjoint_supports",
    "v001088": "sup_disjoint", "v479243": "sup", "w254134": "finite_support",
    "w099518": "hsource", "w666504": "htarget", "w573381": "hv",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates.GaussianGrid",
    "w617383": "BlockVector", "v663444": "basisVector", "w943200": "BlockSubmodule",
    "v657442": "vectorSpan", "w322504": "ValuedSpace", "w702044": "PrimeFieldClosure",
    "w248723": "WeightedFrame", "w631435": "RegularAt", "w043923": "of_graded",
    "w417160": "gradedBy_of_le_weightSpace", "w777565": "coordinateSupport",
    "w257459": "mem_coordinateSupport", "w344370": "basisVector_mem_support",
    "w647857": "coordinateSupport_mono", "w056909": "map_coordinateSupport_le",
    "w474322": "fg_of_submodule", "w053686": "exists_finite_weight",
    "w487359": "finite_support_of_fg",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w903466 w357961.w080701", "")
    text = text.replace("{X : w248723 m Ω κ}", "{ops : FrameOperations Ω} {X : w248723 m Ω κ ops}")
    # Three methods reuse a spelling on the finite-support variant.
    text = text.replace("w631435.w639897", "RegularAt.map_off_coordinates")
    text = text.replace("w631435.v479243", "RegularAt.sup_disjoint")
    text = text.replace(").v036057 h.1", ").inter_off_coordinates h.1")
    return "\n".join(["noncomputable section", "namespace " + READING,
                      rename(text, SHARED | NAMES if teaching else SHARED, MODULE),
                      "end " + READING, "end\n"])


def ledger(source):
    return source_rows(FILE, {MODULE: source}, SHARED | NAMES)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check regular-weights ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
