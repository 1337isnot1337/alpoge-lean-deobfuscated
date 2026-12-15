"""Replay all of P.M75790 for the two-level span."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-two-coordinates"
FILE = "RationalAbc/LocalEstimate/TwoCoordinates.lean"
MODULE = "P.M75790"
NAMES = {
    "w912045": "TwoCoordinates", "w392221": "pairWeight", "w572487": "pairWeight_apply",
    "w437026": "weightSpace_pair_one", "w724709": "vectorSpan_neg",
    "w485604": "vectorSpan_nsmul_unit", "w721190": "twoLevelSpan_fg", "w779067": "plane_fg",
    "w755197": "twoLevelSpan_le_plane", "w077249": "twistedPlane_eq",
    "w907712": "hyperplane_sup_plane", "w025503": "hyperplane_inf_plane",
    "w839345": "scaleCoordinate_image", "w691818": "reflectSlope",
    "w346525": "reflectSlope_left", "w051470": "reflectSlope_right",
    "w926530": "reflectSlope_image_one", "w053532": "reflectSlope_preserves_pair",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates.GaussianGrid",
    "w234091": "BlockFrame", "w943200": "BlockSubmodule", "w617383": "BlockVector",
    "v481252": "BlockFrame.image", "v663444": "basisVector", "v657442": "vectorSpan",
    "w796965": "weightSpace", "w161170": "CarriesWeights", "w735106": "GradedBy",
    "w519805": "BlockFrame.shear", "w892202": "BlockFrame.shear_apply",
    "w703576": "FiniteFrames", "w269636": "rankOneChange", "w539349": "rankOneChange_apply",
    "w912045": "RawTwoCoordinates", "w353116": "twoLevelSpan", "w788448": "twistedPlane",
    "hyp": "frameHyperplane", "w705900": "mem_standardHyperplane",
    "w546812": "isCompl_line_hyperplane", "w214036": "mem_weightSpace_iff",
    "w512122": "mem_frameImage_iff", "w454582": "frameImage_eq",
    "w650187": "frameImage_span", "w981806": "frameVector_identity",
    "v646410": "mul_apply_vector", "w417160": "gradedBy_of_le_weightSpace",
    "w586894": "shear_pivot_vector", "w802987": "shear_fixes_of_zero",
    "w371780": "shear_fixes_other_basis", "w459569": "shear_pivot_coordinate",
    "w743046": "shear_preserves_weights", "w657456": "scaleCoordinate",
    "w720782": "scaleCoordinate_apply", "w285618": "scaleCoordinate_pivot",
    "w769174": "scaleCoordinate_other", "w028503": "scaleCoordinate_basis",
    "w794346": "scaleCoordinate_other_basis", "w561255": "scaleCoordinate_zero_iff",
    "w296183": "scaleCoordinate_preserves_weights", "w598421": "transposeCoordinates",
    "w860378": "transposeCoordinates_basis", "w002594": "exists_frame_two_coordinates",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w357961.w080701", "open BlockSubmodule")
    text = text.replace("w080701.v099498", "frameVector")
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
            raise ValueError("Check two-coordinates ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
