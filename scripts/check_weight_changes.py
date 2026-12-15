"""Replay all of P.M18057 on weighted block frames."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-weight-changes"
FILE = "RationalAbc/LocalEstimate/WeightChanges.lean"
MODULE = "P.M18057"
NAMES = {
    "w214036": "mem_weightSpace_iff", "w512122": "mem_frameImage_iff",
    "w454582": "frameImage_eq", "w650187": "frameImage_span",
    "w981806": "frameVector_identity", "v646410": "mul_apply_vector",
    "w417160": "gradedBy_of_le_weightSpace", "w586894": "shear_pivot_vector",
    "w802987": "shear_fixes_of_zero", "w371780": "shear_fixes_other_basis",
    "w459569": "shear_pivot_coordinate", "w743046": "shear_preserves_weights",
    "w657456": "scaleCoordinate", "w720782": "scaleCoordinate_apply",
    "w285618": "scaleCoordinate_pivot", "w769174": "scaleCoordinate_other",
    "w028503": "scaleCoordinate_basis", "w794346": "scaleCoordinate_other_basis",
    "w561255": "scaleCoordinate_zero_iff", "w296183": "scaleCoordinate_preserves_weights",
    "w598421": "transposeCoordinates", "w860378": "transposeCoordinates_basis",
    "w002594": "exists_frame_two_coordinates",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates.GaussianGrid",
    "w234091": "BlockFrame", "w943200": "BlockSubmodule", "w617383": "BlockVector",
    "v481252": "BlockFrame.image", "v663444": "basisVector", "v657442": "vectorSpan",
    "w796965": "weightSpace", "w161170": "CarriesWeights", "w735106": "GradedBy",
    "w519805": "BlockFrame.shear", "w892202": "BlockFrame.shear_apply",
    "w703576": "FiniteFrames", "w269636": "rankOneChange", "w539349": "rankOneChange_apply",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w357961.w080701", "").replace("w080701.v099498", "frameVector")
    text = text.replace("w161170.mul ", "w161170.mul " if teaching else "w161170.archive_mul ")
    text = text.replace("w892202, Finsupp.single_eq_same", "w892202, v663444, Finsupp.single_eq_same")
    text = text.replace("w720782, Finsupp.single_eq", "w720782, v663444, Finsupp.single_eq")
    text = text.replace("v663444 b) (by simp)", "v663444 b) (by simp [v663444])")
    text = text.replace("simp [w720782, sub_mul", "simp [w720782, v663444, sub_mul")
    text = text.replace("]; rfl", "] <;> rfl")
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
            raise ValueError("Check weight-changes ledger")
    names = [(READING + "." + rename(r["source_name"].replace("w161170.mul", "w161170.archive_mul"), SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
