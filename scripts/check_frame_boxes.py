"""Replay all of P.M91774 on the shared block coordinates."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-frame-boxes"
FILE = "RationalAbc/LocalEstimate/FrameBoxes.lean"
MODULE = "P.M91774"
NAMES = {
    "w389867": "GaussianGrid.FrameBoxes", "v534788": "pow_eq_zero_of_ge",
    "w541646": "full_pow_dvd_iff", "w041996": "pow_dvd_natCast_iff",
    "w011503": "pow_dvd_pow_mul_iff", "w267035": "pow_ne_zero_of_le",
    "w230817": "digit_zero_eq_zero_iff", "w382320": "addOrderOf_complementary_pow",
    "box": "divisibilityBox", "v936090": "mem_divisibilityBox",
    "w457169": "smul_frameVector_mem", "w827695": "expand_in_frame",
    "w205863": "divisibilityBox_le_of_generators", "w957646": "antitone_boxes",
    "w426821": "sup_boxes", "w208476": "inf_boxes", "w360789": "box_zero",
    "w514001": "box_full", "w933732": "span_eq_box", "w975285": "isCompl_spans",
    "w342276": "frameTail_eq_box", "w941024": "framePrefix_eq_box",
    "w719597": "full_prefix_eq_span", "w484661": "exists_twisted_frame",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates",
    "w389867": "GaussianGrid.RawFrameBoxes", "w080701": "GaussianGrid",
    "w617383": "BlockVector", "w234091": "BlockFrame", "w943200": "BlockSubmodule",
    "v099498": "frameVector", "v663444": "basisVector", "v930599": "framePrefix",
    "w278090": "frameTail", "w117678": "residueDigit", "w511416": "residueAt_eq_iff",
    "w659106": "residueAt_castHom", "w837940": "shear_apply",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w080701\n", "")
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
            raise ValueError("Check frame boxes ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
