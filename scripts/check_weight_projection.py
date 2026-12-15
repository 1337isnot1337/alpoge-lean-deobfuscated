"""Replay all of P.M83263 on the shared frame geometry."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-weight-projection"
FILE = "RationalAbc/LocalEstimate/WeightProjection.lean"
MODULE = "P.M83263"
NAMES = {
    "w354077": "WeightProjection", "w814697": "join_projection",
    "w788490": "meet_projection", "w895972": "ideal_eq_prime_power",
    "w874673": "submodule_of_line", "w803625": "levelSpan_le",
    "w170315": "disjoint_of_le_hyperplane", "w113902": "other_line_le_hyperplane",
    "w818459": "isCompl_basis_hyperplane", "w843013": "image_eraseCoordinate",
    "w272689": "gradedBy_single", "w411773": "off_coordinate", "w069986": "surj",
    "w154100": "erase_apply", "w573381": "hv",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates.GaussianGrid",
    "w354077": "RawWeightProjection", "w234091": "BlockFrame", "w943200": "BlockSubmodule",
    "w617383": "BlockVector", "v663444": "basisVector", "v657442": "vectorSpan",
    "w314679": "eraseCoordinate", "w546812": "isCompl_line_hyperplane",
    "w995239": "frameHyperplane_containsTail", "w735106": "GradedBy",
    "v642264": "levelSpan", "w858603": "AvoidsOrContains",
    "w705900": "mem_standardHyperplane", "hyp": "frameHyperplane",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w357961.w080701", "open BlockSubmodule")
    text = text.replace("w080701.v099498", "frameVector")
    text = text.replace("by simp [w314679]", "by simp [w314679, v663444]")
    text = text.replace("line _)), by simp", "line _)), by simp [v663444]")
    text = text.replace("by simpa using h0", "by simpa [v663444] using h0")
    text = text.replace("rw [Submodule.mem_map, Submodule.mem_inf, w705900]", "rw [Submodule.mem_map, Submodule.mem_inf, show w ∈ hyp (1 : w234091 p m) a ↔ w a = 0 from w705900]")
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
            raise ValueError("Check weight-projection ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
