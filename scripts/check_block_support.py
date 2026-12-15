"""Replay all of P.M28404 in the identity frame."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-block-support"
FILE = "RationalAbc/LocalEstimate/BlockSupport.lean"
MODULE = "P.M28404"
NAMES = {
    "co": "supported", "w978653": "hyperplane_eq_supported", "w414776": "span_eq_supported",
    "w528877": "mem_hyperplane", "w705636": "finite_support_fg",
    "w014114": "cofinite_support_containsTail", "w881579": "isCompl_supported",
    "w080881": "isCompl_of_coord_one", "w079863": "hyperplane_containsTail",
    "v777704": "nonzeroLevel", "w442990": "nonzeroLevel_zero", "w897848": "nonzeroLevel_apply",
    "w963056": "sum_nonzeroLevel", "w875545": "supported_complement",
    "w828692": "split_at_level",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates",
    "w804277": "GaussianGrid.BlockSupport", "w943200": "BlockSubmodule",
    "w617383": "BlockVector", "v663444": "basisVector", "w415338": "ContainsTail",
}


def body(source, teaching=False):
    # Only the identity frame is used. Its basis action reduces to
    # basisVector by P.M60767:21, checked in check_grid_support.
    text = stripped(source).replace("hyp (1 : w234091 p m)", "hyperplane p m")
    text = text.replace("open w357961.w080701", "open BlockSubmodule")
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
            raise ValueError("Check block support ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
