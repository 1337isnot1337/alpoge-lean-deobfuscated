"""Replay the cell closure construction of archive P.M38440."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-cell-cancellation"
FILE = "RationalAbc/LocalEstimate/CellCancellation.lean"
MODULE = "P.M38440"
NAMES = {
    "w727204": "closedStepFamily_cancelling", "w454229": "cellMeasurableSpace",
    "w151324": "cellMeasurable_of_rays", "w480638": "cell_preimage_mem_of_rays",
}
SHARED = {
    "w357961": "LinearSystems", "w560912": "LatticeFiltration", "w694147": "CompleteValuedLattice",
    "w880964": "IsOpposite", "w911999": "CancelsOnIndicator", "w481926": "ClosedStepFamily",
    "w426676": "cancelsOnIndicator_closed", "w420018": "MeasureLattice", "w476128": "cell_empty",
    "w600719": "cellUniv", "w644102": "cell_iUnion", "w067334": "cell_iInter",
    "v763523": "iSup_mem", "v884146": "iInf_mem", "w807418": "down", "w766448": "hMeasurable",
}


def body(source, teaching=False):
    return "\n".join(["noncomputable section", "namespace " + READING,
                      rename(stripped(source), SHARED | NAMES if teaching else SHARED, MODULE),
                      "end " + READING, "end\n"])


def ledger(source):
    return source_rows(FILE, {MODULE: source}, SHARED | NAMES)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check cell cancellation ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
