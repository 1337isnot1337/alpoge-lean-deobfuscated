"""Replay all of P.M95957 on prime-power residue classes."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-periodic-steps"
FILE = "RationalAbc/LocalEstimate/PeriodicSteps.lean"
MODULE = "P.M95957"
NAMES = {
    "w978511": "expand_periodic_binomial", "w728945": "floorIndex_refine",
    "w265994": "periodicSteps", "w384171": "periodic_div_pow",
    "w533974": "periodicSteps_mul", "w601304": "floorIndex_remainder",
    "w416971": "tendsto_floorIndex_div", "w780361": "measurable_remainder_of_steps",
    "w443008": "hperiod",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates", "w307823": "PeriodTests",
    "w072085": "PeriodicBinomial", "w744038": "choose_add_prime_pow",
    "w037675": "floorIndex", "w615494": "chooseWeight", "v040221": "periodRemainder",
    "w593591": "indicatorSets", "w049869": "measurable_of_indicator_mem",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w903466 w357961.w080701", "open GaussianGrid RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation")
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
            raise ValueError("Check periodic-steps ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
