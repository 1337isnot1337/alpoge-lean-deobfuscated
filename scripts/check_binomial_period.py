"""Replay all of P.M49038 in prime characteristic."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-binomial-period"
FILE = "RationalAbc/LocalEstimate/BinomialPeriod.lean"
MODULE = "P.M49038"
NAMES = {
    "w072085": "PeriodicBinomial", "w744038": "choose_add_prime_pow",
    "w583052": "choose_add_prime_pow_mul", "w033157": "nat_choose_at_multiple",
    "w403875": "int_choose_at_multiple", "w713276": "hne", "w157548": "hquot",
}
SHARED = {
    "w357961": "LinearSystems", "w080701": "Coordinates.GaussianGrid",
    "w072085": "RawPeriodicBinomial",
}


def body(source, teaching=False):
    text = stripped(source)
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
            raise ValueError("Check binomial-period ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
