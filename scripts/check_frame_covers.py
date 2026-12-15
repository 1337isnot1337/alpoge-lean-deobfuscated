"""Replay all of P.M76041 using supported rank-one changes."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-frame-covers"
FILE = "RationalAbc/LocalEstimate/FrameCovers.lean"
MODULE = "P.M76041"
NAMES = {
    "w901268": "GaussianGrid.FrameCovers", "w566990": "chain_of_finite_interval",
    "gen": "generator", "w809505": "generator_mem", "w523857": "prefix_le_iff",
    "w261879": "pow_succ_eq_zero", "w707265": "subtract_basis_multiples",
    "w596705": "subtract_generator_multiples", "w801137": "isUnit_or_prime_dvd",
    "w168708": "sub_smul_mem_of_cover", "w465401": "prime_smul_mem_of_cover",
    "w933655": "decrement_unique_missing", "w005695": "diagonalize_cover",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates",
    "w901268": "GaussianGrid.RawFrameCovers", "w234091": "BlockFrame",
    "w617383": "BlockVector", "v099498": "frameVector", "v930599": "framePrefix",
    "w943200": "BlockSubmodule", "w666990": "finiteBasisChanges",
    "w231743": "SupportedBelow", "v663444": "basisVector", "w703576": "FiniteFrames",
    "w269636": "rankOneChange", "w250638": "supportedBelow_rankOneChange",
    "w164886": "single_mem_coordinateSpan", "w539349": "rankOneChange_apply",
    "w305471": "onBasis", "w278090": "offBlock", "w660186": "supported",
    "w043798": "column", "w511153": "cover", "w573381": "hv", "w118672": "prefixEq",
    "w401332": "level_bound", "w029025": "reduced",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w080701\n", "")
    text = text.replace("simp [ψ, ", "simp [ψ, basisVector, ")
    text = text.replace("have w118672 : ∀", "have otherColumns : ∀")
    text = text.replace("w118672 l", "otherColumns l")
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
            raise ValueError("Check frame-covers ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
