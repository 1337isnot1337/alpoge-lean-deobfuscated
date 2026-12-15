"""Replay all of P.M59303 by induction over finite chains of covers."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-frame-diagonalization"
FILE = "RationalAbc/LocalEstimate/FrameDiagonalization.lean"
MODULE = "P.M59303"
NAMES = {
    "w560388": "Coordinates.GaussianGrid.BlockSubmodule", "w684164": "finite_cover_chain",
    "w707779": "standard_initial_prefix", "w859952": "diagonalize_initial",
    "w528022": "exists_diagonal_frame", "w617117": "induction_on_levels",
}
SHARED = {
    "w357961": "LinearSystems",
    "w560388": "Coordinates.GaussianGrid.BlockSubmodule.RawDiagonalization",
    "w943200": "BlockSubmodule", "w617383": "BlockVector", "w738029": "fg_iff_finite",
    "w901268": "FrameCovers", "w566990": "chain_of_finite_interval", "low": "initialBlock",
    "v930599": "framePrefix", "w234091": "BlockFrame", "v663444": "basisVector",
    "w523857": "prefix_le_iff", "w809505": "generator_mem", "w666990": "finiteBasisChanges",
    "w231743": "SupportedBelow", "w458535": "fg_initialBlock", "w703576": "FiniteFrames",
    "w008213": "supportedBelow_one", "w435398": "supportedBelow_inv", "w511153": "cover",
    "w005695": "diagonalize_cover", "w051850": "supportedBelow_mul",
    "w480725": "Admissible", "v265048": "DiagonalIn", "w049001": "fg_iff_le_initialBlock",
    "w118672": "tailEq", "w278090": "frameTail", "w024065": "split_off_tail",
    "w938530": "fg_of_le",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w080701\n", "")
    text = text.replace("w901268.gen", "w901268.generator")
    text = text.replace("pos, w118672", "pos, prefixEq").replace("← w118672]", "← prefixEq]")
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
            raise ValueError("Check frame-diagonalization ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
