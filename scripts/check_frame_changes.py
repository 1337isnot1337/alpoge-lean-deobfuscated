"""Replay all of P.M05139 on the shared finite basis changes."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-frame-changes"
FILE = "RationalAbc/LocalEstimate/FrameChanges.lean"
MODULE = "P.M05139"
NAMES = {
    "w703576": "FiniteFrames", "v657442": "coordinateSpan", "w094216": "mem_coordinateSpan",
    "w164886": "single_mem_coordinateSpan", "w513227": "coordinateSpan_eq_span",
    "w305617": "map_mem_initial", "w178843": "fixes_tail", "w528022": "split_vector",
    "w461876": "initial_tail_eq_zero", "w008213": "supportedBelow_one",
    "w185742": "supportedBelow_mono", "w051850": "supportedBelow_mul",
    "w337071": "mem_initial_of_map", "w435398": "supportedBelow_inv",
    "w527341": "map_initial", "w269636": "rankOneChange", "w539349": "rankOneChange_apply",
    "w250638": "supportedBelow_rankOneChange", "w431203": "expand_initial",
    "w908931": "isUnit_permuted_matrix", "w474599": "finrank_coordinateSpan",
    "w345160": "extend_initial_basis", "v230108": "extend_independent_set",
    "w609766": "independent_union_of_bases", "w442845": "simultaneous_coordinates",
}
SHARED = {
    "w357961": "LinearSystems", "w080701": "Coordinates.GaussianGrid",
    "w703576": "RawFiniteFrames", "w666990": "finiteBasisChanges",
    "w231743": "SupportedBelow", "w542239": "independent", "w592866": "spans",
    "w573381": "hv",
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
            raise ValueError("Check frame-changes ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
