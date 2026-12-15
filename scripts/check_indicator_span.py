"""Replay all of P.M98863 in the shared spectral calculus."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-indicator-span"
FILE = "RationalAbc/LocalEstimate/IndicatorSpan.lean"
MODULE = "P.M98863"
NAMES = {
    "w307823": "PeriodTests", "w593591": "indicatorSets", "w710340": "span_mul_closed",
    "w921758": "indicatorSets_ring", "w648243": "mapsSteps_of_span",
    "w263713": "mapsSteps_comp_measurable", "w049869": "measurable_of_indicator_mem",
    "w519623": "inverse_cellEval_units", "w064203": "measurable_floorIndex",
    "w117665": "countable_floorIndex", "w126143": "floorIndex_add_period",
    "v040221": "periodRemainder", "w622362": "measurable_periodRemainder",
    "w295067": "periodic_periodRemainder", "w047138": "periodic_apply_remainder",
}
SHARED = {
    "v665726": "zero", "w420018": "MeasureLattice", "w903466": "MetricCone",
    "w322504": "ValuedSpace", "w481656": "CountableFibers", "v902640": "of_int",
    "w571012": "cellEval", "w165171": "cellEval_one", "w409202": "cellEval_mul",
    "w086005": "cellEval_add", "w148283": "cellEval_smul",
    "w099887": "mapsSteps_of_generating_ring", "w037675": "floorIndex",
    "v879065": "SpectralOperator", "w357961": "LinearSystems", "w560388": "Coordinates",
    "w307823": "RawPeriodTests", "w080701": "Coordinates.GaussianGrid",
    "w633124": "MapsSteps", "w766448": "measurable", "w361913": "countable_range",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w903466 w357961.w080701", "open GaussianGrid").replace("M.F", "M.UnitFiltration")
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
            raise ValueError("Check indicator-span ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
