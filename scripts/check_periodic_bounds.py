"""Replay all of P.M44548 on the shared spectral calculus."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-periodic-bounds"
FILE = "RationalAbc/LocalEstimate/PeriodicBounds.lean"
MODULE = "P.M44548"
NAMES = {
    "w949109": "HasGridPeriod", "w452713": "apply_remainder", "v286093": "PeriodicBound",
    "w574338": "of_cancels", "w305471": "of_stepError", "v791575": "unitAction",
    "v274980": "map_iff", "w796761": "mapsSteps_of_separately_periodic",
    "w561151": "periodicBound_add", "w950161": "torus_add_stepError",
    "w546948": "periodicBound_refine", "w191846": "periodicBound_of_binomial",
    "w734129": "hexpand", "w509634": "UniformPeriodicBound",
    "w051283": "of_uniformStepError", "w932081": "of_finite_partition",
}
SHARED = {
    "w420018": "MeasureLattice", "v371112": "indicator_one", "w746031": "CancelsOnSteps",
    "w224517": "opposite", "v747052": "SubmoduleModel", "w322504": "ValuedSpace",
    "w481656": "CountableFibers", "v902640": "of_int", "w571012": "cellEval",
    "w409202": "cellEval_mul", "w816164": "OppositePair", "w697109": "CommutesWith",
    "w196339": "map_spectralEval", "w988799": "swap_spectralEval",
    "w233240": "commutesWith_iff_stable_steps", "w961386": "commutesWith_spectralEval",
    "w037675": "floorIndex", "w808315": "torus_val",
    "w509382": "SquareIntegrableCoordinate", "w094551": "coordinatePair",
    "w668163": "spectralEval_coordinatePair", "w249114": "UniformStepError",
    "v879065": "SpectralOperator", "w287216": "unitAction", "w169362": "mapHalf",
    "w232054": "SlotTransport.map_steps", "w480367": "of_stable",
    "w442605": "of_source_stepError", "w397566": "of_target_stepError",
    "w117696": "stepError_unitAction_iff", "w289513": "PreservesLength",
    "w307823": "PeriodTests", "w593591": "indicatorSets", "w710340": "span_mul_closed",
    "w921758": "indicatorSets_ring", "w648243": "mapsSteps_of_span",
    "w263713": "mapsSteps_comp_measurable", "w049869": "measurable_of_indicator_mem",
    "w519623": "inverse_cellEval_units", "w064203": "measurable_floorIndex",
    "w117665": "countable_floorIndex", "w126143": "floorIndex_add_period",
    "v040221": "periodRemainder", "w622362": "measurable_periodRemainder",
    "w295067": "periodic_periodRemainder", "w047138": "periodic_apply_remainder",
    "w978511": "expand_periodic_binomial", "w728945": "floorIndex_refine",
    "w265994": "periodicSteps", "w384171": "periodic_div_pow",
    "w533974": "periodicSteps_mul", "w601304": "floorIndex_remainder",
    "w416971": "tendsto_floorIndex_div", "w780361": "measurable_remainder_of_steps",
    "w443008": "hperiod", "w357961": "LinearSystems", "w560388": "Coordinates",
    "w615494": "chooseWeight", "v688623": "spectralEval", "w522434": "spectralEval_stable",
    "w623087": "StepError", "w633124": "MapsSteps", "w766448": "measurable",
    "w807418": "down", "v480196": "swap", "v193183": "remove_shift",
}


def raw_names(text):
    # The two new methods of the shared coordinate predicate need distinct names in replay.
    for method in ["add", "mul"]:
        for obj in ["w509382", "H₁"]:
            text = text.replace(f"{obj}.{method}", f"{obj}.archive_{method}")
    return text


def body(source, teaching=False):
    text = stripped(source).replace("open w903466 w357961.w080701 w307823",
        "open scoped RationalAbcReading.Lifts.MetricCone\nopen GaussianGrid PeriodTests OppositePair RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation")
    text = text.replace("M.F", "M.UnitFiltration").replace("tov747052", "toSubmoduleModel").replace(".tor ", ".torus ")
    if not teaching:
        text = raw_names(text)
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
            raise ValueError("Check periodic-bounds ledger")
    names = [(READING + "." + rename(raw_names(r["source_name"]), SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
