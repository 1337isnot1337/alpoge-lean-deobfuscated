"""Replay archive P.M94311 and compare each shift estimate or action."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_geometry_support import READING, index
from check_local_geometry import rename, stripped

TABLE = "abc-step-errors"
MODULE = "P.M94311"
DIR = "RationalAbc/LocalEstimate/"
FILE = DIR + "StepErrors.lean"
SPECTRAL = DIR + "SpectralTransport.lean"
SLOT = DIR + "SlotEstimates.lean"
TRANSPORT = DIR + "SlotTransport.lean"
# SpectralTransport uses the default Lean-generated name for this instance.
ACTION = "instMulActionSubtypeOrderIsoMemSubgroupValuePreservingAutosLatticeFiltration"
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates.GaussianGrid",
    "w903466": "MetricCone", "w694147": "CompleteValuedLattice", "w560912": "LatticeFiltration",
    "v470658": "mapPreserving", "w464533": "mapPreserving_box", "w530770": "coneInner",
    "w008466": "coneInner_mapPreserving", "v777704": "indicatorFiltration", "w051598": "map_indicator",
    "w746031": "CancelsOnSteps", "w911999": "CancelsOnIndicator", "w823686": "step_box",
    "w880964": "IsOpposite", "w527326": "undo_shift", "w322504": "ValuedSpace",
    "tov747052": "toSubmoduleModel", "w775052": "endomorphismAlgebra", "v945542": "mapEnd",
    "v747052": "SubmoduleModel", "w508141": "mapEnd_inv_after_unit", "w412393": "mapEnd_unit_after_inv",
    "w316784": "mapEnd_mono", "w221558": "length_mapEnd_unit", "w830938": "mapEnd_one",
    "w135733": "mapEnd_mul", "w696799": "LengthAction", "w880008": "preservesLength",
    "v171196": "app_le_iff", "w553964": "length", "w389041": "exists_endomorphismAlgebraHom",
    "w289513": "PreservesLength", "w842033": "mapUnitFiltration", "Stab": "Stabilizes",
    "w661116": "mapEnd_zero", "w588601": "mapEnd_add_le", "w245241": "mapEnd_smul_le",
    "w989222": "mapEnd_iSup",
}
NAMES = {
    "w623087": "StepError", "w033884": "valuePreservingAutos", "w927538": "step_smul",
    "w658576": "smul_box", "w335579": "coneInner_smul_pair", "w565864": "smul_indicator",
    "w990904": "cancelsOnSteps_smul", "w403448": "cancel", "w592140": "map_box_step_le",
    "v419109": "refl", "v193183": "remove_shift", "w249114": "UniformStepError",
    "v712382": "of_eq", "w932081": "of_finite_partition", "v879065": "SpectralOperator",
    "w633124": "MapsSteps", "w287216": "unitAction", "w769543": "step_unitAction",
    "w088339": "inverse_app_unit", "w886527": "lengthActionHom",
    "w520144": "SlotTransport.operators", "w147806": "app_mapEnd", "w169362": "mapHalf",
    "w465441": "step_mapHalf", "w166058": "mapHalf_unitAction",
    "w088271": "stepError_mapHalf_iff", "w232054": "SlotTransport.map_steps",
    "w644171": "lengthActionHom_mul_unitAction", "w480367": "of_stable",
    "v665726": "zero", "w442605": "of_source_stepError", "w397566": "of_target_stepError",
    "w949843": "unitAction_source", "w092585": "unitAction_target", "w117696": "stepError_unitAction_iff",
    "sourceAction": ACTION,
}


def body(source, teaching=False):
    text = stripped(source).replace("M.F", "M.UnitFiltration").replace("M'.F", "M'.UnitFiltration")
    text = text.replace("open w903466 w357961.w080701", "open w903466")
    text = text.replace("instance : MulAction", "instance sourceAction : MulAction")
    text = text.replace(":= lt_sub_iff_add_lt.1 hb",
                        ":= Set.mem_Iio.mpr (lt_sub_iff_add_lt.mp (Set.mem_Iio.mp hb))")
    return "\n".join(["noncomputable section", "namespace " + READING, "open RationalAbcReading.Lifts",
                      rename(text, SHARED | NAMES if teaching else SHARED, MODULE),
                      "end " + READING, "end\n"])


def provider(n):
    if n in (20, 26, 117, 121, 144, 146):
        return SPECTRAL
    if n in (43, 119, 164, 165, 168, 176):
        return SLOT
    if n in (143, 155):
        return TRANSPORT
    return FILE


def ledger(source):
    targets = {}
    for path in (FILE, SPECTRAL, SLOT, TRANSPORT):
        text = (ROOT / path).read_text().replace("instance {L : Type*}", "instance " + ACTION + " {L : Type*}")
        targets[path] = {item: line for line, item in index(path, text).items()}
    # Use a fixed replay name for the anonymous MulAction instance.
    tagged = source.replace("instance : MulAction", "instance sourceAction : MulAction")
    for line, (kind, name) in index(MODULE, tagged).items():
        path = provider(int(line))
        target = READING + "." + rename(name, SHARED | NAMES, MODULE)
        loc = targets[path].pop((kind, target))
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name.replace("sourceAction", "<anonymous:26>"), kind=kind,
                   reading_name=target, reading_file=path, reading_line=loc)
    if targets[FILE]:
        raise ValueError("Unexpected declaration in " + FILE)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check step errors ledger")
    def replay_name(row):
        raw = row["source_name"].replace("<anonymous:26>", "sourceAction")
        return READING + "." + rename(raw, SHARED, MODULE)
    pairs = ",\n    ".join(f"(`{replay_name(row)}, `{row['reading_name']})" for row in rows)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
