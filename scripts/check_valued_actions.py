"""Replay P.M75375 and P.M55099 on the shared valued space."""

import csv

from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename, stripped

TABLE = "abc-valued-actions"
FILE = "RationalAbc/LocalEstimate/ValuedActions.lean"
MODULES = ("P.M75375", "P.M55099")
NAMES = {
    "w357961": "LinearSystems", "w322504": "ValuedSpace", "v747052": "SubmoduleModel",
    "w903466": "MetricCone", "w553964": "subspaceLength", "w842033": "mapUnitFiltration",
    "w829031": "step_mapUnitFiltration", "w483992": "isometry_mapUnitFiltration",
    "w560912": "LatticeFiltration", "w269363": "dist_mapPreserving", "w102243": "app_inf",
    "w127528": "mapUnitFiltration_box", "w464533": "mapPreserving_box",
    "w919229": "mapUnitFiltration_smul", "w903514": "mapPreserving_smul",
    "w608777": "mapUnitFiltration_zero", "w200962": "mapPreserving_zero",
    "w948989": "coneInner_mapUnitFiltration", "w530770": "coneInner", "w008466": "coneInner_mapPreserving",
    "w186187": "distribution_mapUnitFiltration", "v008408": "distribution", "w311355": "distribution_mapPreserving",
    "w612431": "mapUnitFiltration_truncate", "v311397": "truncate", "w444383": "map_truncate",
    "w253856": "opposite_mapUnitFiltration", "w880964": "IsOpposite", "v470658": "mapPreserving",
    "w696799": "LengthAction", "w880008": "preservesLength", "w289513": "PreservesLength",
    "w392085": "act", "w120855": "step_act", "w312175": "one_act", "w444935": "mul_act",
    "v670625": "mulAction", "w939713": "act_box", "w401747": "act_zero",
    "v663963": "pullback", "w358113": "pullback_act", "w568926": "Transport",
    "v420153": "projectorForOppositeSteps", "tov747052": "toSubmoduleModel",
    "w775052": "endomorphismAlgebra", "v945542": "mapEnd",
    "w009068": "exists_projector_of_isCompl", "v538817": "isCompl_of_no_atom",
    "w347271": "isCompl_opposite_steps", "w551292": "isCompl_mapEnd_idempotent",
}


def adapted(source, module):
    text = stripped(source).split("namespace w322504\n", 1)[1].rsplit("end w322504", 1)[0]
    text = text.replace("M.F", "M.UnitFiltration").replace("N.F", "N.UnitFiltration")
    text = text.replace("extends v747052.w696799", "extends SubmoduleModel.GroupAction")
    text = text.replace("  w553964 : ∀ g", "  length : ∀ g").replace("a.w553964", "a.length")
    text = text.replace("a.tow696799.v663963", "a.toGroupAction.comap2")
    return rename(text, NAMES, module).strip()


def body(sources, prefix):
    ns = prefix + ".LinearSystems.ValuedSpace"
    return "\n".join([
        "noncomputable section", "open Filter Topology MeasureTheory RationalAbcReading.Lifts",
        "open scoped NNReal ENNReal BigOperators", "universe u", "namespace " + ns,
        "open " + READING + ".LinearSystems", "open " + READING + ".LinearSystems.ValuedSpace (mapUnitFiltration subspaceLength PreservesLength)",
        *("section\n" + adapted(sources[mod], mod) + "\nend\n" for mod in MODULES),
        "end " + ns, "end\n",
    ])


def ledger(sources):
    targets = {name: (kind, loc) for loc, (kind, name) in index(FILE, (ROOT / FILE).read_text()).items()}
    for module in MODULES:
        for line, (kind, name) in index(module, sources[module]).items():
            dest = READING + "." + rename(name, NAMES, module)
            new_kind, loc = targets.pop(dest)
            if new_kind != kind:
                raise ValueError(f"Changed kind for {name}")
            yield dict(project="project-11", source_module=module, source_line=line,
                       source_name=name, kind=kind, reading_name=dest, reading_file=FILE,
                       reading_line=loc)
    if targets:
        raise ValueError("Unmapped valued action declarations")


def comparisons(directory):
    sources = {module: original(directory, module) for module in MODULES}
    rows = list(ledger(sources))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check valued actions ledger")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    # Replay the complete projector helper in the same section. The reading
    # uses its two calls directly. No whole-module claim for P.M09775.
    helper = original(directory, "P.M09775", (19, 21))
    sources["P.M55099"] = sources["P.M55099"].replace(
        "theorem w347271", helper.strip() + "\ntheorem w347271")
    return body(sources, ISOLATED) + check.replace("EXPECTED_VALUES", "3")


SUITES = {TABLE: comparisons}
