"""Replay P.M11033 on the shared spectral evaluation."""

import csv

from check_abc import ROOT, original
from check_geometry_support import ISOLATED, READING, TRANSPORT, index
from check_local_geometry import rename, stripped

TABLE = "abc-fiber-induction"
FILE = "RationalAbc/LocalEstimate/FiberInduction.lean"
MODULES = ("P.M11033",)
NAMES = {
    "w357961": "LinearSystems", "w560388": "Coordinates", "w079682": "GaussianGrid",
    "w125775": "instMeas", "w420018": "MeasureLattice", "w322504": "ValuedSpace",
    "v857391": "operatorRank", "w481656": "CountableFibers", "w571012": "cellEval",
    "w908007": "operatorRank_cellEval_sub", "w361913": "countable_range",
    "v556251": "FiberInduction", "v665726": "zero", "v774571": "indicator_compl",
    "v003453": "indicator_inter", "v005054": "indicator_union", "v021713": "indicator_iUnion",
    "v371112": "indicator_one", "v327114": "restrict_to_finset",
    "w084300": "of_dense_rays", "w152476": "tendsto_operatorRank_cellEval_sub",
    "w567507": "pF", "w766448": "meas",
}


def body(sources, prefix):
    module, = MODULES
    text = stripped(sources[module]).replace(".w766448", ".measurable")
    return "\n".join([
        "noncomputable section", "namespace " + prefix,
        "open " + READING + " " + READING + ".LinearSystems " + READING + ".LinearSystems.Coordinates",
        rename(text, NAMES, module), "end " + prefix, "end\n",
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
        raise ValueError("Unmapped fiber induction declarations")


def comparisons(directory):
    sources = {module: original(directory, module) for module in MODULES}
    rows = list(ledger(sources))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check fiber inductions ledger")
    targets = ",\n    ".join("`" + r["reading_name"] for r in rows)
    check = TRANSPORT.replace("NAMES", targets).replace("THEOREM_INSTANCES", "")
    return body(sources, ISOLATED) + check.replace("EXPECTED_VALUES", "0")


SUITES = {TABLE: comparisons}
