"""Replay the seven project-11 declarations of P.M68437 on the shared coordinate law."""

import csv

from check_abc import CHECK_PAIRS, ROOT, declarations, original
from check_local_geometry import rename

TABLE = "abc-box-shear"
FILE = "RationalAbc/LocalEstimate/BoxShear.lean"
READING = "RationalAbcReading.Preliminary.ResidueSampling.Coordinates"
MODULE = "P.M68437"
SUPPORT = {"w226370": "IntegerSample", "w237030": "tupleLaw",
           "w265253": "NearBox", "w626543": "updateRow"}
TARGETS = {"w858697": "ShiftEstimate", "w856452": "ShearEstimate",
           "w466855": "variation_equiv_le", "w447244": "split_box",
           "w396206": "outside_box_null", "w403868": "shift_estimate",
           "w893123": "shear_estimate"}
SHARED = {
    "w131897": "Outcome", "w682678": "measure", "Loc": "IsLocal",
    "w514042": "variation", "w631431": "boxLaw", "w095889": "variation_map_le",
    "w594725": "Box", "w865550": "split_independent_coordinate",
    "w141586": "project_injective", "w933018": "boxLaw_outside",
    "w985434": "variation_of_parameterized_map", "w966531": "variation_translate_boxLaw",
    "w460993": "variation_triangle",
}


def ledger(source):
    targets = {item: line for line, item in declarations(
        FILE, (ROOT / FILE).read_text(encoding="utf-8")).items()}
    for line, (kind, name) in declarations(MODULE, source).items():
        target = READING + "." + TARGETS[name.removeprefix("w403962.")]
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=FILE,
                   reading_line=targets.pop((kind, target)))
    if {name for _, name in targets} != {READING + "." + n for n in SUPPORT.values()}:
        raise ValueError("Unexpected supporting declarations in box shear")


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check the box shear ledger")
    shared = original(directory, "P.M63113", (12, 19), (31, 32))
    body = original(directory, MODULE, (16, 112))
    body = body.replace("w080701.Loc.v361912", "IsLocal.tuple")
    measurable = original(directory, "P.M60024", (138, 139))
    pairs = ",\n    ".join(f"(`BoxShearSource.{r['source_name']}, `{r['reading_name']})"
                           for r in rows)
    return "\n".join([
        "noncomputable section", "namespace BoxShearSource.w403962",
        "open MeasureTheory RationalAbcReading.Preliminary.ResidueSampling " + READING,
        "section", rename(shared, SHARED, "P.M63113"), "end",
        *(f"example : @{old} = @{new} := rfl" for old, new in SUPPORT.items()),
        rename(measurable, SHARED | {"w208564": "IsLocal.measurable"}, "P.M60024"),
        rename(body, SHARED, MODULE), "end BoxShearSource.w403962", "end",
        CHECK_PAIRS.replace("PAIRS", pairs),
    ])


SUITES = {TABLE: comparisons}
