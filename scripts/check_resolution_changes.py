"""Compare all changes of integer resolution in archive P.M92882."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_geometry_support import READING, index
from check_local_geometry import rename, stripped
import check_resolution_filtrations as resolution

TABLE = "abc-resolution-changes"
MODULE = "P.M92882"
FILE = "RationalAbc/LocalEstimate/ResolutionChanges.lean"
INTEGER = "RationalAbc/LocalEstimate/IntegerResolution.lean"
REUSED = {13, 16, 21, 24, 36, 78, 81}
SHARED = resolution.SHARED | resolution.NAMES | {
    "w264258": "IntegerResolution", "v825352": "operatorImage", "Stab": "Stabilizes",
    "w222264": "sameLength",
}
NAMES = {
    "w887587": "ext_blocks", "w026292": "mul_eq_sum", "w143452": "mul_eq_single",
    "w355193": "mul_eq_zero", "w703568": "proj_mul_eq_zero_of_image_le",
    "w656285": "proj_mul_eq_zero_of_image_le_below", "w041940": "proj_mul_eq_zero_of_image_le_atLeast",
    "w100972": "diagonal_block", "w606318": "diagonal_stabilizes_atLeast",
    "w316146": "below_reflected", "w654438": "reflected_proj", "w498013": "reflected_diagonal",
    "w729955": "length_atLeast_sub", "w763920": "exists_of_same_below",
    "w672260": "triangular", "w385906": "diagonal_id", "w100699": "change_left_inv",
    "w895897": "map_atLeast_change", "w838190": "change_triangular",
    "w114258": "change_diagonal", "w446514": "reverse_change_triangular",
}


def body(source, teaching=False):
    text = rename(stripped(source), SHARED | NAMES if teaching else SHARED, MODULE)
    return "\n".join(["noncomputable section", "namespace " + READING,
                      text, "end " + READING, "end\n"])


def ledger(source):
    targets = {path: {item: line for line, item in index(path, (ROOT / path).read_text()).items()}
               for path in [FILE, INTEGER]}
    for line, (kind, name) in index(MODULE, source).items():
        path = INTEGER if int(line) in REUSED else FILE
        target = READING + "." + rename(name, SHARED | NAMES, MODULE)
        loc = targets[path].pop((kind, target))
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=target, reading_file=path, reading_line=loc)
    if targets[FILE]:
        raise ValueError("Unexpected declaration in " + FILE)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check resolution changes ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
