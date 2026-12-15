"""Compare the eight Gaussian projector lemmas of archive P.M50209."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_geometry_support import READING, index
from check_local_geometry import rename, stripped

TABLE = "abc-gaussian-projectors"
FILE = "RationalAbc/LocalEstimate/GaussianProjectors.lean"
GRID = "RationalAbc/LocalEstimate/GridInputs.lean"
MODULE = "P.M50209"
NAMES = {
    "w217454": "cell_idempotent", "w757672": "operatorImage_cell",
    "w003749": "operatorImage_one_sub_cell", "w509695": "commute_cell_of_stable",
    "w810375": "cell_eq_indicator_eval", "w148017": "cell_projector_list",
    "w154790": "squareIntegrable_first", "w001824": "floorCell_eq_orderedProduct",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates", "w779380": "GaussianGrid",
    "w080701": "Coordinates.GaussianGrid", "w322504": "ValuedSpace",
    "w646443": "PrimeFieldClosure", "w207321": "GaussianModel", "v080436": "PairSample",
    "w789414": "cell_action", "v825352": "operatorImage", "v879065": "SpectralOperator",
    "Stab": "Stabilizes", "w839227": "commute_of_stable_images", "w571012": "cellEval",
    "w218043": "image", "w999259": "operatorImage_cellEval", "v371112": "indicator_one",
    "w086005": "cellEval_add", "w165171": "cellEval_one", "v747052": "SubmoduleModel",
    "w311867": "projector_eq_of_ranges_eq", "w409202": "cellEval_mul",
    "w766448": "measurable", "w509382": "SquareIntegrableCoordinate",
    "w733344": "gaussianPairs", "w816164": "OppositePair", "w807418": "down",
    "w441847": "floorCell", "w836132": "orderedProduct", "v780494": "floorProjector",
    "w037675": "floorIndex", "w631184": "coordinatePair_eq", "w668163": "spectralEval_coordinatePair",
}


def ledger(source):
    files = {f: index(f, (ROOT / f).read_text()) for f in [FILE, GRID]}
    for line, (kind, name) in index(MODULE, source).items():
        dest = READING + "." + rename(name, SHARED | NAMES, MODULE)
        matches = [(f, i) for f, targets in files.items() for i, item in targets.items() if item == (kind, dest)]
        (file, loc), = matches
        yield dict(project="project-11", source_module=MODULE, source_line=line,
                   source_name=name, kind=kind, reading_name=dest, reading_file=file,
                   reading_line=loc)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check Gaussian projectors ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return "\n".join(["noncomputable section", "namespace " + READING,
                      rename(stripped(source), SHARED, MODULE), "end " + READING, "end\n",
                      CHECK_PAIRS.replace("PAIRS", pairs)])


SUITES = {TABLE: comparisons}
