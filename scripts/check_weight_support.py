"""Replay all of P.M73641 on coordinates of finitely generated submodules."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-weight-support"
FILE = "RationalAbc/LocalEstimate/WeightSupport.lean"
MODULE = "P.M73641"
NAMES = {
    "w777565": "coordinateSupport", "w257459": "mem_coordinateSupport",
    "w344370": "basisVector_mem_support", "w647857": "coordinateSupport_mono",
    "w056909": "map_coordinateSupport_le", "v094646": "map_eq_of_agree",
    "w487359": "finite_support_of_fg", "w053686": "exists_finite_weight",
    "v959090": "retainCoordinates", "w346070": "retainCoordinates_apply",
    "w921386": "retainCoordinates_eq_self", "w607029": "retainCoordinates_eq_zero",
    "w310035": "eraseCoordinate_apply", "w663158": "squareZeroChange",
    "w241817": "squareZeroChange_preserves_weights", "w474322": "fg_of_submodule",
    "v407508": "omit_coordinates", "v036057": "inter_off_coordinates",
    "w639897": "map_off_coordinates", "w573381": "hv",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates.GaussianGrid",
    "w248723": "WeightedFrame", "w631435": "RegularAt", "w322504": "ValuedSpace",
    "w702044": "PrimeFieldClosure", "w234091": "BlockFrame", "w943200": "BlockSubmodule",
    "w617383": "BlockVector", "v663444": "basisVector", "w796965": "weightSpace",
    "w161170": "CarriesWeights", "w314679": "eraseCoordinate",
    "w705900": "mem_standardHyperplane", "w043923": "of_graded",
    "v467638": "inter_hyperplane", "w417160": "gradedBy_of_le_weightSpace",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w903466 w357961.w080701", "open BlockSubmodule")
    text = text.replace("{X : w248723 m Ω κ}", "{ops : FrameOperations Ω} {X : w248723 m Ω κ ops}")
    text = text.replace("hyp 1", "hyperplane p m")
    text = text.replace(' p m :=\n  ⟨{ LinearMap.id + φ with', ' p m := by\n  refine ⟨{ LinearMap.id + φ with')
    text = text.replace('right_inv := fun v => by simp [h2] },\n    h0.mono fun l hl => by', 'right_inv := fun v => by simp [h2] }, ?_⟩\n  exact h0.mono fun l hl => by')
    text = text.replace('rw [hl, add_zero]⟩', 'rw [hl, add_zero]')
    text = text.replace("ext1 v; ext1; ext l; simp", "refine LinearMap.ext fun v => Finsupp.ext fun l => ?_\n      simp")
    if not teaching:
        text = text.replace("theorem congr ", "theorem archive_congr ").replace(").congr ", ").archive_congr ")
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
            raise ValueError("Check weight-support ledger")
    names = [(READING + "." + rename(r["source_name"].replace(".congr", ".archive_congr"), SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
