"""Compare the filtration identities and bounds of archive P.M58294."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_geometry_support import READING, index
from check_local_geometry import rename, stripped

TABLE = "abc-filtration-symmetry"
FILE = "RationalAbc/LocalEstimate/FiltrationSymmetry.lean"
GRID = "RationalAbc/LocalEstimate/SpectralTransport.lean"
MODULE = "P.M58294"
NAMES = {
    "w982359": "reverse_cancellation", "w953082": "cancelsOnIndicator_sup_inf",
    "w742688": "cancelsOnIndicator_bot", "w573892": "firstMoment_add_eq_zero",
    "w959651": "cancelsOnIndicator_top", "w428213": "cancelsOnIndicator_finset_sup",
    "w219155": "eq_of_cancelsOnSteps", "w342281": "step_inf_eq_bot_of_pos",
    "w700465": "isOpposite_of_step_inf_eq_bot", "v933416": "translate",
    "v930172": "dist_of_opposites", "w936414": "truncate_smul",
    "w929879": "dist_le_of_bounded_steps", "w074529": "dist_le_of_steps",
    "w469328": "dist_truncate_eq_of_distribution", "w348033": "map_indicator_inner_eq",
    "w293785": "map_coneInner_eq_of_step_range",
}
SHARED = {
    "v008408": "distribution", "v193183": "box_right_injective", "v311397": "truncate",
    "v463997": "firstMoment", "v470658": "mapPreserving", "v560712": "latticeDistance",
    "v758105": "dist_sq_eq", "v777704": "indicatorFiltration", "v804745": "BoundedLevels",
    "v974325": "zero_eq_const", "w040377": "step_map", "w044329": "box_eq_of_steps_and_firstMoment",
    "w044525": "coneInner_comm", "w057316": "coneInner_indicator_supermodular",
    "w098175": "opposite_formulas", "w115079": "firstMoment_box", "w120078": "coneInner_const",
    "w185575": "step_const_of_lt", "w189959": "distance_eq_sum", "w190929": "cancels_right",
    "w202104": "jointMeasure_map_of_coneInner_le", "w226703": "indicator_top",
    "w240448": "jointMeasure_swap", "w274516": "firstMoment_mapPreserving", "w305471": "hClose",
    "w309117": "map_bot_of_val_eq", "w315221": "coneInner_indicator_step", "w318804": "hReflectedIntegrable",
    "w357961": "LinearSystems", "w387374": "dist_truncate_sq", "w390320": "indicator_bot",
    "w445792": "valDist_self", "w447700": "coneInner_eq_integral_steps", "w468558": "coneInner_zero_left",
    "w495244": "integrable_snd", "w530770": "coneInner", "w542077": "sq_bounds_of_boundedLevels",
    "w560912": "LatticeFiltration", "w570824": "inf_le_step_box", "w572674": "coneInner_sum_nonpos",
    "w573381": "hVal", "w584887": "cancelsOnSteps_iff", "w659468": "coneInner_smul_right",
    "w663959": "jointMeasure", "w664324": "step_truncate", "w669734": "firstMoment_translate",
    "w678893": "valDist_nonneg", "w694147": "CompleteValuedLattice", "w745794": "firstMoment_zero",
    "w746031": "CancelsOnSteps", "w747297": "step_const_of_le", "w750666": "boundedLevels_truncate",
    "w811940": "integrable_fst", "w848414": "integral_posPart_sub_eq_integral_rel",
    "w880964": "IsOpposite", "w903466": "MetricCone", "w911999": "CancelsOnIndicator",
    "w919496": "ValuedLattice", "w927538": "step_smul_of_ne_zero", "w685910": "integrable_steps",
}


def body(source, teaching=False):
    # Use the shifted integrability theorem at shift zero (P.M80717:33).
    text = stripped(source).replace("  have swap :", """  have integrable_steps (x y : LatticeFiltration L) :
      Integrable fun a => rel (x.step a) (y.step a) := by
    simpa only [sub_zero] using integrable_rel x y 0 le_rfl
  have swap :""")
    if teaching:
        text = text[:text.index("theorem w880964.w982359")] + text[text.index("theorem w880964.w953082"):]
    else:
        # The operation x.translate shares its code with the new theorem.
        text = text.replace("x.v933416", "x.translate").replace("x'.v933416", "x'.translate")
        text = text.replace("w911999.smul", "w911999.archive_smul")
    return "\n".join(["noncomputable section", "namespace " + READING,
                      "open RationalAbcReading.Lifts", rename(text, SHARED | NAMES if teaching else SHARED, MODULE),
                      "end " + READING, "end\n"])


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
            raise ValueError("Check filtration symmetry ledger")
    names = [(READING + "." + rename(r["source_name"].replace("w911999.smul", "w911999.archive_smul"), SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
