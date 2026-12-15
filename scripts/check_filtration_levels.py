"""Replay the integral and opposition laws of P.M80717 and P.M33384."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-filtration-levels"
FILE = "RationalAbc/LocalEstimate/FiltrationLevels.lean"
MODULES = ("P.M80717", "P.M33384")
NAMES = {
    "w240421": "ae_centered_step", "w038903": "integrable_centered_step",
    "w740753": "firstMoment_eq_integral_centered_step", "w661957": "firstMoment_mono_of_steps",
    "w685910": "integrable_step_rel", "w756970": "integral_step_rel_le_dist",
    "w844834": "continuousAt_val_step_of_no_atom", "w221226": "tendsto_val_step_nat",
    "w022878": "isFiltration_of_finite_operation",
    "w362796": "coneNorm_eq", "v477196": "orthogonal_of_cancels",
    "w943628": "cancels_of_inner_sum_nonneg", "w860340": "coneInner_eq_neg",
    "w388871": "pair_scaled_shift", "box": "opposite_box", "w271414": "cancels_on_box_pair",
}
SHARED = {
    "v008408": "distribution", "v296260": "totalValue", "v463997": "firstMoment",
    "w021539": "val_le_total", "w023178": "IsFiltration", "w039952": "memLp_snd_jointMeasure",
    "w088851": "eq_of_le_of_val_le", "w120078": "coneInner_const", "w143785": "integrablePositive",
    "w164374": "integrable_centered_inf_step", "w212221": "distribution_Ici", "w226703": "indicator_top",
    "w307289": "ae_fst_le_snd_of_steps", "w317781": "memLp_fst_jointMeasure", "w357961": "LinearSystems",
    "w375710": "dist_sq_eq_joint_integral", "w389876": "tendsto_val_step_neg_nat",
    "w394606": "integrableNegative", "w472769": "val_mono", "w473026": "rel_mono_left",
    "w495244": "integrable_snd", "w560912": "LatticeFiltration", "w614521": "eq_top_of_total_le",
    "w650176": "jointMeasure_univ", "w663959": "jointMeasure", "w694147": "CompleteValuedLattice",
    "w734201": "firstMoment_eq_integral_snd", "w766448": "hMeasurable", "w811940": "integrable_fst",
    "w848414": "integral_posPart_sub_eq_integral_rel", "w858248": "firstMoment_eq_integral_fst",
    "w858848": "rel_nonneg", "w881173": "coneInner_indicator_eq_integral", "w903466": "MetricCone",
    "w919496": "ValuedLattice", "w919790": "val_nonneg", "w945007": "tendsto_val_step_left",
    "w974805": "eq_bot_of_val_nonpos", "w083920": "cancelsOnSteps_iff_orthogonal",
    "w225675": "coneNorm", "w305559": "smul_cancels", "w478944": "IsConeOrthogonal",
    "w530770": "coneInner", "w572674": "coneInner_sum_nonpos", "w584887": "cancelsOnSteps_iff",
    "w659468": "coneInner_smul_right", "w746031": "CancelsOnSteps", "w828581": "pair_shift",
    "w880964": "IsOpposite", "w098175": "opposite_formulas", "w710409": "opposite_sum",
}


def body(archive, teaching=False):
    pieces = ["noncomputable section", "namespace " + READING, "open RationalAbcReading.Lifts"]
    for module, source in archive.items():
        pieces += ["", "-- Archive " + module, "section",
                   rename(stripped(source), SHARED | NAMES if teaching else SHARED, module), "end"]
    return "\n".join(pieces + ["end " + READING, "end\n"])


def ledger(archive):
    return source_rows(FILE, archive, SHARED | NAMES)


def comparisons(directory):
    source = {m: original(directory, m) for m in MODULES}
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check filtration levels ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, r["source_module"]), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
