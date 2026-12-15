"""Compare compactness and uniform truncation estimates."""
import re

from check_abc import CHECK_PAIRS, checked_pairs, original


def comparisons(directory):
    modules = ("P.M52418", "P.M54542", "P.M37829")
    pairs = checked_pairs(lambda m: original(directory, m), "abc-weak-moments.tsv", modules)
    # The weak compactness argument runs unchanged. For the last two
    # modules use the previously compared lattices, cones and step laws.
    names = {
        "w694147": "CompleteValuedLattice", "v296260": "totalValue",
        "w023178": "IsFiltration", "w919496": "ValuedLattice", "w472769": "val_mono",
        "w614521": "eq_top_of_total_le", "w974805": "eq_bot_of_val_nonpos",
        "w919790": "val_nonneg", "w021539": "val_le_total",
        "w560912": "LatticeFiltration", "v008408": "distribution", "w292617": "memLp_two_id",
        "v311397": "truncate", "w387374": "dist_truncate_sq", "w143928": "MonotoneLinearGrowth",
        "w658064": "jointMeasure_comp", "w687610": "map_fst_jointMeasure",
        "v804745": "BoundedLevels", "w075250": "boundedLevels_iff", "w618397": "box_const",
        "w787464": "zero_translate_eq_const", "w028171": "translate_translate",
        "w570544": "box_mono", "w630759": "truncate_eq", "w813828": "dist_truncate_le_of_bounded",
        "w750666": "boundedLevels_truncate", "w805022": "tendsto_truncate",
        "w296011": "dist_truncate_le_of_le", "w933315": "dist_box_le", "w127987": "linearGrowth",
    }
    tails = original(directory, modules[1], (7, 76))
    # Supply explicit interval membership coercions for the narrower imports.
    tails = tails.replace("not_le.1 hb", "not_le.1 (show ¬ a ≤ b from hb)")
    tails = tails.replace("lt_trans hc hb", "mem_Iio.2 (lt_trans (mem_Iio.1 hc) (mem_Iio.1 hb))")
    uniform = original(directory, modules[2], (8, 12), (14, 118))
    return "\n".join([
        original(directory, modules[0], (7, 181)), "end",
        "open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone",
        "open RationalAbcReading.LocalGeometry.LinearSystems",
        re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), tails), "end",
        "open LatticeFiltration",
        re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), uniform), "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


SUITES = {"abc-weak-moments": comparisons}
