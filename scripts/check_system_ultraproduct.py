"""Compare completeness of stacked measured systems."""
import re

from check_abc import CHECK_PAIRS, checked_pairs, original


def comparisons(directory):
    modules = ("P.M24591", "P.M19928")
    pairs = checked_pairs(lambda m: original(directory, m), "abc-system-ultraproduct.tsv", modules)
    names = {
        "w924590": "MeasuredSystem", "v747052": "SubmoduleModel", "tov747052": "toSubmoduleModel",
        "v361912": "stack", "w596042": "piComponent", "w816899": "piSub",
        "w156707": "piComponent_piSub", "w433160": "IsMeasuredSystem",
        "w644840": "relative_zero", "w789351": "piSub_bijective", "w201386": "piSub_le_iff",
        "w591502": "piSub_inf", "w466645": "piSub_map", "w543126": "piSub_sup",
        "w797968": "piSub_comap", "v663963": "comap2", "v376620": "ofLaws",
        "w668624": "rel_triangle", "v875870": "Complete", "w645728": "exists_limit_of_cauchy",
        "w849696": "extended_cutoff", "w706256": "complete_of_cauchySeq",
        "w961244": "StrictMeasuredSystem", "w961613": "rel_inf_right_eq",
        "w383104": "mem_piSub", "v998217": "mem_pow_iff",
    }
    # Distinguish the quotient at the last line of the new theorem
    # from the existing MeasuredSystem method called in its proof.
    pre = original(directory, modules[0], (8, 137)).replace(").w188710", ").exists_strict_quotient")
    power = original(directory, modules[1], (7, 17))
    return "\n".join([
        "open RationalAbcReading.LocalGeometry.LinearSystems",
        re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), pre), "end",
        re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), power), "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


SUITES = {"abc-system-ultraproduct": comparisons}
