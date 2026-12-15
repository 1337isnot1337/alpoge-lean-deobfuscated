"""Compare the symmetric law and its convolution bounds."""
import re

from check_abc import CHECK_PAIRS, checked_pairs, original


def noise_comparisons(directory):
    """Replay the two noise modules over the common lattice-filtration API."""
    modules = ("P.M96664", "P.M96492")
    pairs = checked_pairs(lambda m: original(directory, m), "abc-noise-windows.tsv", modules)
    names = {
        "w694147": "CompleteValuedLattice", "w560912": "LatticeFiltration",
        "v777704": "indicatorFiltration", "v933416": "translate", "w328518": "step_translate",
        "w340612": "step_indicator", "v804745": "BoundedLevels", "w530770": "coneInner",
        "v463997": "firstMoment", "w744319": "coneInner_translate_right",
        "w911999": "CancelsOnIndicator", "w229852": "coneInner_indicator_indicator",
        "w489059": "firstMoment_indicator", "v296260": "totalValue",
        "w669734": "firstMoment_translate", "w044525": "coneInner_comm", "w225675": "coneNorm",
        "w603083": "coneNorm_nonneg", "w206583": "coneInner_self", "w880964": "IsOpposite",
        "w097547": "opposite_of_inner_le", "v008408": "distribution",
        "w556583": "distribution_eq_of_tail", "w927538": "step_smul_of_ne_zero",
        "w212221": "distribution_Ici", "w570824": "inf_le_step_box", "w139756": "step_box_le",
        "w185575": "step_const_of_lt", "w747297": "step_const_of_le",
        "v470658": "mapPreserving", "w040377": "step_map", "w309117": "map_bot_of_val_eq",
    }
    # Leave the two declarations in the archive's v804745 namespace.
    two = original(directory, modules[0], (9, 12), (14, 101))
    two = re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), two)
    two = two.replace("theorem BoundedLevels.box", "theorem v804745.box")
    two = two.replace("theorem BoundedLevels.mapPreserving", "theorem v804745.v470658")
    return "\n".join([
        "open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone",
        "open RationalAbcReading.LocalGeometry.LinearSystems",
        "open LatticeFiltration", two, "end",
        original(directory, modules[1], (7, 60)), "end",
        # The anonymous probability instances are exercised but cannot be named pairs.
        "open MeasureTheory",
        "example (c : ℝ) : IsProbabilityMeasure (w357961.w080701.w711531.w501368 c) := inferInstance",
        "open RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval",
        "example (c : ℝ) : IsProbabilityMeasure (twoPoint c) := inferInstance",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


SUITES = {"abc-noise-windows": noise_comparisons}
