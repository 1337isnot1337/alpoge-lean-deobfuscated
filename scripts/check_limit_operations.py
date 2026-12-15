"""Compare operations on uniformly truncatable filtration families."""
import re

from check_abc import CHECK_PAIRS, checked_pairs, original


def comparisons(directory):
    module = "P.M96917"
    pairs = checked_pairs(lambda m: original(directory, m), "abc-limit-operations.tsv", (module,))
    names = {
        "w560912": "LatticeFiltration", "w694147": "CompleteValuedLattice",
        "v821677": "Ultraproduct", "v008408": "distribution", "w663959": "jointMeasure",
        "w687610": "map_fst_jointMeasure", "w143928": "MonotoneLinearGrowth",
        "v637671": "comp_id", "w375710": "dist_sq_eq_joint_integral",
        "w658064": "jointMeasure_comp", "v296260": "totalValue", "w363269": "dist_le_of_le_shift",
        "w225675": "coneNorm", "w530770": "coneInner", "w809199": "dist_self_box",
        "w661912": "box_comm", "w064986": "tendsto_joint_integral", "w360990": "coneInner_eq_integral",
        "w206583": "coneInner_self", "w603083": "coneNorm_nonneg", "v758105": "dist_sq_eq",
        "v463997": "firstMoment", "w615437": "tails", "w987675": "cls_eq_of_eventuallyEq",
        "w307669": "UniformTails", "w044106": "pointwiseStep", "w106380": "limitStep",
        "w415851": "exists_limit", "v886026": "of_approximation", "w990939": "of_bounded",
        "w810909": "step_indicator_of_nonpos", "w768250": "step_indicator_of_one_lt",
        "w340612": "step_indicator", "w263658": "cls_top", "w971601": "cls_bot",
        "w747297": "step_const_of_le", "w185575": "step_const_of_lt", "w683294": "step_const",
        "w909958": "coneNorm_box_sq", "w966426": "eq_box_of_coneNorm_le_of_coneInner",
        "w127987": "linearGrowth", "w789865": "truncate_eq_comp", "w141597": "smul_eq_comp",
        "w903466": "MetricCone", "w373261": "dist_smul_ray", "w618397": "box_const",
        "w702817": "tendsto_totalValue", "w575245": "of_same_law", "w311355": "distribution_mapPreserving",
        "w367013": "pointwiseStep_anti", "w040377": "step_map", "w195941": "map_iInf_directed",
        "w439627": "of_constant_law", "v777704": "indicatorFiltration", "v311397": "truncate",
        "v933416": "translate", "v470658": "mapPreserving",
    }
    text = original(directory, module, (8, 12), (14, 171))
    # The limit predicate is checked both ways in abc-joint-limits.
    # Keep declaration names, even when a local lemma shares a code with
    # an imported operation. Qualify sibling calls on the shared predicate.
    text = text.replace("w317132 U", "IsLimit U")
    text = re.sub(r"(?<!theorem )\b\w+\b", lambda m: names.get(m[0], m[0]), text)
    text = re.sub(r"\b(hx|hy|fixed|w573381)\.(w260319|w795797|w826453|w844922|w586441|comp|box)\b",
                  r"(w317132.\2 \1)", text)
    return "\n".join([
        "open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone",
        "open RationalAbcReading.LocalGeometry.LinearSystems",
        "open FiltrationLimits LatticeFiltration", text, "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


SUITES = {"abc-limit-operations": comparisons}
