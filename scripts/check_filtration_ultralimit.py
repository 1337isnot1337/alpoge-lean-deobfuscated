"""Compare the public filtration ultralimit and its operations."""
import re

from check_abc import CHECK_PAIRS, checked_pairs, original


def comparisons(directory):
    module = "P.M33755"
    pairs = checked_pairs(lambda m: original(directory, m), "abc-filtration-ultralimit.tsv", (module,))
    names = {
        "w023178": "IsFiltration", "w040958": "isFiltration_limitStep", "v376620": "ofLaws",
        "w317132": "IsLimit", "w615437": "tails", "v633342": "unique", "v311397": "truncate",
        "w530770": "coneInner", "w225675": "coneNorm", "v463997": "firstMoment",
        "v008408": "distribution", "v933416": "translate", "v777704": "indicatorFiltration",
        "v470658": "mapPreserving", "v074346": "diagonal", "v296260": "totalValue",
        "w973788": "realUltralimit", "w364654": "realUltralimit_eq",
    }
    # Keep the names of the archived namespace and its duplicate
    # tail predicate. Distinguish their uses from the shared imports.
    text = original(directory, module, (8, 13), (15, 86))
    text = text.replace("w694147.v821677 𝒰", "CompleteValuedLattice.Ultraproduct 𝒰")
    text = text.replace("w694147 ", "CompleteValuedLattice ")
    text = re.sub(r"\bw560912(?!\.w307669)", "LatticeFiltration", text)
    text = text.replace("w859841.w307669.v886026", "UniformTails.of_approximation")
    text = text.replace("w859841.w307669.w575245", "UniformTails.of_same_law")
    text = text.replace("w859841.w307669.w439627", "UniformTails.of_constant_law")
    text = text.replace("w859841.w307669", "UniformTails").replace("w859841.", "FiltrationLimits.")
    text = text.replace("(.v777704 U S)", "(.indicator U S)")
    text = re.sub(r"\b\w+\b", lambda m: names.get(m[0], m[0]), text)
    for source, reading in (("w826453", "tendsto_inner"), ("w844922", "tendsto_dist"),
                            ("w795797", "tendsto_norm"), ("w557434", "tendsto_firstMoment")):
        text = text.replace(")." + source, ")." + reading)
    # Dot notation on U would look for the source names on the shared class.
    text = re.sub(r"\b(U'?)\.([wv]\d{6})", r"(\2 \1)", text)
    return "\n".join([
        "open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone",
        "open RationalAbcReading.LocalGeometry.LinearSystems",
        "open FiltrationLimits", text, "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


SUITES = {"abc-filtration-ultralimit": comparisons}
