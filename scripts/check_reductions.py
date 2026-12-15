"""Replay the standalone rational abc reductions in the archive's notation."""

import re

from check_abc import CHECK_PAIRS, checked_pairs, original


GAUSSIAN_MODULES = ("P.M11322", "P.M36161")


def gaussian_comparisons(directory):
    """Replay both modules plus the tail definition and two numerical corollaries."""
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "gaussian-height.tsv", GAUSSIAN_MODULES)
    prefix = "RationalAbcReading.Preliminary.GaussianHeight"
    pairs.extend([
        f"(`w357961.w228818, `{prefix}.tailProbability)",
        f"(`w403962.w233010.w619976.w361870, `{prefix}.fourthMoment_eq_three)",
        f"(`w403962.w233010.w619976.w394891, `{prefix}.entropy_constant_le)",
    ])
    code = [
        original(directory, "P.M89238", (10, 11), (27, 27)),
        "end w357961", "end",
    ]
    for module in GAUSSIAN_MODULES:
        header, separator, body = source(module).partition("@[expose] public section\n")
        if not separator or not re.fullmatch(r"module\s+public import [\w.]+\s+", header):
            raise SystemExit(f"Unexpected import header in {module}")
        code.extend([body, "end"])
    code.extend([
        original(directory, "P.M61322", (6, 22)),
        "end w403962.w233010.w619976", "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])
    return "\n".join(code)


ENDPOINT_MODULES = (
    "P.M06157", "P.M12122", "P.M58480", "P.M59357",
    "P.M74499", "P.M77181", "P.M86911",
)


def endpoint_comparisons(directory):
    """Replay seven complete cutoff modules and their exact supporting definitions.

    Requires RationalAbc.Cutoff, Harmonic, Parameters, LogGap and Lean.
    The auxiliary ledger covers only the supporting definitions. It adds
    no complete modules to the verification count.
    """
    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    source = lambda m: excerpt(m)
    proof_pairs = checked_pairs(source, "abc-endpoints.tsv", ENDPOINT_MODULES)
    support_pairs = checked_pairs(source, "abc-endpoint-definitions.tsv")
    return "\n".join([
        "noncomputable section",
        "namespace w351061",
        excerpt("P.M71087", (9, 12)),                  # radical and natural inequality
        excerpt("P.M26075", (7, 9)),                   # power tower
        "end w351061",
        "namespace w439130.w286904",
        excerpt("P.M82031", (11, 13)),                 # harmonic balance
        "end w439130.w286904",
        "namespace w439130.w846084",
        excerpt("P.M18430", (5, 5)),                   # certificate degree
        "end w439130.w846084",
        "namespace w439130.w564828",
        excerpt("P.M41697", (32, 32), (94, 94), (104, 105)),
        excerpt("P.M09223", (20, 31), (45, 48), (51, 58)),
        "end w439130.w564828",
        # Retain only the exports used by these proofs, from P.M46214
        # and P.M74642. Every exported definition is itself compared.
        "namespace w403962.w233010.w854193",
        "export w439130.w564828 (w391297 w551207 w252312 w100910 depth v776834 v791575 "
        "w179566 w649828 size w710886 w336799 w925924 w771819 w590723 w451474 w925023)",
        "end w403962.w233010.w854193",
        "namespace w403962",
        excerpt("P.M69332", (6, 6)),
        "end w403962",
        "namespace w439130.E.w969710",
        excerpt("P.M54950", (15, 15)),
        "end w439130.E.w969710",
        "namespace w439130.w873140",
        excerpt("P.M67108", (6, 13), (95, 97)),       # height condition
        "open E w969710",
        excerpt("P.M12451", (6, 6), (17, 19), (23, 23)),
        "end w439130.w873140",
        # The seven files have one import each. Keep their complete
        # namespace, section, theorem and proof text after the import.
        *(source(module).split("\n", 1)[1] for module in ENDPOINT_MODULES),
        "end",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(support_pairs)),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(proof_pairs)),
    ])


PRIME_MODULES = (
    "P.M17207", "P.M20129", "P.M20664", "P.M23878", "P.M70215",
    "P.M66599", "P.M74467", "P.M72296", "P.M83340",
)


def prime_replay(directory):
    """Standalone comparison of complete arithmetic, probability and weight modules."""
    def excerpt(module, *ranges):
        return original(directory, module, *ranges)

    # Keep original declarations, including private lemmas. Only the imports,
    # module header, and unused namespace opens are omitted. For each module
    # the source ledger must cover every declaration found by checked_pairs.
    pairs = checked_pairs(lambda m: excerpt(m), "prime-selection.tsv", PRIME_MODULES)
    replay = [
        "import RationalAbc.SelectionErrors",
        "import RationalAbc.PreliminaryBounds",
        "import RationalAbc.PrimeWindow",
        "import RationalAbc.UniformRemainders",
        "import RationalAbc.ExchangeWeights",
        "import RationalAbc.SizeMass",
        "import Lean",
        "noncomputable section",
        excerpt("P.M17207", (3, 26)),
        # Grid recurrence and the scalar part of the stage parameters.
        "namespace w439130.w949381",
        excerpt("P.M35199", (9, 11)),
        "end w439130.w949381",
        excerpt("P.M20129", (5, 34)),
        "namespace w403962.v823908",
        excerpt("P.M09895", (16, 23), (38, 38), (42, 43)),
        "end w403962.v823908",
        "namespace w403962.w895625\nopen v823908",
        excerpt("P.M20664", (7, 79)),
        # The two descriptions of the prime window.
        "section",
        excerpt("P.M23878", (7, 128)),
        "end",
        "namespace w357961.w075803.w700974",
        excerpt("P.M48730", (57, 57)),
        "end w357961.w075803.w700974",
        "namespace w403962",
        excerpt("P.M23956", (54, 55)),
        "end w403962",
        excerpt("P.M70215", (5, 66)),
        # Total variation, the symmetric box law, and the product bounds.
        "section",
        "open MeasureTheory ProbabilityTheory",
        "namespace w357961.w075803",
        excerpt("P.M02194", (14, 15)),
        "end w357961.w075803",
        excerpt("P.M66599", (7, 101)),
        excerpt("P.M60024", (8, 12), (36, 120), (136, 136)),
        "end w357961.w075803",
        excerpt("P.M74467", (7, 275)),
        "end",
        # The exchange argument uses the window, moments, tails and spread.
        "open scoped NNReal BigOperators",
        "namespace w357961.w080701",
        excerpt("P.M68397", (15, 17)),
        "end w357961.w080701",
        excerpt("P.M83340", (10, 156)),
        "namespace w357961.w075803",
        excerpt("P.M68977", (33, 37)),
        "namespace w550942\nopen w080701",
        excerpt("P.M36592", (65, 68)),
        "end w550942\nend w357961.w075803",
        excerpt("P.M72296", (10, 271)),
    ]
    replay.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(replay)


SELECTION_MODULES = ("P.M01451", "P.M02721", "P.M58663", "P.M62161", "P.M72925")

# Nominal input structures must be shared for the types to compare. Keep
# all declared names in the five modules and all their proof terms. Translate
# only references to dependencies, fields and the two constructor names.
DEPENDENCIES = {
    "w439130.w673368": "RuleSystem", "w439130.w667447": "Constraint",
    "w439130.v922959": "Rule", "w439130.w793557": "Factor",
    "w439130.E.w077423": "AdmissibleData", "w439130.v023688": "integerLogHeight",
    "w541061.v724991": "RuleSize", "w038599": "RuleSize", "w799988": "ScaleBounds",
    "w560388.w816080": "LocalParameters", " : w816080": " : LocalParameters",
    "w588642": "RankAtom", "w300491": "Tagged",
    "w689164.v978533": "meetList", "w689164.w325544": "eval_sup",
    "w689164.w148012": "eval_inf", "w689164.w328088": "eval_atom",
    "w689164.w979088": "eval_bind", "w689164.w940768": "le_meet",
    "w689164.w945229": "join_le", "w689164": "LatticeExpression",
    "v350108": "joinList", "v978533": "meetList", "v011456": "bind",
    "v783589": "All", "w756867": "leafCount", "w667447.t": "Constraint.atPoint",
    "G.w036615.v153197": "slotOf", "G.w036615": "WittCoordIdx",
    "G.o097893": "coordinateCount", "G.v995607": "RankConstraint",
    "G.w984794": "mapPoint", "G.w816080.w142726": "slotPair",
    "G.w816080.w907786": "diagonal", "G.w816080.w305471": "point",
    "G.w816080.v036057": "cutoff", "G.w816080.M": "box",
    "G.w816080.v129527": "margin", "G.w816080.S": "expand",
    ".w049450": ".wf", ".w470813": ".k", ".w349825": ".A", ".w421817": ".e",
    ".w880545": ".N", ".w161285": ".N_pos", ".w722946": ".A_pos",
    ".w031609": ".factors", ".v855993": ".WellFormed", ".v364617": ".Bounded",
    ".w231743": ".Supported", ".w845750": ".short_power_le", ".w310904": ".J_large",
    "(.c ": "(.weightCut ", "(.t ": "(.atPoint ", "| t ": "| atPoint ", "| c ": "| weightCut ",
}


def selection_replay(directory):
    def source(module):
        return original(directory, module)

    def translate(text):
        for old, new in DEPENDENCIES.items():
            text = text.replace(old, new)
        return text

    pairs = checked_pairs(source, "selection-rules.tsv", SELECTION_MODULES)
    code = [
        "import RationalAbc.SelectionBounds",
        "import RationalAbc.SelectionErrors",
        "import RationalAbc.SelectionOrder",
        "import Lean",
        "open scoped NNReal",
        "open RationalAbcReading RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer",
        "open RationalAbcReading.Preliminary RationalAbcReading.Preliminary.Selection",
        "open RationalAbcReading.WeightedCount.Support",
        "noncomputable section",
        # Preserve the original order and explicitness of arguments on the
        # four predicate lemmas called with dot notation or placeholders.
        "namespace RationalAbcReading.LocalEstimate.LatticeExpression",
        "variable {α β : Type}",
        translate(original(directory, "P.M41727", (43, 43), (58, 68), (75, 82))),
        "end RationalAbcReading.LocalEstimate.LatticeExpression",
        "namespace w403962.w300987",
        translate(original(directory, "P.M66795", (10, 29), (130, 148))),
        "end w403962.w300987",
        "namespace w403962.w816080",
        original(directory, "P.M14276", (137, 142)),
        "end w403962.w816080",
    ]
    for module in SELECTION_MODULES:
        body = re.sub(r"^(?:import P\.M\d+|open w[\d.]+.*|noncomputable section)\n",
                      "", source(module), flags=re.M)
        code.append(translate(body))
    code.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(code)


SUITES = {
    "abc-endpoints": endpoint_comparisons,
    "gaussian-height": gaussian_comparisons,
    "prime-selection": prime_replay,
    "selection-rules": selection_replay,
}
