"""Replay the stage selection, admissibility and grid proofs with the archived inputs."""

import re

from check_abc import CHECK_PAIRS, checked_pairs, original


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


TERMINAL_MODULES = ("P.M35500", "P.M43231")

# P.M43231 uses the shared Witt and weight vocabulary. Only imported names
# change here. Its seven declarations keep their source names and proofs.
STAGE_IMPORTS = {
    "v074912": "Parameters", "w300491": "WittFamily",
    "v129527": "WittCoordinatePolynomial", "w080701.w702044": "PrimeFieldClosure",
    "null": "nullFiltration", "v823908.w658734": "newStage", "ev": "evalWitt",
    "v823908.w988133": "Slot", "v823908.w651953": "slotDepth",
    "w664217": "integerWittPoint", "v823908.w928214": "embedPolynomial",
    "w049429": "truncate_integerWittPoint_eq", "w711854.w763967": "truncate_eq_iff_lt",
    "v823908.w749975": "stageScale", "v823908.w871036": "stageCost",
    "v823908.w929299": "lossRate", "v823908.w004386": "slack",
    "v823908.w936705": "stageSlack", "v823908.w273444": "cumulativeWeight",
    "w240864": "weightBelow", "w271546": "weightAtMost", "w502878": "indicatorWeight",
    "w606670": "mem_weightAtMost_iff", "v957260": "indexWeight",
    "w946431": "Membership.indexWeight_mono", "w516864": "mem_weightBelow_iff",
}


def terminal_replay(directory):
    def source(module):
        return original(directory, module)

    def body(module):
        return re.sub(r"^(?:import P\.M\d+|open w\d+.*)\n", "", source(module), flags=re.M)

    pairs = checked_pairs(source, "terminal-inputs.tsv", TERMINAL_MODULES)
    # P.M43231 line 14 includes [Parameters] on every theorem, even
    # though the statements and proofs need no parameter choices. Lean
    # checks the stronger reading terms under that one extra binder.
    wrappers = [
        "open private nullFiltration_succ stageScale_nonneg_all from RationalAbc.TerminalReduction",
    ]
    for old, new in [
        ("w238566", "nullFiltration_succ"), ("w265788", "exists_nonzero_stage"),
        ("w500816", "eval_embedPolynomial"), ("w273044", "stageScale_nonneg_all"),
        ("w285062", "slack_le_stageSlack"), ("w047804", "slack_le_cumulativeWeight"),
        ("w938735", "multiplier_weights"),
    ]:
        prefix = f"(`w403962.w895625.{old}, "
        pair = prefix + f"`RationalAbcReading.Preliminary.{new})"
        if pairs.count(pair) != 1:
            raise SystemExit(f"Expected a unique stage mapping for {old} and {new}")
        wrappers.append(f"def StageReplay.{old} [Parameters] := @{new}")
        pairs[pairs.index(pair)] = prefix + f"`StageReplay.{old})"
    pattern = r"\b(?:" + "|".join(map(re.escape, STAGE_IMPORTS)) + r")\b"
    return "\n".join([
        "import RationalAbc.Fixed.Data",
        "import RationalAbc.TerminalReduction",
        "import Batteries.Tactic.OpenPrivate",
        "import Lean",
        "open MvPolynomial",
        "noncomputable section",
        "namespace w439130",
        original(directory, "P.M56484", (13, 13), (88, 88)),
        "end w439130",
        "namespace w403962.v823908",
        original(directory, "P.M87160", (42, 45)),
        "end w403962.v823908",
        body("P.M35500"),
        "open RationalAbcReading RationalAbcReading.Preliminary",
        "open RationalAbcReading.Auxiliary RationalAbcReading.Certificates",
        "open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint",
        "open RationalAbcReading.WeightedCount.Support",
        "attribute [local instance] slotDecidableEq",
        re.sub(pattern, lambda m: STAGE_IMPORTS[m[0]], body("P.M43231")),
        *wrappers,
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


SLOT_MODULES = ("P.M09895",)


def slots_replay(directory):
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "stage-slots.tsv", SLOT_MODULES)
    body = re.sub(r"^(?:import P\.M\d+|open w\d+.*)\n", "", source("P.M09895"), flags=re.M)
    # Retain the archived instance and all 24 other declarations. Only the
    # grid bound, lattice, constraint and Witt operations are dependencies.
    for old, new in {
        "w439130.w949381.w424983": "recursiveGridBound",
        "w689164": "LatticeExpression", "w439130.w667447": "Constraint",
        ".v350108": ".joinList", ".t ": ".atPoint ",
        "v973332": "WittCoordIdx", "v129527": "WittCoordinatePolynomial",
        "w080701.w702044": "PrimeFieldClosure",
    }.items():
        body = body.replace(old, new)
    return "\n".join([
        "import RationalAbc.Product.GridTransfers",
        "import RationalAbc.Fixed.Data",
        "import RationalAbc.TerminalReduction",
        "import Lean",
        "open MvPolynomial RationalAbcReading.Preliminary",
        "open RationalAbcReading.LocalEstimate RationalAbcReading.Certificates",
        "open RationalAbcReading.WeightedCount.Support",
        body,
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


FIXED_MODULES = ("P.M14468", "P.M58491", "P.M56978", "P.M59922", "P.M65367")


def fixed_replay(directory):
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "fixed-inputs.tsv", FIXED_MODULES)
    code = [
        "import RationalAbc.Fixed.Data",
        "import RationalAbc.Fixed.WellFormed",
        "import Lean",
        "open MvPolynomial RationalAbcReading RationalAbcReading.Preliminary",
        "open RationalAbcReading.UniformTransfer",
        "namespace w403962.w895625",
        "variable [Parameters]",
        original(directory, "P.M65210", (170, 172)).replace(
            "w095908", "Choices").replace("w462499", "stageSystem"),
        "end w403962.w895625",
    ]
    for module in FIXED_MODULES:
        body = re.sub(r"^(?:import P\.M\d+|open w\d+.*)\n", "", source(module), flags=re.M)
        # The two numerator and exponent definitions in P.M58491 are
        # replayed before P.M56978, which unfolds them in each vertex case.
        for old, new in {
            "w439130.v023688": "integerLogHeight", "v823908.v819083": "Vertex",
            "v823908.w300870": "fullGrid", "v823908.w988133": "Slot",
            "v823908.w193424": "expandedPoint", "w193424": "expandedPoint",
            "w093809": "CompatibleRepresentative", "w949130": "LocalBounds",
            "v074912.w641148": "Parameters.size_lower", "v074912": "Parameters",
            "v823908.w929299": "lossRate", "v823908.w892680": "recursiveGridSize",
            "w523261": "variableWeight", "w629505": "slotWeight",
        }.items():
            body = body.replace(old, new)
        code.append(body)
    code.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(code)


ADMISSIBLE_MODULES = ("P.M07410", "P.M40343")

ADMISSIBLE_INPUTS = {
    "v074912.w641148": "Parameters.size_lower", "v074912": "Parameters",
    "v823908.w749975": "stageScale", "v823908.w004386": "slack",
    "v823908.w871036": "stageCost", "v823908.w929299": "lossRate",
    "w523261": "variableWeight", "w862382": "stageTarget",
    "v823908.w051713": "stageThreshold", "v823908.w770292": "factorExponent",
    "v823908.w477834": "rawExponent", "v823908.w936705": "stageSlack",
    "w625674": "size_and_loss_bounds", "w629505": "slotWeight",
    "v823908.w300870": "fullGrid", "v823908.w892680": "recursiveGridSize",
    "v023688": "integerLogHeight", "v823908.w988133": "Slot",
    "w980814.w479237": "expandedExponent", "w980814.w061883": "expandedNumerator",
    "v823908.w983515": "zero_height_bound", "v823908.w821210": "exponent_bound",
    "v823908.w031527": "quarter_bound", "v823908.w907041": "grid_height_bound",
    "v823908.w749048": "height_of_grid_coordinate", "v823908.w099115": "evaluation_height_bound",
    "w479210": "restrictedWeight", "v823908.w692926": "activeSlots",
    "v823908.w285953": "twice_quarter_bound", "w095908": "Choices",
    "v823908.w300359": "EvaluationBound", "w949130": "LocalBounds",
    "v665907": "PolynomialBound", "w077423": "AdmissibleData", "w462499": "stageSystem",
}


def admissible_replay(directory):
    def source(module):
        return original(directory, module)

    def translate(text):
        for old, new in ADMISSIBLE_INPUTS.items():
            text = text.replace(old, new)
        return text

    pairs = checked_pairs(source, "fixed-admissibility.tsv", ADMISSIBLE_MODULES)
    code = [
        "import RationalAbc.Fixed.Data",
        "import Lean",
        "open scoped NNReal",
        "open MvPolynomial RationalAbcReading RationalAbcReading.Preliminary",
        "open RationalAbcReading.UniformTransfer",
        "noncomputable section",
        "namespace w403962.w895625",
        "variable [Parameters]",
        # The first two propositions describe the output of rounding.
        # P.M40343 uses the approximation inequalities from the first.
        translate(original(directory, "P.M65210", (90, 110), (117, 124), (174, 192))),
        "end w403962.w895625",
    ]
    for module in ADMISSIBLE_MODULES:
        body = re.sub(r"^(?:import P\.M\d+|open w\d+.*)\n", "", source(module), flags=re.M)
        code.append(translate(body))
    code.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(code)


PARAMETER_MODULES = ("P.M71072",)

# Reuse only imported definitions. Preserve both original records and
# all calls to their projections in the archived definitions.
PARAMETER_INPUTS = {
    "w424983": "recursiveGridBound", "v823908.w310640": "gridOrder",
    "v823908.w300870": "fullGrid", "v823908.w004386": "slack",
    "v823908.w204082": "countFactor", "v973332": "WittCoordIdx",
    "v823908.w651953": "slotDepth", "v823908.w892680": "recursiveGridSize",
    "v823908.w929299": "lossRate", "v823908.w988133": "Slot",
    "w689164": "LatticeExpression", "w667447": "Constraint", "v823908.v819083": "Vertex",
    ".v350108": ".joinList", ".t ": ".atPoint ", "v823908.w692926": "activeSlots",
    "v922959": "Rule", "v823908.w051713": "stageThreshold",
    "v823908.w770292": "factorExponent", "v823908.w534803": "baseTest",
    "w673368": "RuleSystem", "v823908.w608255": "slotDecidableEq",
}

PARAMETER_TRANSPORT = """
open w403962.w895625

namespace ParameterReplay

abbrev toReading (p : v074912) : Parameters :=
  ⟨@v074912.sz p, @v074912.w641148 p, @v074912.w623496 p, @v074912.w521024 p⟩

abbrev toSource (p : Parameters) : v074912 :=
  ⟨@Parameters.sz p, @Parameters.size_lower p, @Parameters.grid p, @Parameters.grid_le p⟩

theorem source_roundtrip (p : v074912) : toSource (toReading p) = p := by cases p; rfl
theorem reading_roundtrip (p : Parameters) : toReading (toSource p) = p := by cases p; rfl

theorem localBounds_iff [p : v074912] (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ]
    (n s k : ℕ) :
    w949130 ι κ φ n s k ↔ (letI := toReading p; LocalBounds ι κ φ n s k) := by
  letI : Parameters := toReading p
  constructor
  · intro h
    exact ⟨h.le, h.pos, h.count, h.theta, h.w623496, h.log, h.w395860⟩
  · intro h
    exact ⟨h.le, h.pos, h.count, h.theta, h.grid, h.log, h.complexity⟩

end ParameterReplay
"""


def parameter_replay(directory):
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "stage-system.tsv", PARAMETER_MODULES)
    body = re.sub(r"^(?:import P\.M\d+|open w\d+.*)\n", "", source("P.M71072"), flags=re.M)
    for old, new in PARAMETER_INPUTS.items():
        body = body.replace(old, new)
    # LocalBounds is a Prop structure, so its type comparison is
    # complemented by the two field-by-field implications above.
    wrappers = []
    for old, new in [
        ("w095908", "Choices"), ("w300870", "chosenGrid"), ("w978196", "embedGrid"),
        ("w949130", "LocalBounds"), ("w523261", "variableWeight"),
        ("w629505", "slotWeight"), ("w862382", "stageTarget"), ("w140159", "gridTest"),
        ("w479210", "restrictedWeight"), ("w055378", "stageRule"),
        ("w661823", "accumulatedTest"), ("w988748", "ruleTest"), ("w462499", "stageSystem"),
    ]:
        prefix = f"(`w403962.w895625.{old}, "
        pair = prefix + f"`RationalAbcReading.Preliminary.{new})"
        if pairs.count(pair) != 1:
            raise SystemExit(f"Expected a unique mapping for {old} and {new}")
        wrappers.append(f"def ParameterReplay.{old} [p : v074912] := @{new} (ParameterReplay.toReading p)")
        pairs[pairs.index(pair)] = prefix + f"`ParameterReplay.{old})"
    if "(`w403962.w895625.v074912, `RationalAbcReading.Preliminary.Parameters)" not in pairs:
        raise SystemExit("Expected a mapping for the parameter class")
    return "\n".join([
        "import RationalAbc.Fixed.WellFormed",
        "import Lean",
        "open RationalAbcReading.Preliminary RationalAbcReading.LocalEstimate",
        "open RationalAbcReading.WeightedCount.Support",
        "attribute [local instance] slotDecidableEq",
        "noncomputable section",
        body, PARAMETER_TRANSPORT, *wrappers,
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


LENGTH_MODULES = ("P.M67705",)

LENGTH_INPUTS = {
    "v129527": "WittCoordinatePolynomial", "w702044": "PrimeFieldClosure",
    "w084218": "translatedWeightAbove", "w664217": "integerWittPoint",
    "w502878": "indicatorWeight", "ev": "evalWitt",
    "w162881": "mem_translatedWeightAbove_iff_vanish", "w265110": "congruent_point_mono",
    "v957260": "indexWeight", "w379477": "derivative_zero",
    "w689164": "LatticeExpression", "w667447": "Constraint", "w877795": "LengthBounds",
    "v819083": "Vertex", "v074912.w623496": "Parameters.grid",
    "v074912.w641148": "Parameters.size_lower", "v074912": "Parameters",
    "v823908.w300870": "fullGrid", "w300870": "chosenGrid", "w988133": "Slot",
    "w600693": "ChosenGridExtension", "w949130": "LocalBounds", "w623496": "grid",
    "w797570": "CongruentPoints", "w193424": "expandedPoint", "w651953": "slotDepth",
    "w004386": "slack", "w692926": "activeSlots", "w140159": "gridTest",
    "v820039.w057522": "slack_le_one", "w213154": "jointTest", "w978196": "embedGrid",
    "v820039.w053879": "extra_mem_active", "w310640": "gridOrder",
    "w242690": "gridPolynomials", "w036628": "expanded_grid_eq",
    "w563781": "eval_gridPolynomials", "w606670": "mem_weightAtMost_iff",
    "w516864": "mem_weightBelow_iff", "w385640": "gridCoordinates_congr",
    "w095908": "Choices", "w706972": "FactorBounds", "w903476": "RuleInequalities",
    "w462499": "stageSystem", "w988748": "ruleTest", "w534803": "baseTest",
    "v820039.w037229": "extra_mem_base", "w809611": "baseSlots_subset",
    "w313520": "representative_congr", "w761740": "expanded_base_eq",
    "w203052": "activeSlots_mono", "w201932": "expanded_stage_eq",
    "w661823": "accumulatedTest", "w055378": "stageRule", "w770292": "factorExponent",
    "w519988": "filter_map_sum_univ", "w812873": "factor_mem_active",
    "w051713": "stageThreshold", "w862382": "stageTarget", "w749975": "stageScale",
    "w929299": "lossRate", "w228027": "first_stageScale_le", "w255537": "lossRate_nonneg",
}


def length_replay(directory):
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "rule-length.tsv", LENGTH_MODULES)
    body = re.sub(r"^(?:import P\.M\d+|open w\d+.*)\n", "", source("P.M67705"), flags=re.M)
    # Qualified v823908.w300870 denotes the full grid. Its unqualified
    # counterpart denotes the smaller grid selected by the parameters.
    pattern = r"\b(?:" + "|".join(map(re.escape, LENGTH_INPUTS)) + r")\b"
    body = re.sub(pattern, lambda m: LENGTH_INPUTS[m[0]], body).replace(".t ", ".atPoint ")
    return "\n".join([
        "import RationalAbc.Terminal.Upper",
        "import Lean",
        "open MvPolynomial RationalAbcReading RationalAbcReading.Preliminary",
        "open RationalAbcReading.Auxiliary RationalAbcReading.Certificates",
        "open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint",
        "open RationalAbcReading.WeightedCount.Support",
        "attribute [local instance] slotDecidableEq",
        body,
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


POWERS_MODULES = ("P.M33131", "P.M65920", "P.M42359")

# Use theorem declarations so the kernel checks both applications. The
# negative examples also ensure a necessary argument cannot be dropped.
SPECIALIZATIONS = """
namespace PowerReplay

theorem ratio {k s : ℕ} (_hk : 1 ≤ k) :
    slack k s = stageScale k s 1 * (lossRate k / (k : ℝ) ^ 2) / 20 := by
  fail_if_success exact @slack_as_ratio k
  exact @slack_as_ratio k s

theorem limit {p : ℕ} [Fact p.Prime] {K : Type} [hField : Field K] {L : Type}
    {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ} (h : x ≤ y) :
    weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y := by
  fail_if_success exact @raise_weight_limit p K hField L dep ω x y
  exact @raise_weight_limit p K hField L dep ω x y h

end PowerReplay
"""

POWERS_INPUTS = {
    "w749975": "stageScale", "w871036": "stageCost", "w929299": "lossRate",
    "w988133 ": "Slot ", "w651953": "slotDepth", "w004386": "slack",
    "w273444": "cumulativeWeight", "w936705": "stageSlack",
    "v129527": "WittCoordinatePolynomial", "w271546": "weightAtMost",
    "w606670": "mem_weightAtMost_iff", "w294710": "Membership.mul_mem_weightAtMost",
    "w539713": "pow_mem_weightAtMost", "w360719": "weightAtLeast",
    "w034142": "pow_mem_weightAtLeast", "w262550": "mul_mem_weightAtLeast",
    "w300491": "WittFamily", "w080701.w702044": "PrimeFieldClosure",
    "w439130.null": "nullFiltration", "w658734": "newStage",
    "w689164": "LatticeExpression", "w439130.w667447": "Constraint",
    "w439130.w949381.w465421": "truncatedConstraints", "w722469": "truncatedSpace",
    ".v350108": ".joinList",
}


def powers_replay(directory):
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "product-powers.tsv", POWERS_MODULES)
    # The table and the axiom audit still point to the public statements.
    # Only the two exact source/reading pairs below use specializations.
    for old, new, adapter in [
        ("w009671", "slack_as_ratio", "ratio"),
        ("w804917", "raise_weight_limit", "limit"),
    ]:
        prefix = "(`w403962.v823908." + old + ", "
        pair = prefix + "`RationalAbcReading.Preliminary." + new + ")"
        if pairs.count(pair) != 1:
            raise SystemExit(f"Expected a unique mapping for {old} and {new}")
        pairs[pairs.index(pair)] = prefix + "`PowerReplay." + adapter + ")"
    code = [
        "import RationalAbc.Product.Powers",
        "import RationalAbc.Terminal.Upper",
        "import RationalAbc.Transfers.Centered",
        "import Lean",
        "open MvPolynomial RationalAbcReading RationalAbcReading.Preliminary",
        "open RationalAbcReading.Auxiliary RationalAbcReading.Certificates",
        "open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint",
        "open RationalAbcReading.WeightedCount.Support",
        SPECIALIZATIONS,
    ]
    for module in POWERS_MODULES:
        body = re.sub(r"^(?:import [\w.]+|open w\d+.*)\n", "", source(module), flags=re.M)
        for old, new in POWERS_INPUTS.items():
            body = body.replace(old, new)
        code.append(body)
    code.append(CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)))
    return "\n".join(code)


PRODUCT_MODULES = ("P.M13230",)

PRODUCT_INPUTS = {
    "v074912": "Parameters", "v823908.w988133": "Slot",
    "w502878": "indicatorWeight", "v823908.w692926": "activeSlots",
    "v823908.v819083": "Vertex", "v823908.w300870": "fullGrid",
    "w095908": "Choices", "v823908.w217893": "ambientConstraints",
    "v823908.w651953": "slotDepth", "w988748": "ruleTest",
    "w661823": "accumulatedTest", "v823908.w201616": "ambientConstraints_inf",
    "v823908.w854359": "positive_slack", "v823908.w004386": "slack",
    "v823908.w871036": "stageCost", "w300491": "WittFamily",
    "v129527": "WittCoordinatePolynomial", "w080701.w702044": "PrimeFieldClosure",
    "w317477": "wittVariables", "w199037": "liftForm",
    "v823908.w001238": "stageMultiplicity", "v823908.w749975": "stageScale",
    "v823908.w124505": "stageScale_succ_pos", "v823908.w658734": "newStage",
    "v823908.w928214": "embedPolynomial", "w271546": "weightAtMost",
    "v823908.w804917": "raise_weight_limit", "v823908.w438991": "power_le_weightAtMost",
    "v823908.w155474": "newStage_le_weight", "w588314": "product_mem_power",
    "v823908.w682733": "stageCost_mul_scale_le", "w783971": "relationSpace",
    "w779198": "eval_mem_of_monomials", "w606670": "mem_weightAtMost_iff",
    "v823908.w936705": "stageSlack", "v823908.w273444": "cumulativeWeight",
    "v823908.w853577": "mem_ambientConstraints", "v823908.w138054": "cumulativeWeight_le",
    "v823908.w318020": "stageCost_pos", "v823908.w410094": "cumulativeWeight_step",
    "w722469": "truncatedSpace", "w270500.w521463": "weightBelow_of_le",
    "w294710": "Membership.mul_mem_weightAtMost", "v823908.w647864": "mem_ambient_joinList",
    "w140159": "gridTest", "v823908.w534803": "baseTest",
    "v823908.w770292": "factorExponent", "v823908.w180944": "sum_stageScale_le",
    "v823908.w439502": "stageScale_growth", "v823908.w216459": "stageScale_succ_lower",
    "v823908.w579413": "split_three_powers", "v823908.w481511": "filtration_le_weight",
    "w539713": "pow_mem_weightAtMost", "v823908.w477834": "rawExponent",
    "w910113": "mem_weightAtLeast_iff", "v823908.w243305": "power_le_weightAtLeast",
    "v823908.w362186": "filtration_power_le", "w170738": "power_le_of_products",
    "w946431": "Membership.indexWeight_mono", "v823908.w318937": "stageSlack_step",
    "v823908.w075278": "cumulativeWeight_antitone", "v823908.w809312": "originalCoordinate",
    "v973332": "WittCoordIdx", "v174850": "WittMultiIndex",
    "v957260": "indexWeight", "w269440": "coordWeight",
    "ev": "evalWitt", "null": "nullFiltration",
}

# The reusable embedding theorem moves the Fintype instances to the end
# and drops an unused Parameters instance. Check its specialization with
# the exact binder order of P.M13230. No other pair uses an adapter.
EMBEDDING = """
theorem ProductReplay.embedding [Parameters] {ι κ φ : Type}
    [hi : Fintype ι] [hc : Fintype κ] [hf : Fintype φ]
    {n s : ℕ} {p : ℕ} [hp : Fact p.Prime]
    {Q : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n} {x : ℝ} :
    embedPolynomial (κ := κ) (φ := φ) (s := s) p n Q ∈ weightAtMost p (slotDepth ι κ φ n s)
        _ 1 x ↔ Q ∈ weightAtMost p _ _ 1 x := by
  fail_if_success exact @embedPolynomial_totalWeight_iff ι κ φ n s p hp hi hc hf Q
  exact @embedPolynomial_totalWeight_iff ι κ φ n s p hp hi hc hf Q x
"""


def product_replay(directory):
    def source(module):
        return original(directory, module)

    pattern = r"\b(?:" + "|".join(map(re.escape, PRODUCT_INPUTS)) + r")\b"

    def translate(text):
        return re.sub(pattern, lambda m: PRODUCT_INPUTS[m[0]], text).replace(".t ", ".atPoint ")

    pairs = checked_pairs(source, "product-reduction.tsv", PRODUCT_MODULES)
    expected = "(`w403962.w895625.w020830, `RationalAbcReading.Preliminary.embedPolynomial_totalWeight_iff)"
    if pairs.count(expected) != 1:
        raise SystemExit("Expected a unique mapping for the product embedding")
    pairs[pairs.index(expected)] = "(`w403962.w895625.w020830, `ProductReplay.embedding)"
    body = re.sub(r"^(?:import P\.M\d+|open w\d+.*)\n", "", source("P.M13230"), flags=re.M)
    return "\n".join([
        "import RationalAbc.ProductExtension",
        "import Lean",
        "open MvPolynomial RationalAbcReading RationalAbcReading.Preliminary",
        "open RationalAbcReading.Auxiliary RationalAbcReading.Certificates",
        "open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint",
        "open RationalAbcReading.WeightedCount.Support",
        "attribute [local instance] slotDecidableEq",
        "noncomputable section",
        EMBEDDING,
        "namespace w270500",
        translate(original(directory, "P.M81211", (10, 15), (33, 51))),
        "end w270500",
        "namespace w403962.w895625",
        "variable [Parameters]",
        original(directory, "P.M65210", (166, 168))
        .replace("v823908.w420976", "CongruentPointMono").replace("w066917", "ProductCutoff")
        .replace("v823908.w042320", "ProductWeights").replace("w966416", "RelationTransfer chosenTests")
        .replace("w819789", "FactorTransfer chosenTests").replace("w794577", "CopyTransfer chosenTests")
        .replace("w075097", "ProductExtension"),
        "end w403962.w895625",
        translate(body),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


FULL_GRID_MODULES = ("P.M87160",)
CHOSEN_GRID_MODULES = ("P.M65210",)

GRID_VOCABULARY = {
    "v129527": "WittCoordinatePolynomial", "v174850": "WittMultiIndex",
    "v957260": "indexWeight", "w080701.w702044": "PrimeFieldClosure",
    "w084218": "translatedWeightAbove", "w199037": "liftForm", "w271546": "weightAtMost",
    "w317477": "wittVariables", "w502878": "indicatorWeight", "w664217": "integerWittPoint",
    "w722469": "truncatedSpace", "ev": "evalWitt", "D": "wittDerivative",
}
# The archive imports the same data with or without a namespace prefix.
GRID_DATA = {
    "v819083": "Vertex", "w004386": "slack", "w193424": "expandedPoint",
    "w300870": "fullGrid", "w534803": "baseTest", "w651953": "slotDepth",
    "w692926": "activeSlots", "w928214": "embedPolynomial", "w988133": "Slot",
}
FULL_VOCABULARY = {
    **GRID_VOCABULARY, **GRID_DATA,
    "w140159": "fullGridTest", "v973332": "WittCoordIdx", "w300491": "WittFamily",
    "w439130.v023688": "integerLogHeight", "w439130.v665907": "PolynomialBound",
    "w439130.w667447": "Constraint", "w439130.w783971": "relationSpace",
    "w439130.w949381.w424983": "recursiveGridBound", "w439130.w949381.w465421": "truncatedConstraints",
    "w689164": "LatticeExpression", "w439130.null": "nullFiltration",
}
CHOSEN_VOCABULARY = {
    **GRID_VOCABULARY, **{"v823908." + k: v for k, v in GRID_DATA.items()},
    "w140159": "gridTest", "v074912.w623496": "Parameters.grid", "v074912": "Parameters",
    "v023688": "integerLogHeight", "v665907": "PolynomialBound", "v855993": "WellFormed",
    "v823908.w001238": "stageMultiplicity", "v823908.w005523": "copyPolynomial",
    "v823908.w042320": "ProductWeights", "v823908.w051713": "stageThreshold",
    "v823908.w212192": "copyDifference", "v823908.w273444": "cumulativeWeight",
    "v823908.w300359": "EvaluationBound", "v823908.w420976": "CongruentPointMono",
    "v823908.w658734": "newStage", "v823908.w736890": "MeetsTest",
    "v823908.w749975": "stageScale", "v823908.w770292": "factorExponent",
    "v823908.w797570": "CongruentPoints", "v823908.w929299": "lossRate",
    "v823908.w936705": "stageSlack", "w077423": "AdmissibleData", "w095908": "Choices",
    "w240864": "weightBelow", "w462499": "stageSystem", "w465421": "truncatedConstraints",
    "w479210": "restrictedWeight", "w523261": "variableWeight", "w862382": "stageTarget",
    "w949130": "LocalBounds", "w980814.w061883": "expandedNumerator",
    "w980814.w479237": "expandedExponent", "w988748": "ruleTest",
}


def full_grid_replay(directory):
    return grid_predicates(directory, full=True)


def chosen_grid_replay(directory):
    return grid_predicates(directory, full=False)


def grid_predicates(directory, *, full):
    def source(module):
        return original(directory, module)

    modules = FULL_GRID_MODULES if full else CHOSEN_GRID_MODULES
    table = "full-grid.tsv" if full else "chosen-grid.tsv"
    vocabulary = FULL_VOCABULARY if full else CHOSEN_VOCABULARY
    namespace = "w403962.v823908" if full else "w403962.w895625"
    pairs = checked_pairs(source, table, modules)
    body = re.sub(r"^(?:import P\.M\d+|open w\d+.*)\n", "", source(modules[0]), flags=re.M)
    pattern = r"\b(?:" + "|".join(map(re.escape, vocabulary)) + r")\b"
    body = re.sub(pattern, lambda m: vocabulary[m[0]], body).replace(".t ", ".atPoint ")

    # Compare the values of these definitions, including the grid argument.
    # The declaration table and axiom audit point to the general predicates.
    tests = "fullTests" if full else "chosenTests"
    instances = [
        ("w966416", "RelationTransfer", tests),
        ("w819789", "FactorTransfer", tests),
        ("w794577", "CopyTransfer", tests),
    ]
    if full:
        instances.append(("w600693", "GridExtension", "recursiveGridBound"))
    wrappers = []
    binder = "" if full else " [Parameters]"
    for old, new, argument in instances:
        prefix = f"(`{namespace}.{old}, "
        pair = prefix + f"`RationalAbcReading.Preliminary.{new})"
        if pairs.count(pair) != 1:
            raise SystemExit(f"Expected a unique mapping for {old} and {new}")
        wrappers.append(f"def GridReplay.{old}{binder} : Prop := {new} {argument}")
        pairs[pairs.index(pair)] = prefix + f"`GridReplay.{old})"
    return "\n".join([
        "import RationalAbc.ProductExtension",
        "import Lean",
        "open MvPolynomial RationalAbcReading RationalAbcReading.Preliminary",
        "open RationalAbcReading.Auxiliary RationalAbcReading.Certificates",
        "open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint",
        "open RationalAbcReading.WeightedCount.Support",
        "attribute [local instance] slotDecidableEq",
        "noncomputable section",
        body, *wrappers,
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


COORDINATE_MODULES = ("P.M97954",)

COORDINATE_INPUTS = {
    "v074912": "Parameters", "v823908.w988133": "Slot",
    "v823908.w651953": "slotDepth", "v823908.w692926": "activeSlots",
    "v823908.w962057": "baseSlots", "v823908.w300870": "fullGrid",
    "v823908.w193424": "expandedPoint", "v823908.v819083": "Vertex",
    "v823908.w797570": "CongruentPoints", "v823908.w929299": "lossRate",
    "v823908.w749975": "stageScale", "v823908.w871036": "stageCost",
}


def coordinate_replay(directory):
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "grid-coordinates.tsv", COORDINATE_MODULES)
    body = re.sub(r"^(?:import P\.M\d+|open w\d+.*)\n", "", source("P.M97954"), flags=re.M)
    pattern = r"\b(?:" + "|".join(map(re.escape, COORDINATE_INPUTS)) + r")\b"
    # Line 10 adds [Parameters] to all theorems. Line 32 adds finite
    # instances to the coordinate lemmas, and primality when p occurs.
    # Apply each stronger reading theorem under the original binders.
    wrappers = [
        "open private slotDepth_le from RationalAbc.Terminal.Grid",
        "open private filter_map_sum positive_lossRate lossRatio_le_one from RationalAbc.Terminal.Upper",
    ]
    for old, new in [
        ("w944778", "filter_map_sum"), ("w519988", "filter_map_sum_univ"),
        ("w718215", "slotDepth_le"), ("w812873", "factor_mem_active"),
        ("w203052", "activeSlots_mono"), ("w809611", "baseSlots_subset"),
        ("w563781", "eval_gridPolynomials"), ("w036628", "expanded_grid_eq"),
        ("w385640", "gridCoordinates_congr"), ("w201932", "expanded_stage_eq"),
        ("w761740", "expanded_base_eq"), ("w313520", "representative_congr"),
        ("w641291", "positive_lossRate"), ("w796844", "lossRatio_le_one"),
        ("w228027", "first_stageScale_le"),
    ]:
        prefix = f"(`w403962.w895625.{old}, "
        pair = prefix + f"`RationalAbcReading.Preliminary.{new})"
        if pairs.count(pair) != 1:
            raise SystemExit(f"Expected a unique coordinate mapping for {old} and {new}")
        binders = "[Parameters]"
        term = f"@{new}"
        if old in {"w718215", "w563781", "w036628", "w385640", "w313520"}:
            binders += " {ι κ φ : Type} [hi : Fintype ι] [Fintype κ] [Fintype φ]"
            term += " ι κ φ"
            if old not in {"w718215", "w563781"}:
                term += " hi"
            if old in {"w385640", "w313520"}:
                binders += " {n s k p : ℕ} [Fact p.Prime]"
                term += " n s k p"
        wrappers.append(f"def CoordinateReplay.{old} {binders} := {term}")
        pairs[pairs.index(pair)] = prefix + f"`CoordinateReplay.{old})"
    return "\n".join([
        "import RationalAbc.Terminal.Upper",
        "import Batteries.Tactic.OpenPrivate",
        "import Lean",
        "open MvPolynomial RationalAbcReading RationalAbcReading.Preliminary",
        "noncomputable section",
        "attribute [local instance] slotDecidableEq",
        re.sub(pattern, lambda m: COORDINATE_INPUTS[m[0]], body),
        *wrappers, CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


LIFT_MODULES = ("P.M99057",)

LIFT_INPUTS = {
    "v973332": "WittCoordIdx", "v174850": "WittMultiIndex", "v957260": "indexWeight",
    "v129527": "WittCoordinatePolynomial", "w269440": "coordWeight",
    "w080701.w702044": "PrimeFieldClosure", "w271546": "weightAtMost",
    "w928214": "embedPolynomial", "w651953": "slotDepth", "w199037": "liftForm",
    "w606670": "mem_weightAtMost_iff", "w423200": "mem_exactWeight_iff",
    "w952297": "homogeneous_lift_exactWeight", "ev": "evalWitt",
    "w317477": "wittVariables", "w548559.w265716": "DegreeBound",
    "w100584": "Membership.digitFiltration", "w278581": "Membership.variableWeight",
    "w600693.w724631": "Membership.weight_of_totalDegree",
    "w270500.w994173": "Membership.filtration_mono",
    "w270500.w435199": "Membership.weight_of_substitution", "w042320": "ProductWeights",
}


def lift_replay(directory):
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "lift-weights.tsv", LIFT_MODULES)
    old = "(`w403962.v823908.w983127, `RationalAbcReading.Preliminary.embedPolynomial_weight)"
    if pairs.count(old) != 1:
        raise SystemExit("Expected a unique mapping for the weight-one embedding")
    pairs[pairs.index(old)] = "(`w403962.v823908.w983127, `LiftReplay.embedding)"
    pattern = r"\b(?:" + "|".join(map(re.escape, LIFT_INPUTS)) + r")\b"

    def translate(text):
        return re.sub(pattern, lambda m: LIFT_INPUTS[m[0]], text)

    # P.M99057 applies the change of coordinates from P.M81211 with
    # unit weights. The teaching lemma handles arbitrary slot weights.
    return "\n".join([
        "import RationalAbc.ProductWeights",
        "import Lean",
        "open MvPolynomial RationalAbcReading RationalAbcReading.Preliminary",
        "open RationalAbcReading.Auxiliary RationalAbcReading.Certificates",
        "open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint",
        "open RationalAbcReading.WeightedCount.Support",
        "noncomputable section",
        "namespace w270500",
        translate(original(directory, "P.M81211", (10, 15), (33, 51))),
        "end w270500",
        "namespace w403962.v823908",
        translate(original(directory, "P.M99057", (13, 55))),
        "def LiftReplay.embedding {ι κ φ : Type} {n s p : ℕ} [hp : Fact p.Prime] :=",
        "  @embedPolynomial_weight ι κ φ n s p hp 1",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


FACTOR_MODULES = ("P.M28573",)
COPY_MODULES = ("P.M53202",)
RELATION_MODULES = ("P.M73078",)

# These are imported names only. Each module keeps its declaration names,
# local variables, case splits and recursion. Open the three transfer
# predicates at fullTests, as checked against P.M87160 in the full-grid suite.
TRANSFER_INPUTS = {
    "D": "wittDerivative", "ev": "evalWitt", "v129527": "WittCoordinatePolynomial",
    "v159054": "translateWitt", "v174850": "WittMultiIndex", "v393700": "evalWitt_add",
    "v480196": "neg", "v712382": "congr", "v957260": "indexWeight", "v973332": "WittCoordIdx",
    "w004386": "slack", "w005523": "copyPolynomial", "w014659": "indicatorWeight_nonneg",
    "w034142": "pow_mem_weightAtLeast", "w039200": "translatedFiltration",
    "w049429": "truncate_integerWittPoint_eq", "w073250": "expandAtSum",
    "w073840": "indexWeight_nonneg", "w080701.w702044": "PrimeFieldClosure",
    "w084218": "translatedWeightAbove", "w100584": "Membership.digitFiltration",
    "w140159": "fullGridTest", "w193424": "expandedPoint", "w199037": "liftForm",
    "w201616": "ambientConstraints_inf", "w212192": "copyDifference",
    "w217893": "ambientConstraints", "w230301": "mem_weightAbove_iff",
    "w262550": "mul_mem_weightAtLeast", "w263582": "Membership.indicator_univ",
    "w269440": "coordWeight", "w270185": "mul_mem_translatedWeightAbove",
    "w270500.w014659": "indicatorWeight_nonneg",
    "w270500.w123060": "Membership.exactWeight_implies_upper_bound",
    "w270500.w215250": "lower_of_exact", "w270500.w236240": "Membership.X_pow_exactWeight",
    "w270500.w451970": "weightAbove_mul", "w270500.w521463": "weightBelow_of_le",
    "w270500.w778541": "weightAbove_of_lower", "w271546": "weightAtMost",
    "w278581": "Membership.variableWeight", "w290997": "translatedWeightAbove_zero",
    "w294710": "Membership.mul_mem_weightAtMost", "w300491": "WittFamily",
    "w300491.map": "mapFamily", "w300491.w117707": "mapFamily_integerWittPoint",
    "w300870": "fullGrid", "w317477": "wittVariables", "w333856": "Membership.relax_weight_bound",
    "w360719": "weightAtLeast", "w373627": "product_weights", "w439130.w667447": "Constraint",
    "w439130.w949381.w465421": "truncatedConstraints", "w502878": "indicatorWeight",
    "w510483": "slotVariables", "w516864": "mem_weightBelow_iff", "w518310": "weightAbove",
    "w534803": "baseTest", "w539713": "pow_mem_weightAtMost", "w544844": "Membership.digitWeight",
    "w545178": "mul_mem_weightAbove", "w548559.w178168": "weightFiltration",
    "w548559.w265716": "DegreeBound", "w548559.w560912": "Filtration",
    "w548559.w560912.v912193": "Filtration.aeval_of_equal_weight",
    "w548559.w731466": "mem_weightFiltration", "w548559.w789809": "constant_mem",
    "w548559.w891024": "weight_cast", "w548559.w901833": "variable_mem",
    "w548559.w957124": "weightFiltration_mono", "w548977": "exactWeight",
    "w566167": "Membership.evalWitt_mem_filtration", "w595802": "Membership.exactWeight_pow",
    "w600693.w032307": "degreeBound_aeval_difference", "w600693.w104209": "map_integer_aeval",
    "w600693.w126766": "eval_integerWittPoint",
    "w600693.w266792": "Membership.intCast_degreeBound",
    "w600693.w724631": "Membership.weight_of_totalDegree", "w606670": "mem_weightAtMost_iff",
    "w647864": "mem_ambient_joinList", "w651624": "centered_variable_bound",
    "w651953": "slotDepth", "w657135": "integerWittPoint_coeff_zero",
    "w664217": "integerWittPoint", "w689164": "LatticeExpression",
    "w689164.v350108": "LatticeExpression.joinList", "w692926": "activeSlots",
    "w695311": "evalWitt_X", "w715585": "translated_lower_of_filtration",
    "w722469": "truncatedSpace", "w723958": "indexWeight_eq_sum", "w731930": "slotDegree",
    "w763942": "indexWeight_add", "w780248": "derivative_weightAtMost",
    "w794577": "CopyTransfer fullTests", "w804917": "raise_weight_limit",
    "w819789": "FactorTransfer fullTests", "w853577": "mem_ambientConstraints",
    "w910113": "mem_weightAtLeast_iff", "w920867": "truncate_eval_variables",
    "w928214": "embedPolynomial", "w957321": "Membership.weightAtMost_of_filtration",
    "w962057": "baseSlots", "w965482": "Membership.scaled_weight_eq",
    "w966416": "RelationTransfer fullTests", "w970017": "depth_le", "w988133": "Slot",
}


def _transfer_replay(directory, table, modules, reading, start, adaptation=None):
    def source(module):
        return original(directory, module)

    module, = modules
    pairs = checked_pairs(source, table, modules)
    # Skip the imports and open commands. P.M53202 has a two-line open.
    body = "\n".join(source(module).splitlines()[start - 1:])
    names = sorted(TRANSFER_INPUTS, key=len, reverse=True)
    pattern = r"\b(?:" + "|".join(map(re.escape, names)) + r")\b"
    body = re.sub(pattern, lambda m: TRANSFER_INPUTS[m[0]], body)
    body = body.replace(".t (", ".atPoint (")
    if module == "P.M53202":
        # P.M67784 line 28 and P.M81211 line 71 differ in argument order.
        body = body.replace("w778541 hI h'", "weightAbove_of_lower h' hI")
    bridge = ""
    if adaptation:
        old, new, bridge = adaptation
        prefix = f"(`w403962.v823908.{old}, "
        pair = prefix + f"`RationalAbcReading.Preliminary.{new})"
        if pairs.count(pair) != 1:
            raise SystemExit(f"Expected a unique mapping for {old} and {new}")
        pairs[pairs.index(pair)] = prefix + "`TransferReplay.adapted)"
    return "\n".join([
        f"import RationalAbc.Transfers.{reading}",
        "import Batteries.Tactic.OpenPrivate",
        "import Lean",
        "open scoped NNReal BigOperators",
        "open MvPolynomial RationalAbcReading RationalAbcReading.Preliminary",
        "open RationalAbcReading.Auxiliary RationalAbcReading.Certificates",
        "open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint",
        "open RationalAbcReading.WeightedCount.Support",
        "noncomputable section",
        "attribute [local instance] slotDecidableEq",
        "namespace w403962.v823908",
        body, bridge, CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


def factor_replay(directory):
    return _transfer_replay(directory, "factor-transfer.tsv", FACTOR_MODULES, "Factor", 13)


def copy_replay(directory):
    # The monomial lemma in P.M53202 includes an unused primality instance.
    return _transfer_replay(directory, "copy-transfer.tsv", COPY_MODULES, "Copy", 16, (
        "w611047", "monomial_mem_filtration", """
open private monomial_mem_filtration from RationalAbc.Transfers.Copy
def TransferReplay.adapted {p : ℕ} [Fact p.Prime] := @monomial_mem_filtration p
"""))


def relation_replay(directory):
    # P.M73078 and P.M53202 each declare a private w039775. Replay the
    # files separately and apply the shared lemma in P.M73078's order.
    return _transfer_replay(directory, "relation-transfer.tsv", RELATION_MODULES, "Relation", 13, (
        "w039775", "mem_join_of_forall", """
def TransferReplay.adapted (p : ℕ) [Fact p.Prime] {τ V : Type} [DecidableEq τ]
    (dep : τ → ℕ) (N : ℝ) (y : V → τ → ℤ)
    (x₀ : LatticeExpression (Constraint τ V)) (l : List (LatticeExpression (Constraint τ V)))
    {q : truncatedSpace p dep (PrimeFieldClosure p) N} :=
  @mem_join_of_forall τ V _ p _ dep N y q x₀ l
"""))


RANK_ERROR_MODULES = ("P.M21395",)


def rank_error_replay(directory):
    def source(module):
        return original(directory, module)

    pairs = checked_pairs(source, "rank-errors.tsv", RANK_ERROR_MODULES)
    old = "(`w403962.w402382, `RationalAbcReading.Preliminary.Selection.relative_error)"
    if pairs.count(old) != 1:
        raise SystemExit("Expected a unique mapping for the relative error")
    pairs[pairs.index(old)] = "(`w403962.w402382, `RankReplay.relative)"
    # Keep the archive lattice class and projection here. The teaching
    # theorem takes four real numbers, in this case the two pairs of ranks.
    header = original(directory, "P.M21395", (17, 21))
    return "\n".join([
        "import RationalAbc.SelectionErrors",
        "import Lean",
        "open Filter Topology",
        "noncomputable section",
        "namespace w357961",
        original(directory, "P.M01175", (13, 25)),
        "end w919496",
        "end w357961",
        original(directory, "P.M21395", (3, 68)),
        header.replace("theorem w402382", "theorem RankReplay.relative"),
        "  unfold w357961.w919496.rel",
        "  exact RationalAbcReading.Preliminary.Selection.relative_error ha hab",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


def restriction_comparisons(directory):
    """Replay the restriction proofs with the archived chosen-grid predicates."""
    def source(module):
        return original(directory, module)

    module = "P.M18003"
    pairs = checked_pairs(source, "abc-restriction.tsv", (module,))
    vocabulary = {
        "v823908.w140159": "fullGridTest",
        "w689164.v350108": "LatticeExpression.joinList",
        "w689164": "LatticeExpression", "w667447": "Constraint",
        "w978196": "embedGrid", "v823908.w983209": "relation_transfer",
        "v823908.w749011": "factor_transfer", "v823908.w366803": "copy_transfer",
        **CHOSEN_VOCABULARY,
    }
    body = "\n".join([
        original(directory, module, (6, 7), (12, 24)),
        original(directory, "P.M65210", (24, 88)),
        original(directory, module, (26, 65)), "end",
    ])
    pattern = r"\b(?:" + "|".join(map(re.escape, vocabulary)) + r")\b"
    body = re.sub(pattern, lambda m: vocabulary[m[0]], body).replace(".t ", ".atPoint ")
    return "\n".join([
        "open scoped NNReal BigOperators",
        "open MvPolynomial RationalAbcReading RationalAbcReading.Preliminary",
        "open RationalAbcReading.Auxiliary RationalAbcReading.Certificates",
        "open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint",
        "open RationalAbcReading.WeightedCount.Support",
        "attribute [local instance] slotDecidableEq",
        body,
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


def predicate_comparisons(directory):
    """Check all nine definitions and both directions of the five-field record."""
    def source(module):
        return original(directory, module)

    modules = ("P.M35199", "P.M44363")
    pairs = checked_pairs(source, "abc-predicates.tsv", modules)
    vocabulary = {
        **GRID_VOCABULARY, "w439130.v023688": "integerLogHeight", "v023688": "integerLogHeight",
        "v665907": "PolynomialBound", "w673368": "RuleSystem", "w667447": "Constraint",
        "w689164": "LatticeExpression", "w240864": "weightBelow", "null": "nullFiltration",
    }
    body = "\n".join([
        original(directory, "P.M35199", (3, 5), (9, 46)), "end",
        original(directory, "P.M44363", (4, 10), (14, 38)), "end",
    ])
    pattern = r"\b(?:" + "|".join(map(re.escape, vocabulary)) + r")\b"
    body = re.sub(pattern, lambda m: vocabulary[m[0]], body)
    return "\n".join([
        "open MvPolynomial RationalAbcReading RationalAbcReading.Preliminary",
        "open RationalAbcReading.Auxiliary RationalAbcReading.Certificates",
        "open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint",
        "open RationalAbcReading.WeightedCount.Support",
        body.replace("| .t ", "| .atPoint ").replace("| .c ", "| .weightCut "),
        """
example (T : RuleSystem) (Q : ℕ) (J : ℝ) (q : ℕ)
    (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) :
    w439130.E.w077423 T Q J q y e ↔ AdmissibleData T Q J q y e :=
  ⟨fun h => ⟨h.zero, h.adm, h.small, h.wt, h.w031609⟩,
   fun h => ⟨h.zero, h.adm, h.small, h.wt, h.factors⟩⟩
""",
        "set_option smartUnfolding false",
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
    ])


SUITES = {
    "abc-predicates": predicate_comparisons,
    "abc-restriction": restriction_comparisons,
    "selection-rules": selection_replay,
    "terminal-inputs": terminal_replay,
    "stage-slots": slots_replay,
    "fixed-inputs": fixed_replay,
    "fixed-admissibility": admissible_replay,
    "stage-system": parameter_replay,
    "rule-length": length_replay,
    "product-powers": powers_replay,
    "product-reduction": product_replay,
    "full-grid": full_grid_replay,
    "chosen-grid": chosen_grid_replay,
    "factor-transfer": factor_replay,
    "copy-transfer": copy_replay,
    "relation-transfer": relation_replay,
    "grid-coordinates": coordinate_replay,
    "lift-weights": lift_replay,
    "rank-errors": rank_error_replay,
}
