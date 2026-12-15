"""Source statement comparisons for the finite weight-window argument."""
import re


def window_comparisons(directory, original):
    """Feed archived theorem statements to the corresponding teaching lemmas.

    This checks the three charts on the shared integral triple. The general
    jet field T.v319415 is specialized to the intersection T.jets at these
    charts. The last inequality is proved via a different query, so it is
    checked separately at the level of the transfer conclusion.
    """
    names = {
        "w322504": "ValuedSpace", "w560912": "LatticeFiltration",
        "M.F": "M.UnitFiltration", "M.v296260": "(totalValue (M.Sub Unit))",
        "T.v319415.w915440": "T.jets", "w327685": "IntegralLevels",
        "v259673": "IntegralTriple.charts", "v463997": "firstMoment", "v089970": "matrixAction",
        "w741098": "JetSteps.changeMatrix", "w786356": "WeightWindow.pascal",
        "w380327": "WeightWindow.columns", "v345744": "columnLoss", "w673381": "lengthLoss",
        "w225675": "coneNorm", "w553964": "subspaceLength", "w615494": "chooseWeight",
        "v269580": "below", "w856118": "boundary", "v494659": "atLeast", "Val": "WeightWindow.values",
        "v945542": "mapEnd", "v688623": "diagonal", "w839332": "WeightWindow.errorSpace",
        "tov747052": "toSubmoduleModel", "w775052": "endomorphismAlgebra",
        "w919496": "ValuedLattice", "w381057": "clipRound", "v933416": "translate",
        "v777704": "indicatorFiltration", "w530770": "coneInner",
    }
    pattern = re.compile(r"\b(?:" + "|".join(map(re.escape, names)) + r")\b")

    def check(module, i, j, name, proof):
        raw = original(directory, "P.M" + module, (i, j)).strip()
        header, sep, _ = raw.rpartition(" :=")
        prefix = "theorem " + name
        if not header.startswith(prefix + " ") or not sep:
            raise ValueError(f"Unexpected window statement in P.M{module}:{i}–{j}")
        ty = pattern.sub(lambda match: names[match[0]], header.removeprefix(prefix))
        return "example" + ty + " :=\n  " + proof

    return "\n".join([
        """section
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace LatticeFiltration ProjectiveInterpolation
open scoped NNReal
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} (T : IntegralTriple M) (S : SampledTriple M)""",
        check("76341", 31, 32, "w184628", "triangle_sum a n"),
        check("19127", 108, 109, "w327685.w803044", "h.sq_sum"),
        check("19127", 111, 112, "w327685.w649972", "h.indicator_sum S"),
        check("17080", 16, 18, "v720589", "small_entry hc hW hT hS"),
        check("17080", 60, 60, "w496228", "IntegralTriple.charts_det v"),
        check("17080", 62, 62, "w248646", "IntegralTriple.charts_separate"),
        check("17080", 66, 66, "w706488", "T.integral_inputs v"),
        check("17080", 75, 75, "w894628", "T.mono_A"),
        check("17080", 76, 76, "w145614", "T.mono_A'"),
        check("17080", 79, 79, "w960625", "T.entry_eq_bot he hi"),
        check("17080", 87, 87, "w575831", "T.firstMoment_cancel"),
        check("17080", 104, 104, "w426811", "IntegralTriple.reverse_chart e y i"),
        check("17080", 111, 111, "w512252", "IntegralTriple.pascal_chart e"),
        check("17080", 121, 121, "w580239", "T.jets_le_columns e"),
        check("17080", 143, 143, "w643934", "T.columnLoss_nonneg s d"),
        check("17080", 147, 147, "w314788", "T.lengthLoss_nonneg he"),
        check("17080", 152, 152, "w445333", "T.diagonal_loss_le t"),
        check("17080", 165, 167, "w815246", "hz.triangle"),
        check("53369", 54, 55, "w685047", "rel_le_defect f hY h"),
        check("53369", 63, 64, "w408450", "step_clipRound_int R z m"),
        check("53369", 69, 69, "w057735", "clipRound_le z h"),
        check("53369", 74, 74, "w159932", "le_clipRound z h"),
        check("53369", 92, 93, "w604776", "S.rounded_compl hΛ R m"),
        """variable (p : ℕ) [Fact p.Prime] [CharP K p]
  (G : IntegerResolution M) {boundary : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}""",
        check("53369", 20, 22, "w516705", "choose_window p hn h₁ h₂"),
        check("53369", 30, 35, "w936184", "diagonal_values p T G h₁ h₂ hn hR w112245 w270582 hd l"),
        "end",
    ])
