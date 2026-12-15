"""Replay all of P.M80329 using the projected letter action."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-spectral-words"
FILE = "RationalAbc/LocalEstimate/SpectralWords.lean"
MODULE = "P.M80329"
NAMES = {
    "w853853": "RespectsSpectralAction", "v122109": "one", "v227210": "prod",
    "v791575": "of_unit", "w017790": "mapsSteps", "w543280": "commute_torus",
    "w477954": "smul_of_commuting", "w797332": "shear_preserves_of_support",
    "w265902": "shear_exchange", "w826190": "line_admissible",
    "w358566": "basisLine_graded", "w056386": "respects_of_transport_eq",
    "w459291": "letter_respects", "w342552": "word_respects",
    "w894873": "torus_fixed_basis", "w198913": "familyAction_cons",
    "w325347": "familyAction_nil", "w774059": "familyOrbit_eq",
    "w223822": "familyOrbit_cons", "w045133": "familyAction_scale",
    "w346696": "shear_letter_exchange", "w663660": "conditional_shear_orbit",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates.GaussianGrid",
    "w903466": "MetricCone", "v747052": "SubmoduleModel", "w322504": "ValuedSpace",
    "v945542": "mapEnd", "w135733": "mapEnd_mul", "w509634": "UniformPeriodicBound",
    "w816164": "OppositePair", "w697109": "CommutesWith", "w196339": "map_spectralEval",
    "w963078": "unitAction_eq_of_stable", "w033884": "valuePreservingAutos",
    "v879065": "SpectralOperator", "w287216": "unitAction", "w147806": "app_mapEnd",
    "w702044": "PrimeFieldClosure", "w880008": "preservesLength",
    "w214036": "mem_weightSpace_iff", "w650187": "frameImage_span",
    "w417160": "gradedBy_of_le_weightSpace", "w743046": "shear_preserves_weights",
    "w161170": "CarriesWeights", "w735106": "GradedBy", "w519805": "BlockFrame.shear",
    "w892202": "BlockFrame.shear_apply", "w217645": "action_assign", "w677758": "transport",
    "v945348": "weightPair", "w110838": "singlePair", "w834862": "cancels_of_graded",
    "w533742": "commutesWith_weightPair", "w684678": "transport_weightPair",
    "v308409": "units_inv", "v657442": "vectorSpan", "v662648": "project.familyOrbit",
    "v663444": "basisVector", "v688623": "spectralEval", "w065918": "CoordinateShears",
    "w205080": "letter_add", "w234091": "BlockFrame", "w248723": "WeightedFrame",
    "w256450": "torus_letter", "w341874": "project.familyAction", "w351584": "BlockWord",
    "w480725": "Admissible", "w522434": "spectralEval_stable", "w617383": "BlockVector",
    "w633124": "MapsSteps", "w636421": "empty_orbit", "w868153": "project.letterAt",
    "w927538": "step_smul", "w942977": "FrameSystem.wordAction",
    "w951076": "FrameSystem.letterAt_zero",
}


def body(source, teaching=False):
    text = "open RationalAbcReading.Lifts\n" + stripped(source)
    text = text.replace('open w903466 w357961.w080701', 'open MetricCone BlockSubmodule ValuedSpace BlockLaws')
    text = text.replace('M.F', 'M.UnitFiltration').replace('.tor ', '.torus ')
    text = text.replace('(X : w248723 m Ω κ)', '{ops : FrameOperations Ω} (X : w248723 m Ω κ ops)')
    text = text.replace('X.a ', 'X.actionHom ').replace('X.ζ', 'X.assign')
    text = text.replace('unfold w868153', 'simp only [X.letter_formula]')
    text = text.replace('w351584.at', 'FrameSystem.atIndex')
    text = text.replace('(w519805 0 _).1 ((w519805 a w).1 v)', '(w519805 0 (u + u a • w.erase a)).1 ((w519805 a w).1 v)')
    text = text.replace('simp [w341874,', 'simp [FrameSystem.familyAction,')
    text = text.replace('← w256450', '← X.w256450').replace('hab, w205080', 'hab, X.w205080')
    return "\n".join(["noncomputable section", "namespace " + READING,
                      rename(text, SHARED | NAMES if teaching else SHARED, MODULE),
                      "end " + READING, "end\n"])


def ledger(source):
    return source_rows(FILE, {MODULE: source}, SHARED | NAMES)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check spectral-words ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    # P.M73641 writes this same hyperplane with the identity frame explicit.
    frame_identity = """
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open BlockSubmodule BlockLaws
example (p m a : ℕ) : frameHyperplane (1 : BlockFrame p m) a = hyperplane p m a := rfl
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
"""
    return frame_identity + body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
