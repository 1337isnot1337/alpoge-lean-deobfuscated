"""Replay the full P.M06831 shift in a single block."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-block-shift"
FILE = "RationalAbc/LocalEstimate/BlockShift.lean"
MODULE = "P.M06831"
NAMES = {
    "w044751": "shiftSpace", "w991473": "shiftSpace_fg", "w493612": "level_le_span",
    "w263650": "level_le_hyperplane", "w170315": "levels_disjoint",
    "w472223": "twist_join", "w263121": "twist_meet", "w809191": "sum_eq_shift",
    "w625695": "twist_sum", "w254586": "shift_cancels",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates", "w779380": "GaussianGrid",
    "w049257": "BlockShift", "w943200": "BlockSubmodule", "v642264": "levelSpan",
    "v663444": "basisVector", "w616680": "level_finite", "w617383": "BlockVector",
    "w103036": "level_full", "w322504": "ValuedSpace", "w702044": "PrimeFieldClosure",
    "w199202": "BlockLaws", "w161072": "sum_of_disjoint",
    "w560912": "LatticeFiltration", "w746031": "CancelsOnSteps",
}


def body(source, teaching=False):
    text = stripped(source).replace("open w903466 w357961.w080701", "open RationalAbcReading.Lifts.MetricCone BlockSubmodule")
    text = text.replace("hyp 1 ", "hyperplane p m ").replace("M.F", "M.UnitFiltration")
    text = text.replace("h.mod ", "h.modular ").replace("w582036 _ m.le_succ", "level_le_full _ m")
    text = text.replace("(w804277.w528877.2 (by simp [h]))", "(basis_mem h)")
    text = text.replace("(w546812 (1 : w234091 p m) 0).disjoint", "(coordinate_disjoint p m 0)")
    # For c * p^m = 0 use divisibility in ℕ directly, with no valuation convention.
    text = text.replace("w804277.w528877.1", "vanishes_at")
    text = text.replace("simpa [mul_comm] using off", "simpa [basisVector, mul_comm] using off")
    text = text.replace("(w389867.w011503 le_rfl m c).1 (w389867.w541646.2 one)", "multiple_of_p one")
    text = text.replace("w389867.v534788 le_rfl", "last_power_zero")
    text = text.replace("add_zero, mul_comm, mul_smul]", "add_zero, mul_comm, mul_smul, levelSpan, Nat.add_sub_cancel_left, pow_one]")
    # The case used in the source is finite, with the identity basis.
    text = text.replace("h.w990904 (Submodule.fg_span_singleton _) (w995239 1 l) (w546812 1 l) (.inl w991473)",
                        "h.cancels_split l w991473")
    return "\n".join(["noncomputable section", "namespace " + READING,
                      rename(text, SHARED | NAMES if teaching else SHARED, MODULE),
                      "end " + READING, "end\n"])


def ledger(source):
    return source_rows(FILE, {MODULE: source}, SHARED | NAMES)


def compare_laws(directory):
    """Keep the source record separate. Transport each field in both directions."""
    names = SHARED | {
        "w530770": "coneInner", "w415338": "ContainsTail", "w480725": "Admissible",
        "w339841": "logIndex", "v296260": "totalValue", "w199202": "ArchivedBlockLaws",
    }
    record = original(directory, "P.M30832", (62, 70)).replace("M.F", "M.UnitFiltration")
    return """
noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockShift
open RationalAbcReading.Lifts.MetricCone BlockSubmodule
variable {p : ℕ} [Fact p.Prime]
""" + rename(record, names, "P.M30832") + """
example {m : ℕ} {M : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ}
    {Z : BlockSubmodule p m → M.UnitFiltration} :
    ArchivedBlockLaws m κ Z ↔ BlockLaws m κ Z :=
  ⟨fun h => ⟨h.mass, h.pos, h.bot, h.top, h.mod, h.w361286, h.w107468, h.w871252⟩,
   fun h => ⟨h.mass, h.pos, h.bot, h.top, h.modular, h.finite, h.mixed, h.tails⟩⟩
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockShift
end
"""


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check block shift ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return compare_laws(directory) + body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}
