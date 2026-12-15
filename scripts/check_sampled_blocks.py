"""Replay all P.M16955 declarations on the projected sample inputs."""

import csv

from check_abc import CHECK_PAIRS, ROOT, original
from check_filtration_indicators import source_rows
from check_geometry_support import READING
from check_local_geometry import rename, stripped

TABLE = "abc-sampled-blocks"
FILE = "RationalAbc/LocalEstimate/SampledBlocks.lean"
MODULE = "P.M16955"
NAMES = {
    "w843970": "respectsCells_of_opposite", "w013401": "first_level", "w958306": "second_level",
    "w150964": "first_up", "w695135": "first_zero", "v836415": "coordinate",
    "w725504": "coordinate_up", "w201609": "flattened", "w638511": "coordinate_representatives",
    "w763015": "normal_combination", "w292555": "coordinate_pairing", "w987695": "flattened_law",
    "v008408": "law", "w463320": "twisted_singleton", "w402734": "shifted_step_split_sum_cell",
    "v402590": "shift", "w447454": "shift_image", "w222759": "shift_sum",
    "w365136": "shift_cancellation", "w572741": "shift_split", "w861924": "augmentedWeight",
    "w348238": "shift_add_first", "w867545": "augmented_split",
    "w346507": "prediction", "w568112": "prediction_apply", "w329747": "pairing_augmented",
    "w726760": "coordinate_augmented", "w374202": "augmented_variance",
    "w235957": "prediction_variance", "v551651": "meet", "w281695": "gaussianModel",
}
SHARED = {
    "w357961": "LinearSystems", "w560388": "Coordinates", "w779380": "GaussianGrid",
    "w049257": "RationalAbcReading.LocalEstimate (flattenPairs map_flattenPairs joint_gaussian_tail)", "w704127": "SampledBlocks", "v080436": "PairSample",
    "w733344": "gaussianPairs", "w630197": "PrimeModel", "w075803": "ResidueGeometry",
    "w745122": "ResidueFamily", "w131897": "Sample", "w420018": "MeasureLattice",
    "w694147": "CompleteValuedLattice", "w560912": "LatticeFiltration",
    "w880964": "IsOpposite", "w911999": "RespectsCells", "w746031": "CancelsOnSteps",
    "v642264": "levelSpan", "v663444": "basisVector", "w174216": "levelSelector",
    "w816164": "OppositePair", "v663963": "pushforward", "flat": "flattenPairs",
    "w499190": "levelFiltration", "w807418": "down", "w697426": "cells",
    "w562258": "first_up", "w131698": "first_down", "w361322": "second_up",
    "w740434": "second_down", "v645707": "CenteredGaussian", "w381257": "ShiftedBoxEstimate.coneSum",
    "w338109": "apply_sum", "w405995": "uniform", "w530770": "coneInner",
    "w460754": "coneInner_levelSelector", "w019764": "measure_eq_pi_of_orthogonal",
    "w206583": "coneInner_self", "w975475": "map_flattenPairs",
    "w616670": "twistedFiltration", "w340883": "pairSum", "w110173": "measurable_pairSum",
    "w224517": "opposite", "w044751": "shiftSpace", "w160584": "shift_add_and_respectsCells",
    "w011158": "coneInner_apply_add", "w225675": "coneNorm", "w044525": "coneInner_comm",
    "w553964": "subspaceLength", "w686169": "exists_gaussian_coupling", "w872841": "cell_mono_ae",
    "w570824": "inf_le_step_box", "w962781": "joint_gaussian_tail", "w919496": "ValuedLattice",
    "w472769": "val_mono", "w207321": "GaussianModel", "w536150": "zero_eq_cell",
    "w263609": "rectangle", "w348245": "fraction",
}


def adapted(source):
    # The archived sample bundle has the ambient action and richer
    # block data. Work with just the projections in GaussianSample.
    # Replace proofs where those fields are no longer available.
    lines = source.splitlines()
    for a, b, proof in [
        (16, 17, "open RationalAbcReading.Lifts\nopen MetricCone Sampling ValuedSpace Selectors BlockShift"),
        (23, 27, "  exact BlockImages.respectsCells_of_all_cancel C o h c"),
        (35, 39, "  exact d.b.first_level_image β hi"),
        (43, 44, "  exact d.b.second_level_image β hi"),
        (48, 48, "  d.b.translated_first β z"),
        (59, 59, "  | (β, true) => (d.b.second_span β).trans (d.w958306 β le_rfl)"),
        (106, 106, "  d.laws.shift_eq d.mass d.pos β"),
        (108, 108, "  exact d.laws.shift_sum d.mass d.pos β"),
        (113, 119, """  rw [w447454]
  rcases eq_or_ne β β' with rfl | ne
  · simpa only [BlockImages.ambient] using shift_cancels (M := W.M) (ζ := d.b.ambient β) (d.laws.ambient_laws d.mass d.pos β) hl
  · rcases hl with rfl | rfl
    · have e := d.laws.other ne.symm 0 (.inl (shiftSpace_fg (p := p) (m := j β)))
      unfold cancelsAlong at e
      rw [d.b.first_at_zero, d.laws.first_down] at e
      simpa only [BlockImages.ambient] using e
    · have e := d.laws.second_other ne.symm (.inl (shiftSpace_fg (p := p) (m := j β)))
      unfold cancelsAlong at e
      rw [d.b.second_span, d.laws.second_down] at e
      simpa only [BlockImages.ambient] using e"""),
        (122, 124, """  d.cells.split _ fun γ => by
    unfold cancelsAt
    rw [d.w695135, d.laws.first_down, d.b.second_span, d.laws.second_down]
    exact ⟨d.w365136 β γ (.inl rfl) a, d.w365136 β γ (.inr rfl) a⟩"""),
        (131, 131, "  rw [v402590, d.b.intoAmbient_box, w861924, h.add E _ _ d.b.uniform, h.add E _ _ d.b.uniform, ← d.w013401 β (j β).le_succ,"),
    ]:
        lines[a - 1:b] = [proof] + [""] * (b - a)
    text = stripped("\n".join(lines))
    for before, after in [
        ("w560912.w911999", "LatticeFiltration.CancelsOnIndicator"),
        ("w560912.w638511", "LatticeFiltration.exists_coordinate_Lp"),
        ("d.v663616", "d.b.first"), ("d.v598741", "d.b.second"),
        ("d.w622778", "d.b.twist_first"), ("d.w544667", "d.laws.sum_event d.cells"),
        ("d.laws.sum_event d.cells β _", "d.laws.sum_event d.cells β (p ^ j β)"),
        ("d.w855168", "d.cells.zero_eq_cell"), ("d.v062926", "d.laws.twist_fixed"),
        ("(d.b.first β _).w224517", "(d.b.first β (p ^ j β)).opposite"),
        ("W.M.F", "W.M.UnitFiltration"), ("hyp 1 l", "BlockSubmodule.hyperplane p (j β') l"),
        ("obtain ⟨κ₁, l, h⟩ := d.ex.zeta", "have h := d.b.linear"),
        ("d.ex.normal E _ d.w405995", "d.normal _"), ("d.ex.pos", "d.pos"),
        ("d.lt", "d.b.lt"), ("d.w405995", "d.b.uniform"),
        ("  w402734 :=", "  shifted_step_split_sum_cell :="),
    ]:
        text = text.replace(before, after)
    for slot in ("β", "β'"):
        text = text.replace(f"w169362 (d.b.w553964 {slot})", f"d.b.intoAmbient {slot}")
        text = text.replace(f"(d.b.X {slot}).ζ", f"d.b.assign {slot}")
    return text


def body(source, teaching=False):
    return "\n".join(["noncomputable section", "namespace " + READING,
                      rename(adapted(source), SHARED | NAMES if teaching else SHARED, MODULE),
                      "end " + READING, "end\n"])


def ledger(source):
    return source_rows(FILE, {MODULE: source}, SHARED | NAMES)


def comparisons(directory):
    source = original(directory, MODULE)
    rows = list(ledger(source))
    with (ROOT / f"data/{TABLE}.tsv").open(encoding="utf-8") as stream:
        if rows != list(csv.DictReader(stream, delimiter="\t")):
            raise ValueError("Check sampled blocks ledger")
    names = [(READING + "." + rename(r["source_name"], SHARED, MODULE), r["reading_name"]) for r in rows]
    pairs = ",\n    ".join(f"(`{old}, `{new})" for old, new in names)
    return body(source) + CHECK_PAIRS.replace("PAIRS", pairs)


SUITES = {TABLE: comparisons}