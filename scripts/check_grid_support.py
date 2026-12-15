"""Check the conditional grid adapters. No whole-module coverage is inferred."""

import argparse
from pathlib import Path
import re
import subprocess

from check_abc import CHECK_PAIRS, ROOT, original
from check_local_geometry import rename
from check_slot_polynomial import GRID

MODULES = [
    "GaussianData", "ThresholdBlocks", "GridInputs", "BlockMotion", "SpectralRank",
    "SpectralTransport", "SpectralLaws", "SpectralGrid", "SingleTwist", "GridCancellation",
    "MotionResidues", "GridSampling", "BlockPairings", "BlockCancellation",
    "BlockIncidence", "BlockCells", "BlockMetric", "BlockShift", "BlockModel",
    "BlockTwist", "SignedCellSums", "BlockGaussian",
    "GaussianSample", "SampledBlocks", "SampledGrid", "AlignSamples", "RenamingTransport", "EmbeddedBlocks",
    "RenamingAction", "StepErrors", "SymbolMotion", "WordMotion", "FrameShears",
]

# P.M73559. The original d : w704127 packages the sampling data, block maps,
# and source geometry. Each row below checks the stated conclusion with
# explicit hypotheses from the adapted interfaces, including the extra
# conditions on the Gaussian model (a) and coordinate cancellations (h).
# This does not check that w704127 produces these hypotheses.
SHARED = {
    "w075803": "ResidueGeometry", "w745122": "ResidueFamily", "w630197": "PrimeModel",
    "w131897": "Sample", "w369767": "UniformSample", "w807418": "down",
    "v663616": "first", "v598741": "second", "w340883": "pairSum", "v957874": "weightedSum",
}
DEFS = {"w436391": "twistResidues", "w304597": "pairedWeights", "w616670": "twistedFiltration"}
CLAIMS = [
    (134, 134, "w303764", "d.uniform_twist z"),
    (162, 162, "w622778", "d.twist_first z β"),
    (167, 167, "w544277", "d.twist_second z β"),
    (171, 172, "w657668", "d.twist_add z s t s' t'"),
    (179, 180, "w012684", "d.twist_smul z c s t"),
    (187, 190, "w414950", "a.twist_induction z zero add left right s t"),
    (211, 212, "w043260", "h.cancels_off β w z hs"),
    (228, 229, "w928108", "h.distinct ne w w'"),
    (260, 261, "w544667", "h.cancels_sum β w hF"),
    (274, 274, "w855168", "(a.Y_eq 0 s t c).symm.trans (a.model.zero_eq_cell s t c)"),
    (309, 309, "v062926", "a.twist_fixed z hst"),
]


def grid_examples(directory):
    def part(start, end):
        return original(directory, "P.M73559", (start, end)).strip().replace("W.M.F", "W.M.UnitFiltration")

    yield "section"
    yield rename(part(18, 27), SHARED, "P.M73559")
    yield "variable (d : BlockImages ζ κ j E) (a : d.ModelInputs) (h : a.CoordinateCancellation)"
    # Re-elaborate the private singleton lemma. The linearity component
    # of the source hypothesis d.ex.zeta is a direct field of BlockImages.
    single = part(149, 151) + """
  let i : Unit ↪ σ × Bool := ⟨fun _ => (β, b), fun _ _ _ => rfl⟩
  refine (d.linear.sub _ i (pairedWeights n j s t) (d.uniform_twist z) ?_).trans (congrArg _ (funext fun q => ?_))
  · intro q hq
    have ne : q.1 ≠ (β, b) := fun e' => hq ⟨(), e'.symm⟩
    simp only [pairedWeights, e, ite_eq_right ne, ite_self]
  · change pairedWeights n j s t ((β, b), q.2) = _
    rw [pairedWeights, e, ite_eq_left rfl]
    simp [Pi.single_apply, Prod.ext_iff, Fin.ext_iff]
"""
    yield rename(single, SHARED | DEFS, "P.M73559")
    for start, end, name, application in CLAIMS:
        text = part(start, end)
        header, marker, _ = text.partition(" :=")
        if not marker or not re.match(rf"^(private )?theorem {name} ", header):
            raise ValueError(f"Expected {name} at P.M73559:{start}")
        statement = header.split(name, 1)[1].replace("d.C.", "a.model.C.")
        statement = statement.replace("(h : β ≠ β')", "(ne : β ≠ β')").replace("(h : s ≤ t)", "(hst : s ≤ t)")
        statement = statement.replace("(d.v663616 β w).w746031", "cancelsAlong (d.first β w)")
        statement = statement.replace("(d.v663616 β w).w911999", "cancelsAt (d.first β w)")
        # The original proofs also use d in clauses whose types do not mention it.
        deps = "a" if application.startswith("(") else application[0]
        yield "include " + deps + " in\nexample" + rename(statement, SHARED | DEFS, "P.M73559") + " := " + application
    for line, field, proof in [
        (58, "w562258", "a.first_cell"), (59, "w131698", "h.first_down"),
        (60, "w361322", "a.second_cell"), (61, "w740434", "h.second_down"),
    ]:
        label, typ = part(line, line).split(" : ", 1)
        if label != field:
            raise ValueError(f"Expected {field} at P.M73559:{line}")
        yield "include " + proof[0] + " in\nexample : " + rename(typ.replace("∀ β a,", "∀ β r,").replace("a ≤", "r ≤").replace(".step a", ".step r").replace("C.cell", "a.model.C.cell"), SHARED, "P.M73559") + " := " + proof
    yield "end"


# The line, hyperplane and cross-block calculations use only selected
# projections of P.M30832. Both disjuncts of P.M73559:97–98 are checked.
BLOCK = {
    "w943200": "BlockSubmodule", "v663444": "basisVector",
    "w530770": "RationalAbcReading.Lifts.MetricCone.coneInner",
}
BLOCK_DEFS = {
    "w415338": "BlockSubmodule.ContainsTail", "w480725": "BlockSubmodule.Admissible",
    "w339841": "BlockSubmodule.logIndex",
}


def block_examples(directory):
    yield "section\nvariable {p m : ℕ}"
    yield rename(original(directory, "P.M30832", (18, 22)), BLOCK, "P.M30832")
    yield "end\nsection"
    yield rename(original(directory, "P.M73559", (18, 19)), SHARED, "P.M73559")
    yield "variable (d : BlockImages ζ κ j E) (H : d.PairingLaws)"
    names = BLOCK | BLOCK_DEFS
    for i, (label, field) in enumerate([
        ("top", "top"), ("mod", "modular"), ("w361286", "finite"),
        ("w107468", "mixed"), ("w871252", "tails"),
    ], 66):
        key, typ = original(directory, "P.M30832", (i, i)).strip().split(" : ", 1)
        if key != label:
            raise ValueError(f"Expected {label} at P.M30832:{i}")
        typ = typ.replace("ζ ", "d.assign β ").replace("p m,", "p (j β),")
        yield f"include H in\nexample (β : σ) : {rename(typ, names, 'P.M30832')} := H.{field} β"
    cross = original(directory, "P.M30832", (98, 99)).split("w775305 : ", 1)[1]
    for i, var in [("β", "N"), ("β'", "N'")]:
        expr = f"w322504.w842033 (φ {i}) (w553964 {i} Unit) ((X {i}).ζ {var})"
        cross = cross.replace(expr, f"d.ambient {i} {var}")
    yield "include H in\nexample : " + rename(cross.strip(), names, "P.M30832") + " := H.cross"
    for start, end, name, proof in [
        (66, 67, "w150964", "d.first_span β w"),
        (70, 70, "w695135", "by simpa using d.first_span β 0"),
        (72, 72, "w434737", "H.first_down β w"),
        (73, 73, "w465397", "d.second_line β"),
        (76, 76, "w525890", "H.second_down β"),
        (91, 92, "w220507", "H.other ne w hN"),
        (97, 98, "w220565", "H.incidence β w hN e"),
    ]:
        typ = original(directory, "P.M73559", (start, end)).split("private theorem " + name, 1)[1].split(" :=", 1)[0]
        typ = typ.replace("d.Z", "d.ambient").replace("hyp 1 ", "BlockSubmodule.hyperplane p (j β) ")
        typ = typ.replace("(d.v663616 β w).w746031", "cancelsAlong (d.first β w)")
        prefix = "include H in\n" if proof.startswith("H.") else ""
        yield prefix + "example" + rename(typ, names | SHARED, "P.M73559") + " := " + proof
    # Keep the original record separate and prove both conversions.
    raw = original(directory, "P.M73559", (57, 62))
    raw = raw.replace("(d.v663616 β 0).w911999", "cancelsAt (d.first β 0)")
    raw = raw.replace("(d.v598741 β).w911999", "cancelsAt (d.second β)")
    raw = raw.replace("C.w911999", "C.RespectsCells")
    yield rename(raw, SHARED | {"w420018": "MeasureLattice", "v080436": "PairSample"}, "P.M73559")
    yield """
example (C : MeasureLattice (PairSample σ) (W.M.Sub Unit)) : w195637 d C ↔ d.SignedCells C :=
  ⟨fun s => ⟨s.w562258, s.w131698, s.w361322, s.w740434, s.w990904⟩,
   fun s => ⟨s.first_up, s.first_down, s.second_up, s.second_down, s.split⟩⟩
"""
    typ = original(directory, "P.M73559", (118, 118)).split("w957648 : ", 1)[1].split(" :=", 1)[0]
    yield "include H in\nexample : " + typ.replace("d.w195637", "w195637 d") + """ := by
  have s := H.signedCells_joint
  exact ⟨H.jointCells, s.first_up, s.first_down, s.second_up, s.second_down, s.split⟩"""
    yield "end"


def shift_examples(directory):
    # P.M30832:32 specializes to the identity frame, where P.M60767:21
    # reduces to the basis vector from P.M60767:20.
    vector = original(directory, "P.M60767", (17, 17))
    basis = original(directory, "P.M60767", (20, 20)).replace("w617383", "BlockVector")
    yield "section\nvariable {p j : ℕ}\n" + vector + basis + "end"
    # Also check the actual identity frame, keeping the archived
    # linear group and its action on basis vectors.
    yield "namespace Frames"
    yield original(directory, "P.M07926", (149, 156))
    yield "variable {p j m : ℕ}"
    yield original(directory, "P.M60767", (18, 18), (21, 21))
    yield original(directory, "P.M30832", (16, 16), (32, 32)).replace("w080701.v099498", "v099498")
    yield "example (l : ℕ) : hyp (p := p) (m := m) 1 l = BlockSubmodule.hyperplane p m l := rfl"
    yield "end Frames"
    yield "section\nvariable {p m : ℕ}"
    hyp = original(directory, "P.M30832", (32, 32))
    hyp = hyp.replace("hyp (g : w234091 p m)", "identityHyperplane (p m : ℕ)")
    yield hyp.replace("w080701.v099498 g", "basisVector").replace("w943200", "BlockSubmodule")
    yield "end\nsection"
    yield rename(original(directory, "P.M73559", (18, 19)), SHARED, "P.M73559")
    yield "variable (d : BlockImages ζ κ j E) (H : d.PairingLaws)"
    yield "variable (mass : W.M.totalValue = 1) (pos : 0 < κ)"
    names = SHARED | BLOCK | {"v642264": "levelSpan", "w044751": "BlockShift.shiftSpace"}
    shift = original(directory, "P.M16955", (104, 104))
    shift = shift.replace("W.M.F", "W.M.UnitFiltration").replace("(d.b.X β).ζ", "d.assign β")
    shift = shift.replace("w169362 (d.b.w553964 β)", "d.intoAmbient β")
    yield rename(shift, names, "P.M16955")
    yield "variable (C : MeasureLattice (PairSample σ) (W.M.Sub Unit)) (cells : d.SignedCells C)"
    for line, key, proof in [
        (105, "w447454", "H.shift_eq mass pos β"),
        (107, "w222759", "H.shift_sum mass pos β"),
        (121, "w572741", "H.shift_split mass pos cells β a"),
    ]:
        typ = original(directory, "P.M16955", (line, line)).split("theorem " + key, 1)[1].split(" :=", 1)[0]
        typ = typ.replace("w169362 (d.b.w553964 β) ((d.b.X β).ζ (w044751 p (j β)))", "d.ambient β (w044751 p (j β))")
        typ = typ.replace("d.C.w911999", "C.RespectsCells").replace("d.v402590", "d.blockShift")
        deps = "H mass pos cells" if line == 121 else "H mass pos"
        yield f"include {deps} in\nexample" + rename(typ, names, "P.M16955") + " := " + proof
    yield "end"


def distribution_examples(directory):
    # Replay the claims used by the seven fields of GaussianModel
    # after specialization to SignedCells. Only law, move and meet
    # come from the extra DistributionInputs hypothesis.
    yield "section\nopen MeasureTheory"
    yield rename(original(directory, "P.M73559", (18, 19)), SHARED, "P.M73559")
    yield """variable (d : BlockImages ζ κ j E) (H : d.PairingLaws)
  (C : MeasureLattice (PairSample σ) (W.M.Sub Unit)) (cells : d.SignedCells C)
  (inputs : d.DistributionInputs C)"""
    names = SHARED | DEFS | {
        "w733344": "gaussianPairs", "v080436": "PairSample", "w499190": "levelFiltration",
        "w553964": "ValuedSpace.subspaceLength", "w207321": "GaussianModel",
    }
    for module, start, end, label, deps, proof in [
        ("P.M73559", 232, 234, "w772661", "cells", """by
  choose f hf using cells.first_rep
  choose g hg using cells.second_rep
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩"""),
        ("P.M73559", 260, 261, "w544667", "H cells", "H.sum_event cells β w hF"),
        ("P.M73559", 274, 274, "w855168", "cells", "cells.zero_eq_cell s t c"),
        ("P.M73559", 309, 309, "v062926", "H", "H.twist_fixed z h"),
        ("P.M73559", 317, 318, "move", "inputs", "inputs.move z"),
        ("P.M16955", 93, 93, "v008408", "inputs", "inputs.law"),
        ("P.M16955", 98, 101, "w402734", "H cells", "H.shifted_split cells β c F hF"),
        ("P.M16955", 188, 191, "v551651", "inputs", "inputs.meet β A a a' s hA hs h"),
    ]:
        typ = original(directory, module, (start, end)).split("theorem " + label, 1)[1].split(" :=", 1)[0]
        typ = typ.replace("d.C.", "C.").replace("(d.v663616 β w).w911999", "cancelsAt (d.first β w)")
        yield f"include {deps} in\nexample" + rename(typ, names, module) + " := " + proof
    model = original(directory, "P.M16955", (215, 223))
    for lhs, rhs in [
        ("d.C", "C"), ("d.v008408", "inputs.law"), ("d.w855168", "cells.zero_eq_cell"),
        ("d.v062926", "H.twist_fixed"), ("d.move", "inputs.move"), ("d.w402734", "H.shifted_split cells"),
        ("d.v551651", "inputs.meet"), ("W.M.F", "W.M.UnitFiltration"), ("w536150", "zero_eq_cell"),
        ("w402734", "shifted_step_split_sum_cell"),
    ]:
        model = model.replace(lhs, rhs)
    yield rename(model, names, "P.M16955")
    yield "example : w281695 d H C cells inputs = H.gaussianModel cells inputs := rfl"
    yield "end"


def sample_examples(directory):
    # Reintroduce the subtype of finite renamings from P.M85227:42–43.
    # Only its carrier is used here. The inverse is the one in P.M27058.
    yield """namespace Matching
open RationalAbcReading.Preliminary.ResidueSampling.Coordinates
variable {Γ : Type}
abbrev w328301 := {g : Equiv.Perm Outcome // ∃ I, Renaming g I}"""
    names = {"w131897": "Outcome", "v642603": "Index", "v780494": "RationalAbcReading.Preliminary.ResidueSampling.Coordinates.probability"}
    defs = original(directory, "P.M27058", (27, 27), (37, 37))
    yield rename(defs, names, "P.M27058")
    typ = original(directory, "P.M12605", (14, 15)).split(" :=", 1)[0].replace("theorem conj", "example")
    yield rename(typ, names, "P.M12605") + """ := by
  obtain ⟨g, hg, eq⟩ := align_equal_law h h' hl
  exact ⟨⟨g, I, hg⟩, hg, eq⟩"""
    yield """example [Fintype Γ] {Z Z' : Outcome → Γ} (h : Uniform Z) (h' : Uniform Z') :
    ∃ g : w328301, w205776 g Z = Z' := by
  obtain ⟨g, I, hg, eq⟩ := align_uniform h h'
  exact ⟨⟨g, I, hg⟩, eq⟩
end Matching"""
    yield "section"
    yield rename(original(directory, "P.M73559", (18, 19)), SHARED, "P.M73559")
    yield "variable (d : BlockImages ζ κ j E) (action : RespectsRenamings ζ)"
    names = SHARED | DEFS | {"w553964": "ValuedSpace.subspaceLength"}
    typ = original(directory, "P.M73559", (317, 318)).split(" :=", 1)[0].replace("theorem move", "example")
    yield "include d action in\n" + rename(typ, names, "P.M73559") + " := move_of_renaming action d z"
    # The adapter uses the same cell lattice and the same law and bound.
    yield """variable (s : SampledBlocks ζ κ j E)
example : s.gaussianModel = s.laws.gaussianModel s.cells s.distributionInputs := rfl
example : s.gaussianModel.Y = fun z u v => (twistedFiltration ζ j E z u v).step := rfl
end"""


def action_examples(directory):
    # Reconstruct the renaming laws on the concrete alphabet, then take
    # the single equivariance field and the filtration action on W.M.
    yield """namespace Matching
open RationalAbcReading.Preliminary.ResidueSampling.Coordinates
example : (↥finiteRenamings) = w328301 := rfl"""
    for start, end, theorem, method in [(23, 24, "mul", "hg.mul hh"), (26, 26, "v308409", "hg.inv")]:
        law = original(directory, "P.M85227", (start, end)).split(" :=", 1)[0].strip()
        yield law.replace("theorem Renaming." + theorem, "example").replace("v257026 N", "Outcome").replace(
            "Finset N", "Finset Index") + " := " + method
    yield rename(original(directory, "P.M73559", (18, 18)), SHARED, "P.M73559")
    field = original(directory, "P.M46990", (46, 47)).split("w163620 : ", 1)[1]
    field = rename(field.strip().replace("g • ζ E a", "A.act g (ζ E a)"), SHARED | {"w354531": "finiteRenamings"}, "P.M46990")
    yield f"""example (A : ValuedSpace.LengthAction finiteRenamings W.M)
    (law : {field}) : RespectsRenamings ζ :=
  respectsRenamings_of_equivariance A law
end Matching"""


def embedded_examples(directory):
    # P.M39365:302,315 define the integer cells and the projector by
    # evaluating their indicators. Check the actual floor convention.
    yield "section"
    yield original(directory, "P.M39365", (302, 302)).replace("_root_.w357961.w560388.", "")
    yield "variable {K : Type} [Field K] {M : ValuedSpace.{0} K}"
    cut = original(directory, "P.M39365", (315, 315))
    cut = cut.replace("def v780494", "def v780494 (n : OppositePair M)")
    yield cut.replace("v879065 M", "M.toSubmoduleModel.endomorphismAlgebra").replace("v688623", "spectralEval")
    yield "example (n : OppositePair M) (p D : ℕ) : v780494 n p D = (spectralCalculus M).cut n p D := rfl"
    yield "end"
    yield "section\nopen ValuedSpace"
    yield rename(original(directory, "P.M73559", (18, 19)), SHARED, "P.M73559")
    # P.M30832:95 has a richer block object at each index. Use the
    # assignment and block laws, plus the two estimates derived below
    # the original block interface in P.M90351.
    record = original(directory, "P.M30832", (93, 104))
    record = record.replace("  X : ∀ β, w248723 (j β) (Ω β) κ",
                            """  assign : ∀ β, BlockSubmodule p (j β) → (Ω β).UnitFiltration
  laws : ∀ β, BlockLaws (j β) κ (assign β)
  motion : ∀ β, (laws β).MotionBounds""")
    for index in ("β", "β'"):
        record = record.replace(f"(X {index}).ζ", f"assign {index}")
    names = SHARED | {
        "w322504": "ValuedSpace", "w702044": "PrimeFieldClosure", "tov747052": "toSubmoduleModel",
        "w289513": "PreservesLength", "w480725": "BlockSubmodule.Admissible", "w530770": "RationalAbcReading.Lifts.MetricCone.coneInner",
        "w842033": "mapUnitFiltration", "v642264": "levelSpan", "v663444": "basisVector", "v040221": "residueAt",
    }
    yield rename(record, names, "P.M30832")
    yield """example (d : v741353 ζ κ j E) : EmbeddedBlocks ζ κ j E :=
  ⟨d.Ω, d.assign, d.laws, d.motion, d.φ, d.w553964, d.w775305, d.w166783, d.w919275⟩
example (d : EmbeddedBlocks ζ κ j E) : v741353 ζ κ j E :=
  ⟨d.Ω, d.assign, d.laws, d.motion, d.φ, d.length, d.cross, d.first_image, d.second_image⟩
end"""
    yield """section
variable {p m : ℕ} [Fact p.Prime] {κ : ℝ} {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
  {Z : BlockSubmodule p m → Ω.UnitFiltration} (X : BlockLaws m κ Z)"""
    # Keep the original two-sided comparison and operator action in
    # the archive statements. The lifted action is the spectral one.
    def claim(start, end):
        text = original(directory, "P.M90351", (start, end))
        text = text.split("w249114", 1)[1].split(" := by", 1)[0]
        text = "w249114" + text
        text = text.replace("w472139", "(spectralCharacters Ω).slotAction")
        return rename(text.strip(), {"w702044": "PrimeFieldClosure", "w284285": "twistedPair",
                                     "w249114": "UniformStepError", "w287216": "unitAction"}, "P.M90351")

    yield f"""example : X.MotionBounds ↔ ∀ _ : p ≠ 2, ({claim(146, 148)}) ∧ ({claim(168, 168)}) := by
  constructor
  · intro est hp
    constructor
    · obtain ⟨c, hc⟩ := est.defect hp
      exact ⟨c, hc.mono fun D h q => stepError_unitAction_iff.mpr (h q)⟩
    · obtain ⟨c, hc⟩ := (X.motion est).point hp
      exact ⟨c, hc.mono fun D h z => stepError_unitAction_iff.mpr (h z)⟩
  · intro h
    constructor
    · intro hp
      obtain ⟨c, hc⟩ := (h hp).1
      exact ⟨c, hc.mono fun D h q => stepError_unitAction_iff.mp (h q)⟩
    · intro hp z
      obtain ⟨c, hc⟩ := (h hp).2
      exact ⟨c, hc.mono fun D h => stepError_unitAction_iff.mp (h z)⟩"""
    yield f"""example (est : X.MotionBounds) (hp : p ≠ 2) (r : ℤ) : {claim(160, 161)} := by
  obtain ⟨c, hc⟩ := est.integer hp r
  exact ⟨c, hc.mono fun D h _ => stepError_unitAction_iff.mpr h⟩"""
    # The three adapters are conditional. Compose them with the same
    # action and the two index sets used in P.M90351:128–166.
    yield """example (A : BlockLaws.FrameAction Z)
    (perm : (BlockLaws.FrameAction.toBlockShears X A).PermutationLaw
      (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p)))
    (prod : (BlockLaws.FrameAction.toBlockShears X A).ProductLaw
      (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p)))
    (permUnit : (BlockLaws.FrameAction.toBlockShears X A).PermutationLaw Unit)
    (prodUnit : (BlockLaws.FrameAction.toBlockShears X A).ProductLaw Unit) :
    SlotTransport.BlockMotion (spectralCharacters Ω) m :=
  X.motion ((BlockLaws.FrameAction.toBlockShears X A).motionBounds perm prod permUnit prodUnit)"""
    yield "end"


def comparisons(directory):
    modules = ["RationalAbc.LocalEstimate." + mod for mod in MODULES]
    pairs = DEFS | BLOCK_DEFS | {"w617383": "BlockVector", "v663444": "basisVector",
                    "identityHyperplane": "BlockSubmodule.hyperplane", "v402590": "BlockImages.blockShift",
                    "w600712": "BlockImages.twist_single",
                    "w837866": "SlotTransport.intCast_coeff_eq_of_residue_eq"}
    names = ",\n    ".join(f"(`{GRID}.GridReplay.{a}, `{GRID}.{b})" for a, b in pairs.items())
    # The coefficient calculation uses no block data.
    coeff = original(directory, "P.M90351", (30, 36)).replace("w702044", "PrimeFieldClosure")
    return "\n\n".join([
        "\n".join("import " + mod for mod in modules), "import Lean", module_audit(modules),
        "noncomputable section\nopen scoped NNReal RationalAbcReading.Lifts.MetricCone",
        "namespace " + GRID + ".GridReplay\nopen Sampling Filter",
        *grid_examples(directory), *block_examples(directory), *shift_examples(directory), *distribution_examples(directory),
        *sample_examples(directory), *embedded_examples(directory), *action_examples(directory),
        "variable {p : ℕ} [Fact p.Prime]", coeff, "end " + GRID + ".GridReplay\nend",
        CHECK_PAIRS.replace("PAIRS", names),
    ])


def module_audit(modules):
    return """
/- Audit each constant from the imported implementation modules. Source
   comparisons are separate. Inspecting module data includes private names,
   generated declarations and instances outside the reading namespace. -/
open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let expected : Array Name := #[GRID_MODULES]
  let importedNames := env.header.moduleNames
  let mut modules := 0
  let mut total := 0
  for i in [:env.header.moduleData.size] do
    let modName := importedNames[i]!
    if expected.contains modName then
      let names := env.header.moduleData[i]!.constNames
      if names.isEmpty then
        throwError "No constants found in {modName}"
      for decl in names do
        let _ ← getConstInfo decl
        let axioms ← collectAxioms decl
        let unexpected := axioms.filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{modName} declaration {decl} depends on unexpected axioms {unexpected}"
      modules := modules + 1
      total := total + names.size
      logInfo m!"{modName} passed the axiom audit for {names.size} constants"
  unless modules == expected.size do
    throwError "Found only {modules} of {expected.size} implementation modules"
  logInfo m!"Audited {total} constants from {modules} grid support modules"
""".replace("GRID_MODULES", ", ".join("`" + mod for mod in modules))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing Arithmetic parts 10 and 11")
    args = parser.parse_args()
    code = comparisons(args.directory)
    targets = ["RationalAbc.LocalEstimate." + mod for mod in MODULES]
    subprocess.run(["lake", "build", *targets], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8", cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
