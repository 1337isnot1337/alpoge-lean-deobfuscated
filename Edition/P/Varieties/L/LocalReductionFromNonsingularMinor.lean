/- Reading edition
Combines an integral span characterisation with uniform nonsingular minors to prove that
local good-model conditions imply the local integrality condition for forms, with an
explicit computable constant.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly

set_option autoImplicit false

noncomputable section

open MvPolynomial IsLocalRing

namespace ProjectiveVarieties2.E

theorem local_model_implies_integrality : DirectionsIncluded → ArithmeticToolkit → IntegralSpanCharacterization → TransversalityMatrixInvertible → GoodModelImpliesReduction := by
  rintro hFirstHyp - hSecondHyp ⟨c, cc, st⟩
  refine ⟨c, cc, fun σ s N n d a b L _ _ F l a0 hInterp => ⟨(st σ).1, fun O hLevelCoord ⟨pr, hPeriodModel⟩ => ?_⟩⟩
  have hq := (st σ).2 s N n d a b
  generalize c σ = q at hq hLevelCoord
  obtain ⟨F₀, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := O.subtype) (x := F)).2 fun x hx => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 hx)
    exact ⟨⟨_, pr.1 α⟩, rfl⟩
  have e : (defectIdeal d (map O.subtype F₀)).comap (map O.subtype) = hom_isSaturated (gen (components3 d F₀)) := Ideal.ext fun f => by
    rw [hPeriodModel.cut, show {g | g ∈ (defectIdeal d (map O.subtype F₀)).comap (map O.subtype) ∧ g.IsHomogeneous d} =
      (Submodule.span O (Set.range (components3 d F₀)) : Set (Poly2 N O)) from Set.ext fun g => (hSecondHyp s N n d a b L O F₀ hInterp pr g).symm,
      show Ideal.span (Submodule.span O (Set.range (components3 d F₀)) : Set (Poly2 N O)) = gen (components3 d F₀) from
        Submodule.span_span_of_tower O (Poly2 N O) _]
    rfl
  rw [e] at hPeriodModel
  have un : ∀ y : O, O.valuation (y : L) = 1 → residue O y ≠ 0 := fun y h =>
    (residue_ne_zero_iff_isUnit y).2 ((O.valuation_eq_one_iff y).2 h)
  have mp := (hFirstHyp.linearSubst4 s N O F₀).2.2.2.2.2.1 _ (residue O)
  refine ⟨F₀, rfl, fun k _ φ x o => ?_, ?_⟩
  · obtain ⟨r, γ, hc⟩ := hPeriodModel.canonical
    obtain ⟨w, c, hWidthBound, hTwoDistLe, -⟩ := (((hFirstHyp.sat N O _).2.2.2.2.2.1 n a b r γ).1 hc).2 k φ x o.1 o.2
    exact ((((hFirstHyp.gen N O _ _).1 k φ x).2 o).2 n w ⟨hWidthBound, hTwoDistLe⟩).2.1
  · have e2 : hom_isSaturated ((hom_isSaturated (gen (components3 d F₀))).map (map (residue O))) = defectIdeal d (map (residue O) F₀) := by
      obtain ⟨t, -, ht⟩ := (hFirstHyp.components3 s N d).1
      rw [defectIdeal, show components3 d (map (residue O) F₀) = quarterMin (residue O) (components3 d F₀) from _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
        rw [ht, quarterMin, coeff_map, coeff_map, ht], ((hFirstHyp.gen N O _ _).2.2.2 _ (residue O)).1]
      exact le_antisymm (((hFirstHyp.sat N _ _).2.2.1 _ ((hFirstHyp.sat N O _).2.2.2.2.2.2 _ (residue O)).1).trans (hFirstHyp.sat N _ _).2.1.le)
        ((hFirstHyp.sat N _ _).2.2.1 _ (Ideal.map_mono (hFirstHyp.sat N O _).1))
    obtain ⟨I, hI⟩ := hq (ResidueField O) (map (residue O) F₀) (by omega)
      (map_natCast (residue O) q ▸ un q ((congrArg O.valuation (map_natCast O.subtype q)).trans hLevelCoord)) a0 hInterp.pos
      (mp.2.2.2.2 d ((support_map_of_injective F₀ O.subtype_injective).ge.trans hInterp.isMultihomogeneous_action)) (fun z => by
        obtain ⟨α, h⟩ := pr.2
        rw [coeff_map] at h
        refine un _ h ((coeff_map _ _ _).symm.trans ?_)
        rw [z]
        rfl)
      (e2 ▸ ((hFirstHyp.sat N O _).2.2.2.2.2.2 _ (residue O)).2.2.2.2 n d a b hPeriodModel)
    rw [mp.2.2.1] at hI
    exact ⟨I, (residue_ne_zero_iff_isUnit _).1 fun z => hI ((RingHom.map_det _ _).symm.trans z)⟩

end ProjectiveVarieties2.E
