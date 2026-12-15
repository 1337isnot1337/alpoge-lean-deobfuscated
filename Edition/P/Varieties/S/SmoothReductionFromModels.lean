/- Reading edition
Combines form laws, a stabilizer exponent property, and a characterization of integral
spans to show that a suitable model yields smooth reduction of a form, with a uniform
positive exponent q.
-/

import P.Varieties.E.EquationAndFormLawImplications

set_option autoImplicit false

noncomputable section

open MvPolynomial IsLocalRing

namespace ProjectiveVarieties2

theorem smooth_reduction_of_model : FormLaws → Stab → IntegralSpanCharacterization → ModelGivesSmoothReduction := by
  intro hBoundedSlope st hStepInput s N d
  obtain ⟨q, q0, hq⟩ := st s N d
  refine ⟨q, q0, fun n a b L _ _ O F a0 levelThetaCoord interp ⟨pr, hPeriodModel⟩ => ?_⟩
  obtain ⟨F₀, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := O.subtype) (x := F)).2 fun x hx => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 hx)
    exact ⟨⟨_, pr.1 α⟩, rfl⟩
  have e : (defectIdeal d (map O.subtype F₀)).comap (map O.subtype) = hom_isSaturated (gen (components3 d F₀)) := Ideal.ext fun f => by
    rw [hPeriodModel.cut, show {g | g ∈ (defectIdeal d (map O.subtype F₀)).comap (map O.subtype) ∧ g.IsHomogeneous d} =
      (Submodule.span O (Set.range (components3 d F₀)) : Set (Poly2 N O)) from Set.ext fun g => (hStepInput s N n d a b L O F₀ interp pr g).symm,
      show Ideal.span (Submodule.span O (Set.range (components3 d F₀)) : Set (Poly2 N O)) = gen (components3 d F₀) from
        Submodule.span_span_of_tower O (Poly2 N O) _]
    rfl
  rw [e] at hPeriodModel
  have un : ∀ y : O, O.valuation (y : L) = 1 → residue O y ≠ 0 := fun y h =>
    (residue_ne_zero_iff_isUnit y).2 ((O.valuation_eq_one_iff y).2 h)
  have mp := (hBoundedSlope.linearSubst4 s N O F₀).2.2.2.2.2.1 _ (residue O)
  refine ⟨F₀, rfl, fun k _ φ x o => ?_, ?_⟩
  · obtain ⟨r, γ, hc⟩ := hPeriodModel.canonical
    obtain ⟨w, c, hWidthBound, hTwoDistLe, -⟩ := (((hBoundedSlope.sat N O _).2.2.2.2.2.1 n a b r γ).1 hc).2 k φ x o.1 o.2
    exact ((((hBoundedSlope.gen N O _ _).1 k φ x).2 o).2 n w ⟨hWidthBound, hTwoDistLe⟩).2.1
  · have e2 : hom_isSaturated ((hom_isSaturated (gen (components3 d F₀))).map (map (residue O))) = defectIdeal d (map (residue O) F₀) := by
      obtain ⟨t, -, ht⟩ := (hBoundedSlope.components3 s N d).1
      rw [defectIdeal, show components3 d (map (residue O) F₀) = quarterMin (residue O) (components3 d F₀) from _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
        rw [ht, quarterMin, coeff_map, coeff_map, ht], ((hBoundedSlope.gen N O _ _).2.2.2 _ (residue O)).1]
      exact le_antisymm (((hBoundedSlope.sat N _ _).2.2.1 _ ((hBoundedSlope.sat N O _).2.2.2.2.2.2 _ (residue O)).1).trans (hBoundedSlope.sat N _ _).2.1.le)
        ((hBoundedSlope.sat N _ _).2.2.1 _ (Ideal.map_mono (hBoundedSlope.sat N O _).1))
    obtain ⟨I, hI⟩ := hq n a b (ResidueField O) (map (residue O) F₀)
      (map_natCast (residue O) q ▸ un q ((congrArg O.valuation (map_natCast O.subtype q)).trans levelThetaCoord)) a0 interp.pos
      (mp.2.2.2.2 d ((support_map_of_injective F₀ O.subtype_injective).ge.trans interp.isMultihomogeneous_action)) (fun z => by
        obtain ⟨α, h⟩ := pr.2
        rw [coeff_map] at h
        refine un _ h ((coeff_map _ _ _).symm.trans ?_)
        rw [z]
        rfl)
      (e2 ▸ ((hBoundedSlope.sat N O _).2.2.2.2.2.2 _ (residue O)).2.2.2.2 n d a b hPeriodModel)
    rw [mp.2.2.1] at hI
    exact ⟨I, (residue_ne_zero_iff_isUnit _).1 fun z => hI ((RingHom.map_det _ _).symm.trans z)⟩

end ProjectiveVarieties2
