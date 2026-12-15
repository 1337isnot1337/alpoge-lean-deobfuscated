/- Reading edition
Shows Legendre curves commute with base change from algebraic numbers and proves cyclic
isogenous lattices of algebraic Legendre parameters have algebraic invariants g2 and g3.
-/

import Mathlib
import P.AdditionalResults.I.IsogenyCoefficientConjugation
import P.AdditionalResults.H.HeckeRelationGaloisEquivariance
import P.AdditionalResults.L.LegendreTorsionCoordinateAlgebraicity
import P.AdditionalResults.L.LatticeQuotientIsogenyFormulas
import P.AdditionalResults.S.SubgroupBaseChangeAndSplittingDegree
import P.AdditionalResults.L.LegendrePointFieldEmbedding

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G.ZeroEstimate

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem cellSide_map (relativeMass : algebraicClosure ℚ ℂ) :
    (CyclicIsogenyBounds.legendreCurveAt relativeMass).map (algebraMap (algebraicClosure ℚ ℂ) ℂ) =
      CyclicIsogenyBounds.legendreCurveAt (algebraMap (algebraicClosure ℚ ℂ) ℂ relativeMass) := by
  ext <;> simp [CyclicIsogenyBounds.legendreCurveAt, CyclicIsogenyBounds.legendreA2Coeff]

theorem isogenous_coeffs_algebraic : ModularUnlikelyIntersections.G.IsogenousCoefficientsAlgebraic := by
  intro l L hl hc w N hN hw L' hL'
  obtain ⟨relativeMass, rfl⟩ : ∃ relativeMass : algebraicClosure ℚ ℂ, algebraMap (algebraicClosure ℚ ℂ) ℂ relativeMass = l :=
    ⟨⟨l, mem_algebraicClosure_iff.2 hl⟩, rfl⟩
  set ι := algebraMap (algebraicClosure ℚ ℂ) ℂ with iota3
  obtain ⟨m, hmInj, hmProp⟩ := CyclicIsogenyBounds.C.exists_injective_legendre_point_map (algebraicClosure ℚ ℂ) ℂ ι relativeMass
  have hfin := uniformized_point_finite_order (ι relativeMass) L hc w N hN hw
  have hTNeZero5 : ∃ ten_pow_eight_le_T : (CyclicIsogenyBounds.legendreCurveAt relativeMass).toAffine.Point, m ten_pow_eight_le_T = uniformizedPoint L (ι relativeMass) w := by
    cases hT : uniformizedPoint L (ι relativeMass) w with
    | zero => exact ⟨0, map_zero m⟩
    | some x y h =>
      have hOrderNeZero : addOrderOf (Point.some x y h : (CyclicIsogenyBounds.legendreCurveAt (ι relativeMass)).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := CyclicIsogenyBounds.PeriodMethod.legendre_torsion_coords_algebraic (ι relativeMass) hl x y h hOrderNeZero
      obtain ⟨x0, rfl⟩ : ∃ x0 : algebraicClosure ℚ ℂ, ι x0 = x :=
        ⟨⟨x, mem_algebraicClosure_iff.2 hx⟩, rfl⟩
      obtain ⟨xAlg, rfl⟩ : ∃ xAlg : algebraicClosure ℚ ℂ, ι xAlg = y :=
        ⟨⟨y, mem_algebraicClosure_iff.2 hy⟩, rfl⟩
      have h0 : (CyclicIsogenyBounds.legendreCurveAt relativeMass).toAffine.Nonsingular x0 xAlg := by
        refine (WeierstrassCurve.Affine.map_nonsingular (CyclicIsogenyBounds.legendreCurveAt relativeMass).toAffine ι.injective x0 xAlg).1 ?_
        convert h using 2
        exact cellSide_map relativeMass
      obtain ⟨h', e⟩ := hmProp x0 xAlg h0
      exact ⟨_, e⟩
  obtain ⟨ten_pow_eight_le_T, hTNeZero5⟩ := hTNeZero5
  have hFinOrder : IsOfFinAddOrder ten_pow_eight_le_T := by
    rw [← addOrderOf_pos_iff, ← addOrderOf_injective m hmInj, hTNeZero5, addOrderOf_pos_iff]
    exact hfin
  have : Finite (AddSubgroup.zmultiples ten_pow_eight_le_T) := hFinOrder.finite_zmultiples
  have hFProp := (CyclicIsogenyBounds.F.extended_subgroup_map_compatibility (algebraicClosure ℚ ℂ) ℂ ι relativeMass m hmProp
    (AddSubgroup.zmultiples ten_pow_eight_le_T)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, hTNeZero5] at hFProp
  have hLatticeLe : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := CyclicIsogenyBounds.PeriodMethod.overlattice_cubic_eq_quotient (ι relativeMass) L L' hc hLatticeLe
  rw [kernel_eq_zmultiples (ι relativeMass) L L' hc w hL'] at h1
  have hMapEq : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L' (CyclicIsogenyBounds.legendreA2Coeff (ι relativeMass)) = (CyclicIsogenyBounds.g relativeMass (AddSubgroup.zmultiples ten_pow_eight_le_T)).map ι := by
    rw [h1]
    convert hFProp using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) hMapEq
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) hMapEq
  simp only [coeff_map, (shifted_cubic_coeffs L' _).1, (shifted_cubic_coeffs L' _).2] at c1 c0
  have ha : CyclicIsogenyBounds.legendreA2Coeff (ι relativeMass) = ι (CyclicIsogenyBounds.legendreA2Coeff relativeMass) := by simp [CyclicIsogenyBounds.legendreA2Coeff]
  rw [ha] at c1 c0
  set firstCoeff := (CyclicIsogenyBounds.g relativeMass (AddSubgroup.zmultiples ten_pow_eight_le_T)).coeff 1
  set q0 := (CyclicIsogenyBounds.g relativeMass (AddSubgroup.zmultiples ten_pow_eight_le_T)).coeff 0
  have hg2 : L'.g₂ = ι (4 * (CyclicIsogenyBounds.legendreA2Coeff relativeMass ^ 2 / 3 - firstCoeff)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι (4 * (CyclicIsogenyBounds.legendreA2Coeff relativeMass ^ 3 / 27 - 4 * (CyclicIsogenyBounds.legendreA2Coeff relativeMass ^ 2 / 3 - firstCoeff) * CyclicIsogenyBounds.legendreA2Coeff relativeMass / 12 - q0)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c0 + (4 * ι (CyclicIsogenyBounds.legendreA2Coeff relativeMass) / 3) * c1
  have hK : ∀ q : algebraicClosure ℚ ℂ, IsAlgebraic ℚ (ι q) := fun q =>
    mem_algebraicClosure_iff.1 (by rw [iota3, IntermediateField.algebraMap_apply]; exact q.2)
  rw [hg2, hg3]
  exact ⟨hK _, hK _⟩

end

end ModularUnlikelyIntersections.G.ZeroEstimate

namespace ModularUnlikelyIntersections.G

theorem isogenous_coeffs_algebraic_holds : IsogenousCoefficientsAlgebraic := ZeroEstimate.isogenous_coeffs_algebraic

theorem isogeny_field_inputs_hold : hOneLe11 := ⟨isogeny_coefficients_conjugate_holds, hecke_relation_galois_equivariant, isogenous_coeffs_algebraic_holds⟩

end ModularUnlikelyIntersections.G
