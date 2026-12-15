/- Reading edition
Proves an explicit index bound for derived subalgebras of special Lie subalgebras, with
constant depending on the square of the number of tensor coordinates, from metric, linear
algebra, and polynomial perturbation inputs.
-/

import P.Siegel.D.DerivedSubalgebraLatticeIndexBound
import P.AdditionalResults.T.TowerBoundsForReciprocalsAndTheta
import P.Siegel.P.PolynomialLatticeIndexBound

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix LatticeIndexProof
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem derived_subalgebra_index_bound (h1 : coefficientNorm2) (h3 : hCoordBounds) (h5 : SpecialLieStructure) : DerivedSubalgebraIndexBound := by
  intro g R₀ hR hκ
  refine ⟨(8 * Fintype.card (SymplecticIndex g × SymplecticIndex g) + 4) * Fintype.card (SymplecticIndex g × SymplecticIndex g), GrowthBounds.cross_layer_cons_zero hR (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound), ?_⟩
  clear hκ hR
  intro 𝔥 𝔫 τ N hSubalgebra hNe hle hBlockCompatibility hTauCond hN
  obtain ⟨hcc, -, hQ, hDetAux, -⟩ := (h1 g).1 τ hSubalgebra.1
  obtain ⟨P, hP⟩ := exists_transpose_mul_eq_of_posDef _ hQ
  have hDetPUnit : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at hDetAux
    exact IsUnit.of_mul_eq_one_right _ hDetAux
  obtain ⟨st, b, I, hst⟩ := exists_positiveInvolution_of_invertible P P⁻¹ (Matrix.mul_nonsing_inv P hDetPUnit) (Matrix.nonsing_inv_mul P hDetPUnit)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, TorsionMatrixCompatibility 𝔩 τ → ∀ x ∈ project2 𝔩, st x ∈ project2 𝔩 := by
    intro 𝔩 hLieCond x hx
    have hTransposeMulJ : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (realSpan_isInfSymplectic hLieCond.2.1 x hx)
    have e : extendModuli τ * st x = extendModuli τ * (hcLe2 τ * x * hcLe2 τ) := by
      rw [hst, extendModuli, Matrix.mul_neg, ← Matrix.mul_assoc, hTransposeMulJ, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (hcLe2 τ) x, Matrix.mul_assoc _ (hcLe2 τ), ← Matrix.mul_assoc (hcLe2 τ) (hcLe2 τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ hLieCond).1 x hx
  obtain ⟨-, -, -, hWitness, -, hpr⟩ := h5 g 𝔥 τ hSubalgebra
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, hBaseSpec⟩ := h5 g 𝔫 τ hNe
  obtain ⟨v, hWitness⟩ := (hWitness N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, hVectorCond, -⟩ := hpr N v hWitness
  obtain ⟨p1, p2, hBaseVectorCond, -⟩ := hBaseSpec N₀ v₀ hv₀
  have he : IsScaledProjection (project2 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, hVectorCond⟩
  have hp₀ : IsScaledProjection (project2 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, hBaseVectorCond⟩
  have hCastNZeroNeZero : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : IsScaledProjection (project2 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [tensorMatrixAction_smul]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [tensorMatrixAction_smul, hp₀.id x hx, smul_smul, inv_mul_cancel₀ hCastNZeroNeZero]
    · rw [tensorMatrixAction_smul, tensorMatrixAction_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, hDenBound, hB⟩ := I.den hN.1 he hp (hstab 𝔥 hSubalgebra) (hstab 𝔫 hNe)
    (realSpan_le _ fun A hA => to_real_mem_realSpan (hle hA)) (commutator_mem_of_le_normalizer hBlockCompatibility) (trace_orth_of_perfect hTauCond)
  refine ⟨D, hDenBound.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, hBAction⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [toR_intCast]), fun Y hY => ?_⟩
  have h := hBAction _ (to_real_mem_realSpan hY)
  rw [← toR_intCast, ← toR_intCast, ← Rat.cast_natCast, ← toR_smul, ← toR_sub3, ← toR_mul7, trace_to_real2] at h
  exact_mod_cast h

end Siegel2
