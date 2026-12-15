/- Reading edition
Uses constant nonzero determinants of polynomial basis changes to establish basis
independence up to scaling and uniqueness of the monic Gram discriminant.
-/

import P.GeometricBounds.P.PolynomialFiberGramDeterminants

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : WeightedPlaneAndMonicCoefficients k d}

theorem IsPolyBasis.basis_change_det_eq_nonzero_const (hb : IsPolyBasis φ b) {h : Fin k → A} (hh : IsPolyBasis φ h) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') : ∃ c ≠ (0 : ℂ), M.det = C c := by
  obtain ⟨M', hM'⟩ := hh.exists_matrix_expansion b
  have h1 : M' * M = 1 := by
    ext1 a a'
    refine congrFun (hb.basis_coeffs_injective (q := (M' * M) a) (q' := (1 : Matrix (Fin k) (Fin k) ℂ[X]) a) ?_) a'
    have h2 : ∑ l, aeval φ ((1 : Matrix (Fin k) (Fin k) ℂ[X]) a l) * b l = b a := by
      simp [Matrix.one_apply, apply_ite (aeval φ)]
    rw [h2, hM' a]
    simp only [hM, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  obtain ⟨c, hc, e⟩ := Polynomial.isUnit_iff.1 (Matrix.isUnit_det_of_left_inverse h1)
  exact ⟨c, hc.ne_zero, e.symm⟩

theorem DetectsGeometricGoodReduction.traceGramDet_eq_const_mul_eval (hF : PlaneEquationFacts) (hA : HasGapCount A γ) (hk : 0 < k) (hφ : IsMonicPole k φ.1)
    (hf : IsMonicPole (k + 1) f.1) {D : ℂ[X]} (hD : DetectsGeometricGoodReduction k φ D) (hb : IsPolyBasis φ b) :
    ∃ c ≠ (0 : ℂ), ∀ T, (periodPoints2 φ T).ncard = k → traceGramDet φ b T = c * D.eval T := by
  obtain ⟨b₀, c, hb₀, hc, hDSpec16⟩ := hD
  obtain ⟨M, hM⟩ := hb₀.exists_matrix_expansion b
  obtain ⟨c', hc', hcEq⟩ := hb₀.basis_change_det_eq_nonzero_const hb hM
  obtain ⟨G, hG⟩ := hb₀.exists_gram_polynomial hk
  obtain rfl : G = C c * D := eq_of_cofinite_eval_eq <| by
    filter_upwards [hDSpec16, eventually_fiber_ncard_eq hF hA hk hφ hf] with T h₁ h₂
    rw [← hG T h₂, h₁, eval_C_mul]
  refine ⟨c' ^ 2 * c, mul_ne_zero (pow_ne_zero _ hc') hc, fun T hT => ?_⟩
  rw [gram_eq_det_sq_mul_of_basis_change (finite_of_ncard_ne_zero (by omega)) hM, hG T hT, hcEq, eval_C, eval_C_mul, mul_assoc]

theorem exists_unique_monic_discriminant (hF : PlaneEquationFacts) (hA : HasGapCount A γ) (hk : 0 < k) (hφ : IsMonicPole k φ.1)
    (hf : IsMonicPole (k + 1) f.1) : ∃! D : ℂ[X], D.Monic ∧ DetectsGeometricGoodReduction k φ D := by
  obtain ⟨b, hb⟩ := (hF A γ k φ f hA hk hφ hf).1
  have hDSpec16 := eventually_fiber_ncard_eq hF hA hk hφ hf
  refine existsUnique_of_exists_of_unique ?_ fun D D' ⟨hm, hD⟩ ⟨hm', hD'⟩ => ?_
  · obtain ⟨G, hG⟩ := hb.exists_gram_polynomial hk
    obtain ⟨T, hT⟩ := hDSpec16.exists
    have hGNe : G ≠ 0 := fun e => hb.fiber_gram_ne_zero hk hT (by rw [hG T hT, e, eval_zero])
    have hc := leadingCoeff_ne_zero.2 hGNe
    refine ⟨_, monic_mul_leadingCoeff_inv hGNe, b, G.leadingCoeff, hb, hc, hDSpec16.mono fun T hT => ?_⟩
    rw [hG T hT, eval_mul, eval_C, mul_left_comm, mul_inv_cancel₀ hc, mul_one]
  · obtain ⟨c, hc, h⟩ := hD.traceGramDet_eq_const_mul_eval hF hA hk hφ hf hb
    obtain ⟨c', -, h'⟩ := hD'.traceGramDet_eq_const_mul_eval hF hA hk hφ hf hb
    have e : C c * D = C c' * D' := eq_of_cofinite_eval_eq <| hDSpec16.mono fun T hT => by
      rw [eval_C_mul, eval_C_mul, ← h T hT, h' T hT]
    obtain rfl : c = c' := by simpa [hm.leadingCoeff, hm'.leadingCoeff] using congrArg leadingCoeff e
    exact mul_left_cancel₀ (C_ne_zero.2 hc) e

end ArithmeticCore.MilnorWood2.LaurentBasics
