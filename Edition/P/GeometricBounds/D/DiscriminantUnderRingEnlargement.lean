/- Reading edition
Proves that enlarging a genus-gap subalgebra multiplies its monic discriminant by a square
η², with the genus drop equal to deg η, and η(φ) acting as a conductor into the smaller
ring.
-/

import P.GeometricBounds.P.PolynomialSpanColengthByDeterminant
import P.GeometricBounds.G.GramMatrixUnderSubalgebraInclusion

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : WeightedPlaneAndMonicCoefficients k d}

theorem discriminant_eq_mul_sq_of_le (hG : GenusGapProperties) (hF : PlaneEquationFacts) {B : Subalgebra ℂ ℂ⸨X⸩} {γ' : ℕ} (i : A ≤ B)
    (hA : HasGapCount A γ) (hB : HasGapCount B γ') (hk : 0 < k) (hφ : IsMonicPole k φ.1) (hf : IsMonicPole (k + 1) f.1) {D D' : ℂ[X]}
    (hm : D.Monic) (hm' : D'.Monic) (hD : DetectsGeometricGoodReduction k φ D) (hD' : DetectsGeometricGoodReduction k (Subalgebra.inclusion i φ) D') :
    ∃ η : ℂ[X], η.Monic ∧ D = D' * η ^ 2 ∧ γ' + η.natDegree = γ ∧ ∀ y ∈ B, aeval φ.1 η * y ∈ A := by
  obtain ⟨b, c, hb, hc, hDDisc⟩ := hD
  obtain ⟨b', c', hb', hc', hDPrimeEq⟩ := hD'
  obtain ⟨M, hM⟩ := hb'.exists_matrix_expansion fun a => Subalgebra.inclusion i (b a)
  have hfin := (hF B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf).2.2.1
  have hDiscRel : C c * D = C c' * D' * M.det ^ 2 := eq_of_cofinite_eval_eq <| by
    filter_upwards [hDDisc, hDPrimeEq, gram_inclusion_eventually_eq hF i hA hB hk hφ hf b] with T h₁ h₂ h₃
    rw [eval_mul, eval_C, ← h₁, ← h₃, gram_eq_det_sq_mul_of_basis_change (hfin T) hM, h₂, eval_mul, eval_mul, eval_C, eval_pow,
      mul_comm]
  have hDetNeZero : M.det ≠ 0 := fun h => mul_ne_zero (C_ne_zero.2 hc) hm.ne_zero (by simp [hDiscRel, h])
  have hl := leadingCoeff_ne_zero.2 hDetNeZero
  have hLeadEq : c = c' * M.det.leadingCoeff ^ 2 := by
    simpa [hm.leadingCoeff, hm'.leadingCoeff] using congrArg leadingCoeff hDiscRel
  have hsum : ∀ q : Fin k → ℂ[X], ∑ a, aeval (Subalgebra.inclusion i φ) (q a) * Subalgebra.inclusion i (b a) =
      Subalgebra.inclusion i (∑ a, aeval φ (q a) * b a) := fun q => by
    simp only [map_sum, map_mul, aeval_algHom_apply]
  have hrank := hb'.rank_quotient_poly_span_eq_det_degree hM hDetNeZero (Subalgebra.toSubmodule (A.comap B.val)) fun y =>
    ⟨fun hy => let ⟨q, hq⟩ := (hb ⟨y.1, hy⟩).exists; ⟨q, by rw [hsum, ← hq]; rfl⟩,
      fun ⟨q, hq⟩ => by rw [hq, hsum]; exact (∑ a, aeval φ (q a) * b a).2⟩
  refine ⟨M.det * C M.det.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hDetNeZero, ?_, ?_, fun y hy => ?_⟩
  · refine mul_left_cancel₀ (C_ne_zero.2 hc) ?_
    have h₁ : C M.det.leadingCoeff * C M.det.leadingCoeff⁻¹ = (1 : ℂ[X]) := by
      rw [← C_mul, mul_inv_cancel₀ hl, C_1]
    rw [hDiscRel, hLeadEq, C_mul, C_pow]
    linear_combination (-(C c' * D' * M.det ^ 2) * (C M.det.leadingCoeff * C M.det.leadingCoeff⁻¹ + 1)) * h₁
  · rw [natDegree_mul_leadingCoeff_inv _ hDetNeZero]
    exact (((hG.2 B γ' hB).2.2.1 A i _ hrank).1).unique2 hA
  · obtain ⟨q, hq⟩ := (hb' ⟨y, hy⟩).exists
    have h₁ := congrArg Subtype.val ((det_mul_eq_sum_updateRow_det hM hq).trans (hsum _))
    rw [Subalgebra.coe_mul, coe_aeval2] at h₁
    rw [map_mul, aeval_C, mul_right_comm]
    exact A.mul_mem (h₁ ▸ (∑ a, aeval φ (M.updateRow a q).det * b a).2) (A.algebraMap_mem _)

end ArithmeticCore.MilnorWood2.LaurentBasics
