/- Reading edition
Combines filtration projector facts and Frobenius norm properties of matrices to prove a
commutator bound for nilpotent matrices with sl2 weight structure.
-/

import P.Varieties.S.Sl2WeightsAndHiggsCurvature
import P.Varieties.T.TraceInequalitiesForWeightOperators
set_option autoImplicit false

namespace ProjectiveVarieties2.OperatorModel
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

theorem arithmetic_computability : SpectralProjectorFacts → FrobeniusMatrixProperties → NilpotentCommutatorBound := by
  intro pl hEmbed n r p N T Y hGraph hN wt on sp
  obtain ⟨embedData, v⟩ := hEmbed r
  have hNormSq : ∀ X : Matrix (Fin r) (Fin r) ℂ, ‖exists_bounded_bezout_coefficients X‖ ^ 2 = (trace (Xᴴ * X)).re := fun X => by
    rw [← (v X X).1]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (exists_bounded_bezout_coefficients X)).symm
  obtain ⟨-, p2, hPolar, -⟩ := pl (Matrix (Fin r) (Fin r) ℂ) n N
  obtain ⟨hAckFirst, -, hAckThird, hAckFourth, -⟩ := hPolar hGraph
  have he : ∀ k, (prob n k N)ᴴ = prob n k N := (p2 (fun x x' => xᴴ = x') N conjTranspose_one hN (by
    rintro x _ y _ rfl rfl
    exact ⟨conjTranspose_add x y, conjTranspose_mul x y⟩) (by
    rintro c x _ rfl
    exact (conjTranspose_smul (c : ℂ) x).trans (congrArg (· • xᴴ) (Complex.conj_ofReal c)))).1
  have hNNorm : ‖exists_bounded_bezout_coefficients N‖ ^ 2 ≤ (n : ℝ) ^ 2 * r := by
    rw [hNormSq, hN]
    refine commData.trace_sq_le_of_weight_decomposition (P := fun k => prob n k N) hAckThird hAckFourth fun k => (sq_nonneg ‖exists_bounded_bezout_coefficients (prob n k N)‖).trans_eq ?_
    rw [hNormSq, he, hAckFirst, if_pos rfl]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 sp
  have e : ∑ a, c a • Y a = T := embedData.1 (by simpa only [map_sum, map_smul] using hc)
  have e2 : exists_bounded_bezout_coefficients (Tᴴ * T - T * Tᴴ) = ∑ a, c a • exists_bounded_bezout_coefficients (Tᴴ * Y a - Y a * Tᴴ) := by
    have h := commData.commutator_finset_sum_smul Tᴴ c Y
    rw [e] at h
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have hIneq := commData.norm_sq_combination_le_orthonormal on (fun a => exists_bounded_bezout_coefficients (Tᴴ * Y a - Y a * Tᴴ)) c
  rw [hc, ← e2] at hIneq
  have hCommutatorBound : 2 * ‖exists_bounded_bezout_coefficients T‖ ^ 2 ≤ ‖exists_bounded_bezout_coefficients N‖ * ‖exists_bounded_bezout_coefficients (Tᴴ * T - T * Tᴴ)‖ := by
    refine le_trans (le_of_eq ?_) (re_inner_le_norm (𝕜 := ℂ) _ _)
    rw [(v _ _).1, hN, commData.trace_mul_commutator_eq_two_trace wt, hNormSq]
    simp
  exact commData.lower_bound_of_product_bounds (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _) hCommutatorBound hNNorm hIneq

end ProjectiveVarieties2.OperatorModel
