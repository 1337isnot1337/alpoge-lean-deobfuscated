/- Reading edition
Identifies the Euclidean norm of a flattened complex matrix with its Frobenius norm and
verifies submultiplicativity, adjoint invariance, vector bounds and entrywise estimates.
-/

import P.Hypersurfaces.H.HypersurfaceMetricProofFramework

noncomputable section
open Matrix
open scoped InnerProductSpace
namespace SmoothHypersurfaces2.OperatorModel
namespace FrobeniusNorm
variable {r : ℕ} (Y Z : Matrix (Fin r) (Fin r) ℂ)
theorem norm_sq_eq_sum_sum_norm_sq : ‖exists_bounded_bezout_coefficients Y‖ ^ 2 = ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl
theorem mul_vec_norm_sq_le_frobenius_sq_mul (β : Fin r → ℂ) : normSq2 (Y *ᵥ β) ≤ ‖exists_bounded_bezout_coefficients Y‖ ^ 2 * normSq2 β := by
  rw [norm_sq_eq_sum_sum_norm_sq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun j _ => norm_mul_le (Y i j) (β j)) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
theorem norm_mul_sq_eq_sum_column_norm_sq : ‖exists_bounded_bezout_coefficients (Y * Z)‖ ^ 2 = ∑ j, normSq2 (Y *ᵥ fun i => Z i j) := by
  rw [norm_sq_eq_sum_sum_norm_sq, Finset.sum_comm]
  rfl
end FrobeniusNorm
open FrobeniusNorm

theorem matrix_frobenius_facts : FrobeniusMatrixProperties := fun r => by
  refine ⟨⟨fun Y Z e => Matrix.ext fun i j => congrArg (fun v : EuclideanSpace ℂ (Fin r × Fin r) => v (i, j)) e,
    fun v => ⟨Matrix.of fun i j => v (i, j), rfl⟩⟩, fun Y Z => ⟨?_, (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_,
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_, FrobeniusNorm.norm_mul_sq_eq_sum_column_norm_sq Y Z, mul_vec_norm_sq_le_frobenius_sq_mul Y, fun a h => ?_⟩⟩
  · rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [FrobeniusNorm.norm_mul_sq_eq_sum_column_norm_sq, mul_pow, norm_sq_eq_sum_sum_norm_sq Z, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_vec_norm_sq_le_frobenius_sq_mul Y _
  · rw [norm_sq_eq_sum_sum_norm_sq, norm_sq_eq_sum_sum_norm_sq, Finset.sum_comm]
    simp
  rcases r.eq_zero_or_pos with rfl | p
  · simp [Subsingleton.elim Y 0]
  have a0 := (norm_nonneg _).trans (h ⟨0, p⟩ ⟨0, p⟩)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ((norm_sq_eq_sum_sum_norm_sq Y).trans_le ((Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2).trans_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end SmoothHypersurfaces2.OperatorModel
