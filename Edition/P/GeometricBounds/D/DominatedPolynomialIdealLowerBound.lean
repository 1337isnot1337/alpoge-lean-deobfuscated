/- Reading edition
Defines the ideal of multivariate polynomials whose weighted evaluations on a cover are
bounded by a real function and deduces a uniform power bound on the discriminant ratio
whenever the ideal avoids every nonbranch point.
-/

import P.GeometricBounds.N.NormalizedPolynomialDistanceBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace RegularLowerBound

private def dominatedPolyIdeal {X : Type} {n : ℕ} (U : BranchedDomain X n) (g : X → ℝ) : Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {Q | ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
    normalizedEvalNorm U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * g x}
  zero_mem' := ⟨0, 0, fun x _ => by simp⟩
  add_mem' := by
    rintro Q Q' ⟨a, C, h⟩ ⟨a', C', h'⟩
    obtain ⟨K, hK, k⟩ := distance_ratio_pow_le_const_mul_pow U.Δ (Nat.le_add_right a a')
    obtain ⟨K', hK', k'⟩ := distance_ratio_pow_le_const_mul_pow U.Δ (Nat.le_add_left a' a)
    refine ⟨a + a', K * C + K' * C', fun x hx => ?_⟩
    have h₀ := pow_nonneg (normalized_eval_norm_nonneg U.Δ (U.p x)) (a + a')
    calc _ ≤ normalizedEvalNorm U.Δ (U.p x) ^ (a + a') *
          (‖MvPolynomial.eval (U.p x) Q‖ + ‖MvPolynomial.eval (U.p x) Q'‖) := by
          rw [map_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) h₀
      _ ≤ K * normalizedEvalNorm U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ +
          K' * normalizedEvalNorm U.Δ (U.p x) ^ a' * ‖MvPolynomial.eval (U.p x) Q'‖ := by
          rw [mul_add]; gcongr; exacts [k _, k' _]
      _ ≤ K * (C * g x) + K' * (C' * g x) := by
          rw [mul_assoc, mul_assoc]; gcongr K * ?_ + K' * ?_; exacts [h x hx, h' x hx]
      _ = _ := by ring
  smul_mem' := by
    rintro P Q ⟨a, C, h⟩
    obtain ⟨B, hB, b⟩ := exists_pos_norm_eval_le P
    obtain ⟨K, hK, k⟩ := exists_distance_ratio_mul_bound U.Δ
    refine ⟨a + P.totalDegree, B * K ^ P.totalDegree * C, fun x hx => ?_⟩
    have h₀ := normalized_eval_norm_nonneg U.Δ (U.p x)
    have h₁ := (one_add_sum_norm_sq_pos (U.p x)).le
    calc _ = normalizedEvalNorm U.Δ (U.p x) ^ P.totalDegree * ‖MvPolynomial.eval (U.p x) P‖ *
          (normalizedEvalNorm U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by
          rw [smul_eq_mul, map_mul, norm_mul]; ring
      _ ≤ normalizedEvalNorm U.Δ (U.p x) ^ P.totalDegree * (B * (1 + normSq2 (U.p x)) ^ P.totalDegree) *
          (normalizedEvalNorm U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by gcongr; exact b _
      _ = B * (normalizedEvalNorm U.Δ (U.p x) * (1 + normSq2 (U.p x))) ^ P.totalDegree *
          (normalizedEvalNorm U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖) := by rw [mul_pow]; ring
      _ ≤ B * K ^ P.totalDegree * (C * g x) := by gcongr B * ?_ ^ _ * ?_; exacts [k _, h x hx]
      _ = _ := by ring

theorem exists_ratio_pow_le_of_nonvanishing {X : Type} {n : ℕ} (U : BranchedDomain X n) {g : X → ℝ}
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ) (C : ℝ),
      MvPolynomial.eval ξ Q ≠ 0 ∧ ∀ x ∈ U.Ω, normalizedEvalNorm U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * g x) :
    ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω, normalizedEvalNorm U.Δ (U.p x) ^ a ≤ C * g x := by
  have hΔ : U.Δ ∈ (dominatedPolyIdeal U g).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro ξ hξ
    by_contra hNonzero
    obtain ⟨Q, a, C, hQ, hC⟩ := h ξ hNonzero
    exact hQ (hξ Q ⟨a, C, hC⟩)
  obtain ⟨k, a, C, hC⟩ := hΔ
  refine ⟨a + k, C, fun x hx => le_trans ?_ (hC x hx)⟩
  have h₀ := normalized_eval_norm_nonneg U.Δ (U.p x)
  rw [pow_add, map_pow, norm_pow]
  gcongr
  exact distance_ratio_le_norm_eval _ _

end RegularLowerBound

end ArithmeticCore.MilnorWood2.ChartCover2
