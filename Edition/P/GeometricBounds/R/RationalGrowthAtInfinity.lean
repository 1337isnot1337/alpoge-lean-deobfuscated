/- Reading edition
Establishes upper and lower bounds for scaled rational expressions at infinity according
to the denominator degree and the numerator growth exponent.
-/

import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs

noncomputable section

open Filter Polynomial Bornology

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials

private theorem eventually_norm_eval_le_of_nat_degree_le {P Q : ℂ[X]} (hQ : Q ≠ 0) (h : P.natDegree ≤ Q.natDegree) :
    ∃ M > (0 : ℝ), ∀ᶠ T in cobounded ℂ, ‖P.eval T‖ ≤ M * ‖Q.eval T‖ := by
  have hDegLe : P.degree ≤ Q.degree := degree_le_natDegree.trans (by rw [degree_eq_natDegree hQ]; exact_mod_cast h)
  obtain ⟨M, hM, hb⟩ := (isBigO_cobounded_of_degree_le hDegLe).exists_pos
  exact ⟨M, hM, hb.bound⟩

theorem scaled_quotient_pow_upper_at_infty {D : ℂ[X]} {k n : ℕ} {c : ℝ} (hc : 0 < c) (h : n + k < k * D.natDegree) :
    ∃ C : ℝ, ∀ᶠ T in cobounded ℂ, ∀ z : ℂ, c * ‖z‖ ^ k ≤ ‖T‖ ^ n → ‖T * (z / D.eval T)‖ ^ k * ‖T‖ ≤ C := by
  have hD : D ≠ 0 := by rintro rfl; simp at h
  obtain ⟨M, hM, hb⟩ := eventually_norm_eval_le_of_nat_degree_le (P := X ^ (n + k + 1)) (pow_ne_zero k hD)
    (by rw [natDegree_X_pow, natDegree_pow]; exact h)
  refine ⟨M / c, ?_⟩
  filter_upwards [hb, (eventually_eval_ne_zero_cofinite hD).filter_mono (le_cofinite ℂ)] with T hT hNonzero z hz
  simp only [eval_pow, eval_X, norm_pow] at hT
  have hpos : 0 < ‖D.eval T‖ ^ k := pow_pos (norm_pos_iff.2 hNonzero) k
  rw [norm_mul, norm_div, mul_pow, div_pow, le_div_iff₀ hc]
  calc ‖T‖ ^ k * (‖z‖ ^ k / ‖D.eval T‖ ^ k) * ‖T‖ * c
      = (c * ‖z‖ ^ k) * ‖T‖ ^ (k + 1) / ‖D.eval T‖ ^ k := by ring
    _ ≤ ‖T‖ ^ n * ‖T‖ ^ (k + 1) / ‖D.eval T‖ ^ k := by gcongr
    _ ≤ M := by rw [div_le_iff₀ hpos, ← pow_add, ← add_assoc]; exact hT

theorem scaled_quotient_lower_at_infty {D : ℂ[X]} {k n : ℕ} {c : ℝ} (hc : 0 < c) (hD : D ≠ 0) (hk : 0 < k)
    (h : k * D.natDegree ≤ n + k) :
    ∃ c' > (0 : ℝ), ∀ᶠ T in cobounded ℂ, ∀ z : ℂ, c * ‖T‖ ^ n ≤ ‖z‖ ^ k → c' ≤ ‖T * (z / D.eval T)‖ := by
  obtain ⟨M, hM, hb⟩ := eventually_norm_eval_le_of_nat_degree_le (P := D ^ k) (Q := X ^ (n + k)) (pow_ne_zero _ X_ne_zero)
    (by rw [natDegree_X_pow, natDegree_pow]; exact h)
  have hMinPos : 0 < min 1 (c / M) := lt_min one_pos (div_pos hc hM)
  refine ⟨min 1 (c / M), hMinPos, ?_⟩
  filter_upwards [hb, (eventually_eval_ne_zero_cofinite hD).filter_mono (le_cofinite ℂ)] with T hT hNonzero z hz
  simp only [eval_pow, eval_X, norm_pow] at hT
  have hpos : 0 < ‖D.eval T‖ ^ k := pow_pos (norm_pos_iff.2 hNonzero) k
  refine le_of_pow_le_pow_left₀ hk.ne' (norm_nonneg _) ?_
  calc min 1 (c / M) ^ k ≤ min 1 (c / M) := pow_le_of_le_one hMinPos.le (min_le_left _ _) hk.ne'
    _ ≤ c / M := min_le_right _ _
    _ ≤ ‖T * (z / D.eval T)‖ ^ k := by
      rw [norm_mul, norm_div, mul_pow, div_pow, ← mul_div_assoc, div_le_div_iff₀ hM hpos]
      calc c * ‖D.eval T‖ ^ k ≤ c * (M * ‖T‖ ^ (n + k)) := by gcongr
        _ = ‖T‖ ^ k * (c * ‖T‖ ^ n) * M := by ring
        _ ≤ ‖T‖ ^ k * ‖z‖ ^ k * M := by gcongr

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
