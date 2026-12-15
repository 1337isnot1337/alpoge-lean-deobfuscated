/- Reading edition
Combines nonnegative local estimates at finite places with archimedean bounds to show the
normalized weighted log-norm sum is at most 2·10³⁰ times heights plus log p cubed.
-/

module
public import P.Consequences.W.WeightedPrimeSumHeightEstimatePart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

theorem local_to_global_height_estimate : LocalToGlobalHeightEstimate := by
  intro L _ _ ρ j₁ j₂ p N A g hp hN hA hρ hg hAux hExtra
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hA' : (A / p : ℝ) ≤ 10 ^ 8 * N := by
    rw [div_le_iff₀ hp0]
    have h : (A : ℝ) ≤ 10 ^ 8 * p * N := by exact_mod_cast hA
    linarith
  have key := weighted_prime_sum_le_heights (B := 10 ^ 8) (C := 10 ^ 30) hp.one_le hN
    (by norm_num) hA' hρ hg hAux hExtra
  have hHtNonneg : ∀ x : L, 0 ≤ ht x := fun x =>
    div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have hLogNonneg : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hX : 0 ≤ ht j₁ + ht j₂ + log p ^ 3 := by
    have := hHtNonneg j₁
    have := hHtNonneg j₂
    positivity
  generalize ht j₁ + ht j₂ + log p ^ 3 = X at key hX ⊢
  generalize hC : (10 : ℝ) ^ 30 = C at key ⊢
  have hCNonneg : 0 ≤ C := hC ▸ by positivity
  nlinarith [mul_nonneg hCNonneg hX]

end ArithmeticResults
