/- Reading edition
Proves xᵏ·(xᵐ)⁻¹ ≤ 1 when x ≥ 1 and k ≤ m. It then combines several linear budget bounds
into an upper estimate for a sum S.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ZetaTheory.ConjugateQuotientBudget

theorem pow_mul_inv_pow_le_one2 {x : ℝ} (hx : 1 ≤ x) {k m : ℕ} (hKLeM2 : k ≤ m) : x ^ k * (x ^ m)⁻¹ ≤ 1 := by
  have hm : 0 < x ^ m := pow_pos (by linarith) m
  rw [← div_eq_mul_inv, div_le_one hm]
  exact pow_le_pow_right₀ hx hKLeM2

theorem quantitative_error_bound {S D qParam2 G h x I a₀ μ firstCost2 secondCost c₁ c₂ c₃ c₄ : ℝ} (hh : 1 ≤ h) (hI : 1 ≤ I) (hQ : 0 ≤ qParam2)
    (hx : (99 + 18 * qParam2) ^ 2 ≤ x) (ha₀ : a₀ = h * x) (hμ : μ ≤ h)
    (hSumLe40 : firstCost2 + secondCost ≤ D + I * h + h / x + h / x + 2 * μ) (hc : S - c₁ - c₃ ≤ firstCost2)
    (hq : qParam2 * (G - c₂) - c₄ ≤ secondCost) (h₁ : c₁ ≤ 6 * I * h) (h₂ : c₂ ≤ 6 * I * h)
    (h₃₄ : c₃ + c₄ ≤ 22 * I * h) :
    S ≤ D - qParam2 * G + I * a₀ / (3 * Real.sqrt x) := by
  have hQScaleExprPos : 0 < 99 + 18 * qParam2 := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx1 : 1 ≤ x := le_trans (by nlinarith) hx
  have hs : 99 + 18 * qParam2 ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt hx
    rwa [Real.sqrt_sq hQScaleExprPos.le] at this
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have he : I * a₀ / (3 * Real.sqrt x) = I * h * Real.sqrt x / 3 := by
    rw [ha₀, div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-3 * I * h) * hsq
  have hhx : h / x ≤ h := div_le_self (by linarith) hx1
  have hHLeIMulH : h ≤ I * h := by nlinarith
  have hIMulHNonneg : 0 ≤ I * h := by positivity
  have hQScaleMulBound : qParam2 * c₂ ≤ qParam2 * (6 * I * h) := mul_le_mul_of_nonneg_left h₂ hQ
  have key : I * h * (33 + 6 * qParam2) ≤ I * h * Real.sqrt x / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hs hIMulHNonneg]
  rw [he]
  linarith

end ZetaTheory.ConjugateQuotientBudget
