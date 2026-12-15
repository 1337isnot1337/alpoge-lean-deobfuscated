/- Reading edition
Uses elementary square root and logarithm inequalities to establish simultaneous linear
and quadratic bounds for expressions involving logarithmically bounded parameters.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ZetaTheory.LogarithmicRootBounds

theorem le_of_sq_le_sq_of_nonneg7 {u v : ℝ} (hWitness : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < u + v)]

theorem sqrt_le_of_le_sq {t v : ℝ} (hWitness : 0 ≤ v) (h : t ≤ v ^ 2) : Real.sqrt t ≤ v := by
  by_cases ht : 0 ≤ t
  · exact le_of_sq_le_sq_of_nonneg7 hWitness (by rw [Real.sq_sqrt ht]; exact h)
  · rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 ht).le]; exact hWitness

theorem sqrt_le_of_mul_bound {t I x S : ℝ} (hI : 0 ≤ I) (hx : 0 ≤ x) (h : t ≤ I * (x ^ 2 * S)) :
    Real.sqrt t ≤ Real.sqrt I * (x * Real.sqrt S) := by
  have e : Real.sqrt I * (x * Real.sqrt S) = Real.sqrt (I * (x ^ 2 * S)) := by
    rw [Real.sqrt_mul hI, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]
  rw [e]
  exact Real.sqrt_le_sqrt h

theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_sqrt hx.le
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  linarith

theorem log_sq_le_four_mul {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := log_le_two_mul_sqrt (by linarith : (0 : ℝ) < x)
  have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  nlinarith [pow_le_pow_left₀ h0 h1 2]

theorem eventually_sqrt_sum_and_sqrt_le (d coefA2 coefB3 : ℝ) (hd : 0 ≤ d) (hANonneg5 : 0 ≤ coefA2) (hBNonneg6 : 0 ≤ coefB3) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lq auxTerm5 m : ℝ, 0 ≤ lq → lq ≤ Real.log 2 + coefA2 * Real.log x →
      0 ≤ auxTerm5 → auxTerm5 ≤ coefB3 * Real.log x → 0 ≤ m → m ≤ x * Real.log x ^ 2 + 1 →
      Real.sqrt (d * m * auxTerm5 + 1) + x * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 ∧
        2 * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x := by
  have hProdC := mul_nonneg hd hANonneg5
  have hProdCZ := mul_nonneg hd hBNonneg6
  refine ⟨8 * d * (5 + 3 * coefA2) + 4 * (5 * d * coefB3 + 1) + 1, by nlinarith, ?_⟩
  intro x hx lq auxTerm5 m hLogQNonneg hlq hLogZNonneg hLogAux hm0 hm
  have hx1 : 1 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have hLogXLeX : Real.log x ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hLqLe : lq ≤ 1 + coefA2 * x := by have := mul_le_mul_of_nonneg_left hLogXLeX hANonneg5; linarith
  have hS1 : x + 3 * lq + 1 ≤ (5 + 3 * coefA2) * x := by nlinarith
  have hXGeFirst : 8 * d * (5 + 3 * coefA2) ≤ x := by nlinarith
  have hXGeSecond : 4 * (5 * d * coefB3 + 1) ≤ x := by nlinarith
  have hS : 4 * (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 := by
    have h1 : 2 * d * (x + 3 * lq + 1) ≤ 2 * d * ((5 + 3 * coefA2) * x) :=
      mul_le_mul_of_nonneg_left hS1 (by linarith)
    have h2 : 8 * d * (5 + 3 * coefA2) * x ≤ x * x := mul_le_mul_of_nonneg_right hXGeFirst hx0.le
    nlinarith
  have hsS : 2 * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x := by
    have : Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x / 2 := sqrt_le_of_le_sq (by linarith) (by nlinarith)
    linarith
  refine ⟨?_, hsS⟩
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have hmLeFiveXSq : m ≤ 5 * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (log_sq_le_four_mul hx1) hx0.le
    nlinarith
  have hScaledLe3 : auxTerm5 ≤ coefB3 * x := le_trans hLogAux (mul_le_mul_of_nonneg_left hLogXLeX hBNonneg6)
  have hR : d * m * auxTerm5 + 1 ≤ (x ^ 2 / 2) ^ 2 := by
    have h1 : d * m * auxTerm5 ≤ d * (5 * x ^ 2) * (coefB3 * x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmLeFiveXSq hd) hScaledLe3 hLogZNonneg (mul_nonneg hd (by positivity))
    have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
    have h2 : 4 * (5 * d * coefB3 + 1) * x ^ 3 ≤ x * x ^ 3 :=
      mul_le_mul_of_nonneg_right hXGeSecond (pow_nonneg hx0.le 3)
    nlinarith
  have hSqrtLe : Real.sqrt (d * m * auxTerm5 + 1) ≤ x ^ 2 / 2 := sqrt_le_of_le_sq (by positivity) hR
  have hxS : x * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hsS hx0.le
    nlinarith
  linarith

end ZetaTheory.LogarithmicRootBounds

end
