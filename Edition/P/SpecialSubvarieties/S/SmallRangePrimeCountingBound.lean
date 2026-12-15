/- Reading edition
For 2 ≤ x ≤ 3000 and sequences controlled by the von Mangoldt function, the partial sum
differs from the logarithmic integral by at most 3/2·√x·(l + n log x).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.S.SmallRangePrimePowerAndIntegralBounds

namespace Deduction2
namespace ExplicitEstimates

open Complex

theorem abs_sum_sub_li_le_small_range (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k) (ha0 : a 0 = 0) (hAOne7 : a 1 = 0)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (hPrimeEq2 : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (hBLambdaNonneg : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k) (x : ℝ) (hx : 2 ≤ x) (hx' : x ≤ 3000) :
    |∑ k ∈ Finset.Iic ⌊x⌋₊, a k - logarithmicIntegral x| ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  have hLogXNonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ √x := Real.sqrt_nonneg x
  have hT : 0 ≤ 3 / 2 * √x * Real.log x := by positivity
  have hak : ∀ k ∈ Finset.Iic ⌊x⌋₊, a k ≤ if IsPrimePow k then n else 0 := by
    intro k _
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have : a k = 0 := by
        interval_cases k
        · exact ha0
        · exact hAOne7
      rw [this]; split_ifs <;> linarith
    · have hLogKPos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
      have h1 := (hb k).1
      have h2 := hBLambdaNonneg k
      split_ifs with hpp
      · have h3 : ArithmeticFunction.vonMangoldt k ≤ Real.log k :=
          ArithmeticFunction.vonMangoldt_le_log
        have h4 : a k * Real.log k ≤ n * Real.log k := by nlinarith
        exact le_of_mul_le_mul_right h4 hLogKPos
      · have h3 : ArithmeticFunction.vonMangoldt k = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        have h4 : a k * Real.log k ≤ 0 := by rw [h3] at h2; linarith
        have h5 : a k ≤ 0 := by
          by_contra hc
          push Not at hc
          have := mul_pos hc hLogKPos
          linarith
        exact h5
  have hS : ∑ k ∈ Finset.Iic ⌊x⌋₊, a k ≤
      n * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) := by
    calc ∑ k ∈ Finset.Iic ⌊x⌋₊, a k ≤ ∑ k ∈ Finset.Iic ⌊x⌋₊, (if IsPrimePow k then n else 0) :=
          Finset.sum_le_sum hak
      _ = ∑ k ∈ (Finset.Iic ⌊x⌋₊).filter IsPrimePow, n := (Finset.sum_filter _ _).symm
      _ = n * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS0 : 0 ≤ ∑ k ∈ Finset.Iic ⌊x⌋₊, a k := Finset.sum_nonneg (fun k _ => ha k)
  have hcard := prime_power_count_le_of_le_3000 x hx hx'
  have hLogIntegralEstimate := logarithmicIntegral_le_of_le_3000 x hx hx'
  have hLogIntegralNonneg : 0 ≤ logarithmicIntegral x := by
    unfold logarithmicIntegral
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    have : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
    positivity
  have hScaledLogLe : n * (3 / 2 * √x * Real.log x) ≤ 3 / 2 * √x * (l + n * Real.log x) := by
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3 / 2) hsq) hl]
  have hT' : 3 / 2 * √x * Real.log x ≤ n * (3 / 2 * √x * Real.log x) := by nlinarith
  have hSn : n * (((Finset.Iic ⌊x⌋₊).filter IsPrimePow).card : ℝ) ≤
      n * (3 / 2 * √x * Real.log x) :=
    mul_le_mul_of_nonneg_left hcard (by linarith)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end ExplicitEstimates
end Deduction2
