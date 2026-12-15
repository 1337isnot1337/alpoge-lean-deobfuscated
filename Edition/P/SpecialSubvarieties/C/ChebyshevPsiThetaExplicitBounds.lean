/- Reading edition
Identifies partial sums with Chebyshev ψ and θ, then proves ψ(t) − θ(t) ≤ 7/5 √t + 2
t^{1/3} log t and ψ(t) ≤ 3t for t ≥ 1, using elementary logarithm estimates.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements

namespace Deduction2
namespace ExplicitEstimates

open Complex

private lemma sum_vonMangoldt_eq_psi (t : ℝ) :
    ∑ k ∈ Finset.Iic ⌊t⌋₊, ArithmeticFunction.vonMangoldt k = Chebyshev.psi t := by
  rw [Chebyshev.psi_eq_sum_Icc, Finset.Iic_eq_Icc, Nat.bot_eq_zero]

private lemma sum_primeLog_eq_theta (t : ℝ) :
    ∑ k ∈ Finset.Iic ⌊t⌋₊, (if k.Prime then Real.log k else 0) = Chebyshev.theta t := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, Finset.Iic_eq_Icc, Nat.bot_eq_zero]

private lemma log_four_lt_seven_fifths : Real.log 4 < 7 / 5 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h4]; norm_num at this ⊢; linarith

private lemma log_four_div_log_two : Real.log 4 / Real.log 2 = 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [h4]; field_simp

theorem psi_sub_theta_le2 (t : ℝ) (ht : 1 ≤ t) :
    ∑ k ∈ Finset.Iic ⌊t⌋₊, ArithmeticFunction.vonMangoldt k -
        ∑ k ∈ Finset.Iic ⌊t⌋₊, (if k.Prime then Real.log k else 0) ≤
      7 / 5 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t := by
  rw [sum_vonMangoldt_eq_psi, sum_primeLog_eq_theta]
  have htNonneg6 : 0 ≤ t := by linarith
  have hLogNonneg : 0 ≤ Real.log t := Real.log_nonneg ht
  have hsq : 0 ≤ √t := Real.sqrt_nonneg t
  have hCubeRootNonneg : 0 ≤ t ^ (1 / 3 : ℝ) := Real.rpow_nonneg htNonneg6 _
  have hLogFourNonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrhs : 0 ≤ 7 / 5 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t := by positivity
  rcases lt_or_ge t 2 with h2 | h2
  · rw [Chebyshev.psi_eq_zero_of_lt_two h2, Chebyshev.theta_eq_zero_of_lt_two h2, sub_zero]
    exact hrhs
  rw [Chebyshev.psi_eq_theta_add_sum_theta h2, add_sub_cancel_left]
  set N := ⌊Real.log t / Real.log 2⌋₊ with hN
  have hNLeLog : (N : ℝ) ≤ Real.log t / Real.log 2 := Nat.floor_le (by positivity)
  have hThetaBound : ∀ n ∈ Finset.Ioc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / n)) ≤
      Real.log 4 * t ^ (1 / 3 : ℝ) := by
    intro n hn
    have hn3 : (3 : ℝ) ≤ n := by
      have := (Finset.mem_Ioc.mp hn).1
      exact_mod_cast this
    calc Chebyshev.theta (t ^ ((1 : ℝ) / n)) ≤ Chebyshev.theta (t ^ (1 / 3 : ℝ)) := by
          apply Chebyshev.theta_mono
          apply Real.rpow_le_rpow_of_exponent_le ht
          exact one_div_le_one_div_of_le (by norm_num) hn3
      _ ≤ Real.log 4 * t ^ (1 / 3 : ℝ) := Chebyshev.theta_le_log4_mul_x hCubeRootNonneg
  have hThetaTail : ∑ n ∈ Finset.Ioc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / n)) ≤
      2 * t ^ (1 / 3 : ℝ) * Real.log t := by
    calc ∑ n ∈ Finset.Ioc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / n))
        ≤ ∑ n ∈ Finset.Ioc 2 N, Real.log 4 * t ^ (1 / 3 : ℝ) := Finset.sum_le_sum hThetaBound
      _ = ((N - 2 : ℕ) : ℝ) * (Real.log 4 * t ^ (1 / 3 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ (Real.log t / Real.log 2) * (Real.log 4 * t ^ (1 / 3 : ℝ)) := by
          gcongr
          calc ((N - 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 2
            _ ≤ _ := hNLeLog
      _ = (Real.log 4 / Real.log 2) * t ^ (1 / 3 : ℝ) * Real.log t := by
          field_simp
      _ = 2 * t ^ (1 / 3 : ℝ) * Real.log t := by rw [log_four_div_log_two]
  have hThetaSqrt : Chebyshev.theta (t ^ ((1 : ℝ) / (2 : ℕ))) ≤ 7 / 5 * √t := by
    have he : t ^ ((1 : ℝ) / (2 : ℕ)) = √t := by
      rw [Real.sqrt_eq_rpow]; norm_num
    rw [he]
    calc Chebyshev.theta √t ≤ Real.log 4 * √t := Chebyshev.theta_le_log4_mul_x hsq
      _ ≤ 7 / 5 * √t := by gcongr; exact log_four_lt_seven_fifths.le
  rcases lt_or_ge N 2 with hN2 | hN2
  · have : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    exact hrhs
  rw [← Finset.add_sum_Ioc_eq_sum_Icc hN2]
  linarith

theorem psi_le_three_mul (t : ℝ) (ht : 1 ≤ t) :
    ∑ k ∈ Finset.Iic ⌊t⌋₊, ArithmeticFunction.vonMangoldt k ≤ 3 * t := by
  rw [sum_vonMangoldt_eq_psi]
  have htNonneg6 : 0 ≤ t := by linarith
  have hsq : 0 < √t := Real.sqrt_pos.mpr (by linarith)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hLogLeSqrt : Real.log t ≤ 2 * √t / Real.exp 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hsq he)
    rw [Real.log_div hsq.ne' he.ne', Real.log_exp, Real.log_sqrt htNonneg6] at h1
    rw [mul_div_assoc]
    linarith
  have hmul : 2 * √t * Real.log t ≤ 4 * t / Real.exp 1 := by
    calc 2 * √t * Real.log t ≤ 2 * √t * (2 * √t / Real.exp 1) := by gcongr
      _ = 4 * (√t * √t) / Real.exp 1 := by ring
      _ = 4 * t / Real.exp 1 := by rw [Real.mul_self_sqrt htNonneg6]
  have hExpOneBound : 4 * t / Real.exp 1 ≤ 3 / 2 * t := by
    rw [div_le_iff₀ he]
    have := Real.exp_one_gt_d9
    nlinarith
  have h4 := log_four_lt_seven_fifths
  calc Chebyshev.psi t ≤ Real.log 4 * t + 2 * √t * Real.log t := Chebyshev.psi_le ht
    _ ≤ 3 * t := by nlinarith

end ExplicitEstimates
end Deduction2
