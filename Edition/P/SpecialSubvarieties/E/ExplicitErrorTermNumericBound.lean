/- Reading edition
Bounds the auxiliary logarithmic quantity linearly, combines numeric estimates, and
concludes that the prime counting error term plus 2l log t is at most √t times explicit
log polynomials for t ≥ 16.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.E.ExplicitPrimeCountingErrorFunctions

namespace Deduction2
namespace ExplicitEstimates

open Complex

private lemma auxiliaryLogBound_le_linear (l A M L T : ℝ) (hl : 0 ≤ l) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hL : 0 ≤ L) (hLogLe52 : Real.log (2 * T) ≤ L / 2 + 41 / 25) (hLogLower10 : 9 / 5 ≤ Real.log (2 * T))
    (hQ : Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) ≤ L / 2)
    (hS : 1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2) ≤ 4 / 39) :
    auxiliaryLogBound l A M T ≤
      (l * (L / 2 + 191 / 25) + A * (L ^ 2 / 8 + 23 / 25 * L + 203 / 10) + M * (841 / 50)) *
        (100 / 314) := by
  unfold auxiliaryLogBound
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hPiPos : 0 < Real.pi := Real.pi_pos
  have h1 : l * Real.log (2 * T) ≤ l * (L / 2 + 41 / 25) := mul_le_mul_of_nonneg_left hLogLe52 hl
  have h2 : A * (Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T)) ≤
      A * ((L / 2 + 41 / 25) ^ 2 / 4 - 9 / 10 * (L / 2 + 41 / 25)) := by
    apply mul_le_mul_of_nonneg_left _ hA
    nlinarith [mul_nonneg (sub_nonneg.2 hLogLe52)
      (show 0 ≤ (L / 2 + 41 / 25 + Real.log (2 * T)) / 4 - 9 / 10 by linarith)]
  have h3 : M * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) ≤ M * (4 / 39) :=
    mul_le_mul_of_nonneg_left hS hM
  have h4 : A * Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) ≤ A * (L / 2) :=
    mul_le_mul_of_nonneg_left hQ hA
  set W := l * (L / 2 + 191 / 25) + A * (L ^ 2 / 8 + 23 / 25 * L + 203 / 10) + M * (841 / 50)
    with hW
  have hWNonneg18 : 0 ≤ W := by positivity
  have hX : 2 * (l / 2 * Real.log (2 * T) +
      A * (Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4) + 11 / 5 * M) +
      8 * (l / 2 + 3 / 2 * M + 3 / 2 * A) +
      4 * (l / 2 + M * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
        A * (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10)) ≤ W := by
    rw [hW]; nlinarith [h1, h2, h3, h4]
  have e : 2 / Real.pi * (l / 2 * Real.log (2 * T) +
      A * (Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4) + 11 / 5 * M) +
      8 / Real.pi * (l / 2 + 3 / 2 * M + 3 / 2 * A) +
      4 / Real.pi * (l / 2 + M * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
        A * (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10)) =
      (2 * (l / 2 * Real.log (2 * T) +
      A * (Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4) + 11 / 5 * M) +
      8 * (l / 2 + 3 / 2 * M + 3 / 2 * A) +
      4 * (l / 2 + M * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
        A * (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10))) / Real.pi := by
    ring
  rw [e, div_le_iff₀ hPiPos]
  have := mul_le_mul_of_nonneg_left hpi.le (show 0 ≤ W * (100 / 314) by positivity)
  linarith

private lemma numeric_error_combination_le (l A M s L : ℝ) (hl : 0 ≤ l) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hs : 4 ≤ s) (hL : 0 ≤ L) :
    (s + 1 / 2) * ((l * (L / 2 + 191 / 25) + A * (L ^ 2 / 8 + 23 / 25 * L + 203 / 10) +
        M * (841 / 50)) * (100 / 314)) + 4 * (l + 3 * A + 3 * M) +
      M * (s / 2 + (L + 1 / 4) + 3) + A * ((L + 1 / 4) + 3) + 2 * l * L ≤
      s * (l * (4 / 25 * L + 5 / 2) + A * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) + 6 * M) +
        (l + A + M) * (L ^ 2 / 50 + 16 / 5 * L + 20) := by
  have hs0 : 0 ≤ s := by linarith
  have hsL := mul_nonneg hs0 hL
  have hSqrtLogNe := mul_nonneg hs0 (sq_nonneg L)
  have hL2 := sq_nonneg L
  have hPolyNonneg : 0 ≤ s * (4 / 25 * L + 5 / 2) + (L ^ 2 / 50 + 16 / 5 * L + 20) -
      (s + 1 / 2) * (L / 2 + 191 / 25) * (100 / 314) - 4 - 2 * L := by
    nlinarith
  have hQuadNonneg : 0 ≤ s * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) + (L ^ 2 / 50 + 16 / 5 * L + 20) -
      (s + 1 / 2) * (L ^ 2 / 8 + 23 / 25 * L + 203 / 10) * (100 / 314) - 12 - (L + 1 / 4 + 3) := by
    nlinarith
  have hBoundNonneg : 0 ≤ 6 * s + (L ^ 2 / 50 + 16 / 5 * L + 20) - (s + 1 / 2) * (841 / 50) * (100 / 314) -
      12 - (s / 2 + L + 1 / 4 + 3) := by
    nlinarith
  nlinarith [mul_nonneg hl hPolyNonneg, mul_nonneg hA hQuadNonneg, mul_nonneg hM hBoundNonneg]

theorem primeCountingErrorTerm_le (l A M t : ℝ) (hl : 0 ≤ l) (hA : 0 ≤ A) (hM : 0 ≤ M) (ht : 16 ≤ t) :
    primeCountingErrorTerm l A M t + 2 * l * Real.log t ≤
      √t * (l * (4 / 25 * Real.log t + 5 / 2) +
          A * (Real.log t ^ 2 / 25 + 3 / 10 * Real.log t + 13 / 2) + 6 * M) +
        (l + A + M) * (Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) := by
  have htNonneg : 0 ≤ t := by linarith
  have hs0 : 0 ≤ √t := Real.sqrt_nonneg t
  have hSqrtGeFour : 4 ≤ √t := by
    rw [show (4 : ℝ) = √16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ht
  have hss : √t * √t = t := Real.mul_self_sqrt htNonneg
  have hLogTNonneg : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hLogSqrt : Real.log (√t) = Real.log t / 2 := Real.log_sqrt htNonneg
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hLogTwoLt := Real.log_two_lt_d9
  have hLogTwoGt := Real.log_two_gt_d9
  have hLogFour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hLogSplit2 : Real.log (2 * (2 * (√t + 1))) = Real.log 4 + Real.log (√t + 1) := by
    rw [show 2 * (2 * (√t + 1)) = 4 * (√t + 1) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hLogSqrtLe : Real.log (√t + 1) ≤ Real.log t / 2 + 1 / 4 := by
    have h := Real.log_le_sub_one_of_pos (x := (√t + 1) / √t) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), hLogSqrt] at h
    have : (√t + 1) / √t - 1 ≤ 1 / 4 := by
      rw [show (√t + 1) / √t - 1 = 1 / √t by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hLogFourLe : Real.log 4 ≤ Real.log (√t + 1) := Real.log_le_log (by norm_num) (by linarith)
  have hLogLe52 : Real.log (2 * (2 * (√t + 1))) ≤ Real.log t / 2 + 41 / 25 := by
    rw [hLogSplit2]; norm_num at hLogTwoLt; linarith
  have hLogLower10 : 9 / 5 ≤ Real.log (2 * (2 * (√t + 1))) := by
    rw [hLogSplit2]; norm_num at hLogTwoGt; linarith
  have hQ : Real.log ((2 * (2 * (√t + 1)) + 3 / 2) / (2 * Real.pi)) ≤ Real.log t / 2 := by
    rw [← hLogSqrt]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hpi.le hs0]
  have hS : 1 / (2 * (2 * (√t + 1)) + 1 / 2) + 1 / (2 * (2 * (√t + 1)) - 1 / 2) ≤ 4 / 39 := by
    have a1 : 1 / (2 * (2 * (√t + 1)) + 1 / 2) ≤ 1 / (39 / 2) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have a2 : 1 / (2 * (2 * (√t + 1)) - 1 / 2) ≤ 1 / (39 / 2) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hMainBound := auxiliaryLogBound_le_linear l A M (Real.log t) (2 * (√t + 1)) hl hA hM hLogTNonneg hLogLe52 hLogLower10 hQ hS
  have hR : √(t + √t) ≤ √t + 1 / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hP : Real.log (t + √t) ≤ Real.log t + 1 / 4 := by
    have h := Real.log_le_sub_one_of_pos (x := (t + √t) / t) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have : (t + √t) / t - 1 ≤ 1 / 4 := by
      rw [show (t + √t) / t - 1 = √t / t by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hWNonneg18 : 0 ≤ (l * (Real.log t / 2 + 191 / 25) +
      A * (Real.log t ^ 2 / 8 + 23 / 25 * Real.log t + 203 / 10) + M * (841 / 50)) * (100 / 314) := by
    positivity
  have h1 : √(t + √t) * auxiliaryLogBound l A M (2 * (√t + 1)) ≤
      (√t + 1 / 2) * ((l * (Real.log t / 2 + 191 / 25) +
        A * (Real.log t ^ 2 / 8 + 23 / 25 * Real.log t + 203 / 10) + M * (841 / 50)) *
          (100 / 314)) :=
    (mul_le_mul_of_nonneg_left hMainBound (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hR hWNonneg18)
  have h2 : M * Real.log (t + √t) ≤ M * (Real.log t + 1 / 4) := mul_le_mul_of_nonneg_left hP hM
  have h3 : A * Real.log (t + √t) ≤ A * (Real.log t + 1 / 4) := mul_le_mul_of_nonneg_left hP hA
  have hc := numeric_error_combination_le l A M (√t) (Real.log t) hl hA hM hSqrtGeFour hLogTNonneg
  unfold primeCountingErrorTerm
  nlinarith [h1, h2, h3, hc]

end ExplicitEstimates
end Deduction2
