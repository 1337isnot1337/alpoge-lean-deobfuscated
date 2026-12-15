import Mathlib.Tactic.LinearCombination
import RationalAbc.Weights.Basic

/-!
# Harmonic balance for the second certificate family

P.M53904, lines 63–70, has a second conclusion for a family of
certificates. Here m = 2ʰ, T = 4t/log 2, D = 4t(h+3) and i = t.
Then m exp(−D/T) = 1/8 and exp(−i/T) = 2^(−1/4). These parameters
work for every t ≥ 5. The separate dyadic_balance theorem uses
different parameters to obtain the explicit rational abc cutoff.
-/

open Real

namespace RationalAbcReading.WeightedCount

-- Project 11 · P.M35664 · lines 7–32
-- The lower bound γ > 1/2 supplies the constant term.
theorem dyadic_harmonic_lower (h : ℕ) : (h : ℝ) * log 2 + 1 / 2 < harmonic (2 ^ h) := by
  have hγ := eulerMascheroniConstant_lt_eulerMascheroniSeq' (2 ^ h)
  have hEuler := one_half_lt_eulerMascheroniConstant
  simp only [eulerMascheroniSeq', pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq, false_and,
    ite_false] at hγ
  push_cast at hγ
  rw [log_pow] at hγ
  linarith

-- The factors 2ʰ and exp(−h log 2) cancel.
theorem dyadic_exp_factor (h : ℕ) : (2 : ℝ) ^ h * exp (-((h : ℝ) + 3) * log 2) = 1 / 8 := by
  have hExp : (2 : ℝ) ^ h = exp (h * log 2) := by rw [exp_nat_mul, exp_log two_pos]
  have hLogEight : (3 : ℝ) * log 2 = log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  rw [hExp, ← exp_add, show (h : ℝ) * log 2 + -((h : ℝ) + 3) * log 2 = -(3 * log 2) by ring,
    hLogEight, exp_neg, exp_log (by norm_num)]
  norm_num

-- The fourth power of the proposed upper bound is greater than 1/2.
theorem fourth_root_reciprocal_upper : exp (-log 2 / 4) ≤ 0.8409 := by
  have h4 : exp (-log 2 / 4) ^ 4 = 1 / 2 := by
    rw [← exp_nat_mul, show ((4 : ℕ) : ℝ) * (-log 2 / 4) = -log 2 by push_cast; ring, exp_neg,
      exp_log two_pos]
    norm_num
  by_contra! hlt
  have hFourth : (0.8409 : ℝ) ^ 4 < exp (-log 2 / 4) ^ 4 := by gcongr
  rw [h4] at hFourth
  norm_num at hFourth

-- Project 11 · P.M35664 · lines 34–48
-- Apply log x ≤ x − 1 to the reciprocal of 8 times the gap.
theorem log_correction_upper : -log (1 - exp (-log 2 / 4)) ≤ 3 * log 2 - 0.2143 := by
  have ha := fourth_root_reciprocal_upper
  have hu : (0.1591 : ℝ) ≤ 1 - exp (-log 2 / 4) := by linarith
  have hGapPos : 0 < 1 - exp (-log 2 / 4) := by linarith
  have hinv : (8 * (1 - exp (-log 2 / 4)))⁻¹ ≤ (8 * (0.1591 : ℝ))⁻¹ := by gcongr
  have hLogInv := log_le_sub_one_of_pos (inv_pos.mpr (by positivity :
    (0 : ℝ) < 8 * (1 - exp (-log 2 / 4))))
  rw [log_inv, log_mul (by norm_num) hGapPos.ne', show (8 : ℝ) = 2 ^ 3 by norm_num,
    log_pow] at hLogInv
  norm_num at hinv hLogInv ⊢
  linarith

-- After cancellation only t and s = 1/log 2 remain.
private theorem certificate_scale_slack (t s : ℝ) (ht : 5 ≤ t) (hs : 1.44269 ≤ s) :
    5 / 2 * t + 3 / 2 * s + 2 ≤ 2.32145 * t * s := by
  nlinarith [mul_nonneg (sub_nonneg.2 hs) (by linarith : (0 : ℝ) ≤ 2.32145 * t - 3 / 2)]

-- Project 11 · P.M35664 · lines 50–81
-- Keep both estimates linear in t · s, using s · log 2 = 1.
theorem certificate_scale_balance : CertificateScaleBalance := by
  intro h t ht
  have hl : 0 < log 2 := log_pos one_lt_two
  have hLogTwo := log_two_lt_d9
  have htReal : (5 : ℝ) ≤ t := by exact_mod_cast ht
  have hHarmonic := dyadic_harmonic_lower h
  have hCorrection := log_correction_upper
  set ℓ := log 2
  have hD : -((4 * t * (h + 3) : ℕ) : ℝ) / (4 * t / ℓ) = -((h : ℝ) + 3) * ℓ := by
    field_simp; push_cast; ring
  have hi : -((t : ℕ) : ℝ) / (4 * t / ℓ) = -ℓ / 4 := by field_simp
  have hTi : 4 * (t : ℝ) / ℓ / t = 4 / ℓ := by field_simp
  set s := ℓ⁻¹ with hs
  have hInverse : s * ℓ = 1 := inv_mul_cancel₀ hl.ne'
  have hs0 : 1.44269 ≤ s := by
    rw [hs, le_inv_comm₀ (by norm_num) hl]; norm_num at hLogTwo ⊢; linarith
  have hT : 4 * (t : ℝ) / ℓ = 4 * t * s := by rw [hs]; ring
  -- The term 4 t h cancels the dependence on h in the degree.
  have hHarmonicTerm : 4 * t * h + 2 * t * s ≤ 4 * (t : ℝ) * s * (harmonic (2 ^ h) : ℝ) :=
    calc 4 * t * h + 2 * t * s = 4 * (t : ℝ) * s * (h * ℓ + 1 / 2) := by
          linear_combination (-4 * (t : ℝ) * h) * hInverse
      _ ≤ 4 * (t : ℝ) * s * (harmonic (2 ^ h) : ℝ) :=
          mul_le_mul_of_nonneg_left hHarmonic.le (by positivity)
  have hLogTerm : 4 * (t : ℝ) * s * (-log (1 - exp (-ℓ / 4))) ≤ 12 * t - 0.8572 * t * s :=
    calc 4 * (t : ℝ) * s * (-log (1 - exp (-ℓ / 4))) ≤ 4 * (t : ℝ) * s * (3 * ℓ - 0.2143) :=
          mul_le_mul_of_nonneg_left hCorrection (by positivity)
      _ = 12 * t - 0.8572 * t * s := by linear_combination (12 * (t : ℝ)) * hInverse
  unfold HarmonicBalance exponentialTail
  have hExpFactor : ((2 : ℕ) : ℝ) ^ h * exp (-((h : ℝ) + 3) * ℓ) = 1 / 8 := by
    rw [Nat.cast_two]; exact dyadic_exp_factor h
  rw [hD, hi, hTi, hT, Nat.cast_pow, hExpFactor, show 4 / ℓ = 4 * s by ring]
  push_cast
  linarith [certificate_scale_slack t s htReal hs0]

end RationalAbcReading.WeightedCount
