/- Reading edition
Derives the dyadic balance estimate using a lower bound for harmonic numbers and explicit
bounds on the fourth root of one half.
-/

import P.Abc.P.ParameterChoiceExports

namespace ArithBounds.Abc.TwoStageMethod
open ArithmeticCore

open Real

private lemma harmonic_63_lower : (4.7282 : ℝ) ≤ (harmonic 63 : ℝ) := by
  have h : (47282 / 10000 : ℚ) ≤ harmonic 63 := by
    simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h' : ((47282 / 10000 : ℚ) : ℝ) ≤ (harmonic 63 : ℝ) := Rat.cast_le.mpr h
  push_cast at h'
  linarith

private lemma harmonic_ge_log_add (m : ℕ) (hm : 1 ≤ m) :
    Real.log m + 0.5693 ≤ (harmonic m : ℝ) := by
  have h1 := eulerMascheroniSeq_lt_eulerMascheroniSeq' 63 m
  have h2 : eulerMascheroniSeq' m = (harmonic m : ℝ) - Real.log m := by
    simp [eulerMascheroniSeq', show m ≠ 0 by omega]
  have h3 : eulerMascheroniSeq 63 = (harmonic 63 : ℝ) - 6 * Real.log 2 := by
    rw [eulerMascheroniSeq]
    have : ((63 : ℕ) : ℝ) + 1 = 2 ^ 6 := by norm_num
    rw [this, Real.log_pow]
    norm_num
  have h4 := harmonic_63_lower
  have h5 := Real.log_two_lt_d9
  linarith

private lemma inverse_fourth_root_two_bounds :
    0 < Real.exp (-Real.log 2 / 4) ∧ Real.exp (-Real.log 2 / 4) ^ 4 = 1 / 2 ∧
      Real.exp (-Real.log 2 / 4) ≤ 0.841 := by
  set y := Real.exp (-Real.log 2 / 4) with hy
  have hpos : 0 < y := Real.exp_pos _
  have h4 : y ^ 4 = 1 / 2 := by
    rw [hy, ← Real.exp_nat_mul]
    have : ((4 : ℕ) : ℝ) * (-Real.log 2 / 4) = -Real.log 2 := by push_cast; ring
    rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨hpos, h4, ?_⟩
  by_contra hlt
  replace hlt := not_le.mp hlt
  have : (0.841 : ℝ) ^ 4 < y ^ 4 := by gcongr
  rw [h4] at this
  norm_num at this

private lemma logarithmic_correction_bound :
    -Real.log (1 - Real.exp (-Real.log 2 / 4)) ≤ 8 / 3 * Real.log 2 := by
  obtain ⟨hpos, -, hle⟩ := inverse_fourth_root_two_bounds
  set y := Real.exp (-Real.log 2 / 4)
  have hb : (0.159 : ℝ) ≤ 1 - y := by linarith
  have hLogLe : Real.log 0.159 ≤ Real.log (1 - y) := Real.log_le_log (by norm_num) hb
  have hc : (1 / 256 : ℝ) ≤ 0.159 ^ 3 := by norm_num
  have hl : Real.log (1 / 256) ≤ Real.log ((0.159 : ℝ) ^ 3) := Real.log_le_log (by norm_num) hc
  rw [Real.log_pow, one_div, Real.log_inv, show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow] at hl
  push_cast at hl
  linarith

theorem dyadic_balance : DyadicBalance := by
  intro h t ht
  obtain ⟨hy0, hyFourthEqHalf, hyLePoint841⟩ := inverse_fourth_root_two_bounds
  have hX := logarithmic_correction_bound
  set y := Real.exp (-Real.log 2 / 4) with hy
  set L := Real.log 2 with hL
  have hLogTwoGt : 0.6931471803 < L := Real.log_two_gt_d9
  have hLogTwoLt : L < 0.6931471808 := Real.log_two_lt_d9
  have htGe : (1000 : ℝ) ≤ t := by exact_mod_cast ht
  set T : ℝ := 20 * t / L with hT
  have hTMul : T * L = 20 * t := by rw [hT]; field_simp
  have hTPos : 0 < T := by positivity
  have hH : (h : ℝ) * L + 0.5693 ≤ (harmonic (2 ^ h) : ℝ) := by
    have := harmonic_ge_log_add (2 ^ h) Nat.one_le_two_pow
    push_cast at this
    rwa [Real.log_pow] at this
  have hi : Real.exp (-((5 * t : ℕ) : ℝ) / T) = y := by
    rw [hy]; congr 1; push_cast; rw [hT]; field_simp; ring
  have hD : ((2 ^ h : ℕ) : ℝ) * Real.exp (-((10 * t * (2 * h + 5) : ℕ) : ℝ) / T) = y ^ 10 := by
    have e1 : -((10 * t * (2 * h + 5) : ℕ) : ℝ) / T = ((4 * h + 10 : ℕ) : ℝ) * (-L / 4) := by
      push_cast; rw [hT]; field_simp; ring
    rw [e1, Real.exp_nat_mul, ← hy, pow_add, pow_mul, hyFourthEqHalf]
    push_cast
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have hTi : T / ((5 * t : ℕ) : ℝ) = 4 / L := by
    push_cast; rw [hT]; field_simp; ring
  unfold AuxiliaryPolynomials.HarmonicDegreeBound AuxiliaryPolynomials.exponentialTail
  rw [← mul_assoc, hD, hi, hTi]
  set X := -Real.log (1 - y)
  set harmonicVal := (harmonic (2 ^ h) : ℝ)
  have hLogCorrectionUpper : -T * Real.log (1 - y) ≤ 160 * t / 3 := by
    have : T * X ≤ T * (8 / 3 * L) := mul_le_mul_of_nonneg_left hX hTPos.le
    have e : -T * Real.log (1 - y) = T * X := by ring
    rw [e]; nlinarith
  have hScaledHarmonicLower : 20 * t * h + 20 * t * 0.5693 / L ≤ T * harmonicVal := by
    have : T * ((h : ℝ) * L + 0.5693) ≤ T * harmonicVal := mul_le_mul_of_nonneg_left hH hTPos.le
    have e : T * ((h : ℝ) * L + 0.5693) = 20 * t * h + 20 * t * 0.5693 / L := by
      rw [hT]; field_simp
    linarith
  have hyPowLe : y ^ 10 ≤ 0.17683 := by
    have e : y ^ 10 = y ^ 2 / 4 := by
      have : y ^ 10 = (y ^ 4) ^ 2 * y ^ 2 := by ring
      rw [this, hyFourthEqHalf]; ring
    rw [e]
    have : y ^ 2 ≤ 0.841 ^ 2 := by gcongr
    linarith
  have hyPowNonneg : 0 ≤ y ^ 10 := by positivity
  have hu : 4 / L ≤ 5.78 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hcu : 16.42 * t ≤ 20 * t * 0.5693 / L := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hExponentialTailUpper : y ^ 10 * (-T * Real.log (1 - y) + 4 / L) ≤ 0.17683 * (160 * t / 3 + 5.78) := by
    apply mul_le_mul hyPowLe (by linarith) _ (by norm_num)
    have : 0 ≤ X := by
      have : Real.log (1 - y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      simp only [X]; linarith
    have : 0 < 4 / L := by positivity
    nlinarith
  push_cast
  nlinarith

end ArithBounds.Abc.TwoStageMethod
