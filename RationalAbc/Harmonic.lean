import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# A harmonic estimate for dyadic depths

At depth m = 2^h set T = 20t / log 2, D = 10t(2h + 5) and i = 5t.
The choice of T makes exp(−i/T) the constant y = 2^(−1/4) and
m exp(−D/T) = y^10. The remaining dependence on h is controlled by
the lower bound H_m ≥ log m + 0.5693 for the harmonic sum.
-/

namespace RationalAbcReading

noncomputable section

open Real

-- Project 11 · P.M82031 · lines 11–13
def exponentialTail (m D i : ℕ) (T : ℝ) : ℝ := m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)
def HarmonicBalance (q m D i N : ℕ) (T : ℝ) : Prop :=
  q * (D + i : ℝ) + q * exponentialTail m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)

-- Project 11 · P.M09223 · lines 45–46
def DyadicBalance : Prop := ∀ h t : ℕ, 1000 ≤ t →
  HarmonicBalance 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)

-- Project 11 · P.M12122 · lines 8–119
-- Evaluate the first 63 terms exactly over the rationals.
private lemma harmonic_63_lower : (4.7282 : ℝ) ≤ (harmonic 63 : ℝ) := by
  have h : (47282 / 10000 : ℚ) ≤ harmonic 63 := by
    simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h' : ((47282 / 10000 : ℚ) : ℝ) ≤ (harmonic 63 : ℝ) := Rat.cast_le.mpr h
  push_cast at h'
  linarith

-- Use the two Euler–Mascheroni sequences at 63 and m to pass from
-- the finite computation to a bound uniform in m.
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

-- Since (0.159)³ ≥ 2⁻⁸, taking logs gives the factor 8/3.
private lemma logarithmic_correction_bound :
    -Real.log (1 - Real.exp (-Real.log 2 / 4)) ≤ 8 / 3 * Real.log 2 := by
  obtain ⟨hpos, -, hle⟩ := inverse_fourth_root_two_bounds
  set y := Real.exp (-Real.log 2 / 4)
  have hb : (0.159 : ℝ) ≤ 1 - y := by linarith
  have hLogLower : Real.log 0.159 ≤ Real.log (1 - y) := Real.log_le_log (by norm_num) hb
  have hc : (1 / 256 : ℝ) ≤ 0.159 ^ 3 := by norm_num
  have hl : Real.log (1 / 256) ≤ Real.log ((0.159 : ℝ) ^ 3) := Real.log_le_log (by norm_num) hc
  rw [Real.log_pow, one_div, Real.log_inv, show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow] at hl
  push_cast at hl
  linarith

-- The harmonic contribution supplies a term 20 · t · h, which cancels
-- the h-dependent part of the required inequality.
theorem dyadic_balance : DyadicBalance := by
  intro h t ht
  obtain ⟨hy0, hyFourth, hyUpper⟩ := inverse_fourth_root_two_bounds
  have hX := logarithmic_correction_bound
  set y := Real.exp (-Real.log 2 / 4) with hy
  set L := Real.log 2 with hL
  have hLogTwoLower : 0.6931471803 < L := Real.log_two_gt_d9
  have hLogTwoUpper : L < 0.6931471808 := Real.log_two_lt_d9
  have htReal : (1000 : ℝ) ≤ t := by exact_mod_cast ht
  set T : ℝ := 20 * t / L with hT
  have hTemperature : T * L = 20 * t := by rw [hT]; field_simp
  have hTPos : 0 < T := by positivity
  have hH : (h : ℝ) * L + 0.5693 ≤ (harmonic (2 ^ h) : ℝ) := by
    have := harmonic_ge_log_add (2 ^ h) Nat.one_le_two_pow
    push_cast at this
    rwa [Real.log_pow] at this
  have hi : Real.exp (-((5 * t : ℕ) : ℝ) / T) = y := by
    rw [hy]; congr 1; push_cast; rw [hT]; field_simp; ring
  -- The factor 2^h cancels y^(4h) because y^4 = 1/2.
  have hD : ((2 ^ h : ℕ) : ℝ) * Real.exp (-((10 * t * (2 * h + 5) : ℕ) : ℝ) / T) = y ^ 10 := by
    have e1 : -((10 * t * (2 * h + 5) : ℕ) : ℝ) / T = ((4 * h + 10 : ℕ) : ℝ) * (-L / 4) := by
      push_cast; rw [hT]; field_simp; ring
    rw [e1, Real.exp_nat_mul, ← hy, pow_add, pow_mul, hyFourth]
    push_cast
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have hTi : T / ((5 * t : ℕ) : ℝ) = 4 / L := by
    push_cast; rw [hT]; field_simp; ring
  unfold HarmonicBalance exponentialTail
  rw [← mul_assoc, hD, hi, hTi]
  set X := -Real.log (1 - y)
  set harmonicDepth := (harmonic (2 ^ h) : ℝ)
  have hLogTerm : -T * Real.log (1 - y) ≤ 160 * t / 3 := by
    have : T * X ≤ T * (8 / 3 * L) := mul_le_mul_of_nonneg_left hX hTPos.le
    have e : -T * Real.log (1 - y) = T * X := by ring
    rw [e]; nlinarith
  have hHarmonicTerm : 20 * t * h + 20 * t * 0.5693 / L ≤ T * harmonicDepth := by
    have : T * ((h : ℝ) * L + 0.5693) ≤ T * harmonicDepth := mul_le_mul_of_nonneg_left hH hTPos.le
    have e : T * ((h : ℝ) * L + 0.5693) = 20 * t * h + 20 * t * 0.5693 / L := by
      rw [hT]; field_simp
    linarith
  have hyTenthUpper : y ^ 10 ≤ 0.17683 := by
    have e : y ^ 10 = y ^ 2 / 4 := by
      have : y ^ 10 = (y ^ 4) ^ 2 * y ^ 2 := by ring
      rw [this, hyFourth]; ring
    rw [e]
    have : y ^ 2 ≤ 0.841 ^ 2 := by gcongr
    linarith
  have hyTenthNonneg : 0 ≤ y ^ 10 := by positivity
  have hu : 4 / L ≤ 5.78 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hcu : 16.42 * t ≤ 20 * t * 0.5693 / L := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hTail : y ^ 10 * (-T * Real.log (1 - y) + 4 / L) ≤ 0.17683 * (160 * t / 3 + 5.78) := by
    apply mul_le_mul hyTenthUpper (by linarith) _ (by norm_num)
    have : 0 ≤ X := by
      have : Real.log (1 - y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      simp only [X]; linarith
    have : 0 < 4 / L := by positivity
    nlinarith
  -- Clear the casts and combine the bounds for the tail and harmonic sum.
  push_cast
  nlinarith

end

end RationalAbcReading
