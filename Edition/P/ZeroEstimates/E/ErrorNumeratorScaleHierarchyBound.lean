/- Reading edition
Bounds a rational-logarithmic error expression in terms of a scale parameter times the
fortieth power of a logarithmic bound under hierarchical polynomial parameter
inequalities.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace ZeroEstimates

theorem error_quotient_le_mul_pow_forty {S L l a lq k R : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (hLPowLe2 : L ^ 40 ≤ S) (hl : S ^ 60 ≤ l)
    (hLogLLe : Real.log l ≤ L) (ha0 : 0 ≤ a) (ha : a ≤ 4 * S ^ (-(1 / 2) : ℝ)) (hQNonneg2 : 0 ≤ lq)
    (hq : lq ≤ S ^ (1 / 4 : ℝ)) (hThreeLeK : 3 ≤ k) (hkLeLSq : k ≤ L ^ 2) (hR1 : 1 ≤ R) (hR : R ≤ 100 * l * L ^ 2 + 4) :
    (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) + 2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) /
      (k * l) ≤ l * L ^ 40 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hSLeSmallL : S ≤ l := le_trans (le_self_pow₀ hS1 (by norm_num)) hl
  have hSmallLPos : 0 < l := by linarith
  have hLPos : 0 < L := by linarith
  have hkPos : 0 < k := by linarith
  have hRPos : 0 < R := by linarith
  have hFourthRootSLeS : S ^ (1 / 4 : ℝ) ≤ S := by
    have h := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    simpa using h
  have hneg : S ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  have hPowProductLeOne : S ^ (1 / 4 : ℝ) * S ^ (-(1 / 2) : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hS0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  have hq4 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg hS0.le _
  have hLqProductLeEightL : lq * (l * a + 4) ≤ 8 * l := by
    have h1 : lq * a ≤ 4 := by
      calc lq * a ≤ S ^ (1 / 4 : ℝ) * (4 * S ^ (-(1 / 2) : ℝ)) := mul_le_mul hq ha ha0 hq4
        _ = 4 * (S ^ (1 / 4 : ℝ) * S ^ (-(1 / 2) : ℝ)) := by ring
        _ ≤ 4 := by linarith
    have h2 : lq ≤ l := by linarith
    nlinarith
  have ha4 : a ≤ 4 := by linarith
  have hFourLeSmallL : 4 ≤ l := by linarith
  have hsum : l + l * a + 4 ≤ 6 * l := by nlinarith
  have hLaAddFourNonneg : 0 ≤ l * a + 4 := by positivity
  have hLqProductBound : lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) ≤ 960 * k ^ 2 * l ^ 2 := by
    have e : lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) =
        20 * k ^ 2 * (lq * (l * a + 4)) * (l + l * a + 4) := by ring
    rw [e]
    calc 20 * k ^ 2 * (lq * (l * a + 4)) * (l + l * a + 4) ≤ 20 * k ^ 2 * (8 * l) * (6 * l) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLqProductLeEightL (by positivity)) hsum (by positivity)
            (by positivity)
      _ = 960 * k ^ 2 * l ^ 2 := by ring
  have hkSqLeLFourth : k ^ 2 ≤ L ^ 4 := by
    calc k ^ 2 ≤ (L ^ 2) ^ 2 := pow_le_pow_left₀ hkPos.le hkLeLSq 2
      _ = L ^ 4 := by ring
  have hL2 : 4 ≤ L ^ 2 := by nlinarith
  have hSixteenLeLMulLSq : 16 ≤ l * L ^ 2 := by nlinarith
  have hR' : R ≤ 104 * l * L ^ 2 := by nlinarith
  have hRSqBound : R ^ 2 ≤ 10816 * l ^ 2 * L ^ 4 := by
    calc R ^ 2 ≤ (104 * l * L ^ 2) ^ 2 := pow_le_pow_left₀ hRPos.le hR' 2
      _ = 10816 * l ^ 2 * L ^ 4 := by ring
  have hFourSixteenLeLNinth : (416 : ℝ) ≤ L ^ 9 := by
    calc (416 : ℝ) ≤ 2 ^ 9 := by norm_num
      _ ≤ L ^ 9 := pow_le_pow_left₀ (by norm_num) hL 9
  have hX : 4 * k ^ 2 * R ≤ l * L ^ 15 := by
    calc 4 * k ^ 2 * R ≤ 4 * L ^ 4 * (104 * l * L ^ 2) :=
          mul_le_mul (by linarith) hR' hRPos.le (by positivity)
      _ = 416 * (l * L ^ 6) := by ring
      _ ≤ L ^ 9 * (l * L ^ 6) := mul_le_mul_of_nonneg_right hFourSixteenLeLNinth (by positivity)
      _ = l * L ^ 15 := by ring
  have hFourKSqRPos : 0 < 4 * k ^ 2 * R := by positivity
  have hLogFourKSqRBound : Real.log (4 * k ^ 2 * R) ≤ 16 * L := by
    calc Real.log (4 * k ^ 2 * R) ≤ Real.log (l * L ^ 15) := Real.log_le_log hFourKSqRPos hX
      _ = Real.log l + 15 * Real.log L := by
          rw [Real.log_mul hSmallLPos.ne' (by positivity), Real.log_pow]
          push_cast
          ring
      _ ≤ L + 15 * L := by
          have h := Real.log_le_sub_one_of_pos hLPos
          linarith
      _ = 16 * L := by ring
  have hNineLeKSq : 9 ≤ k ^ 2 := by nlinarith
  have hLogFourKSqRNonneg : 0 ≤ Real.log (4 * k ^ 2 * R) := Real.log_nonneg (by nlinarith)
  have hLogProductBound : 2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R) ≤ k * (346112000 * l ^ 2 * L ^ 9) := by
    calc 2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R) =
          2000 * k * k ^ 2 * R ^ 2 * Real.log (4 * k ^ 2 * R) := by ring
      _ ≤ 2000 * k * L ^ 4 * (10816 * l ^ 2 * L ^ 4) * (16 * L) := by gcongr
      _ = k * (346112000 * l ^ 2 * L ^ 9) := by ring
  have hKLeLNine : k ≤ L ^ 9 := le_trans hkLeLSq (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hKSqLSqBound : 960 * k ^ 2 * l ^ 2 ≤ k * (960 * l ^ 2 * L ^ 9) := by
    calc 960 * k ^ 2 * l ^ 2 = k * (960 * l ^ 2 * k) := by ring
      _ ≤ k * (960 * l ^ 2 * L ^ 9) := by gcongr
  have hConstantLeLPow : (346112960 : ℝ) ≤ L ^ 31 := by
    calc (346112960 : ℝ) ≤ 2 ^ 31 := by norm_num
      _ ≤ L ^ 31 := pow_le_pow_left₀ (by norm_num) hL 31
  have hfin : k * (346112960 * l ^ 2 * L ^ 9) ≤ l * L ^ 40 * (k * l) := by
    calc k * (346112960 * l ^ 2 * L ^ 9) ≤ k * (L ^ 31 * l ^ 2 * L ^ 9) := by gcongr
      _ = l * L ^ 40 * (k * l) := by ring
  rw [div_le_iff₀ (by positivity)]
  linarith [hLqProductBound, hLogProductBound, hKSqLSqBound, hfin]

end ZeroEstimates
