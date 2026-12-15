/- Reading edition
Derives two conditional denominator support bounds for the j-invariant by reducing both
double exponential prime thresholds to a common estimate valid from 2¹⁶ onward.
-/

module
public import P.Consequences.P.PairedEllipticArithmeticImplications

@[expose] public section

namespace ArithmeticResults

open StatementData Real

private def doubleExponential2 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma hugePrimeThreshold_eq_doubleExponential : hugePrimeThreshold = doubleExponential2 160 := rfl

private lemma secondThreshold_eq_doubleExponential : exceptionalPrimeThreshold = doubleExponential2 2170 := rfl

private lemma two_pow_sixteen_le_doubleExp {k : ℕ} (hk : 4 ≤ k) : 2 ^ 16 ≤ doubleExponential2 k := by
  unfold doubleExponential2
  have h : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  calc (2 : ℕ) ^ 16 = 2 ^ 2 ^ 4 := by norm_num
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h

private lemma eighty_le_log_sq {p : ℕ} (hp : 2 ^ 16 ≤ p) : (80 : ℝ) ≤ log p ^ 2 := by
  have hp' : ((2 : ℝ) ^ 16) ≤ (p : ℝ) := by exact_mod_cast hp
  have hLogPLower : 16 * log 2 ≤ log p := by
    calc 16 * log 2 = log ((2 : ℝ) ^ 16) := by rw [Real.log_pow]; norm_num
      _ ≤ log p := Real.log_le_log (by positivity) hp'
  have h2 := Real.log_two_gt_d9
  have hLogPEleven : (11 : ℝ) ≤ log p := by linarith
  nlinarith

private lemma j_denominator_bound_of_large_prime (hN : EllipticArithmetic.ExplicitExceptionalJRadicalBound) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) {p : ℕ} (hΔ : W.Δ ≠ 0) (hp : p.Prime)
    (hPowSixteenLeP : 2 ^ 16 ≤ p) (hExcludedCase : ¬ GaloisImageContainsSL W p) :
    logDenominatorRadical (jInv2 W) ≤ 2 / (p + 1) * ht (jInv2 W) + log p ^ 2 := by
  have h3 : 3 ≤ p := le_trans (by norm_num) hPowSixteenLeP
  have h := hN F W p hΔ hp h3 hExcludedCase
  have h80 := eighty_le_log_sq hPowSixteenLeP
  simp only [EllipticArithmetic.baseHeightConstant, Nat.cast_ofNat] at h
  linarith

theorem j_denominator_bound_threshold_160 : EllipticArithmeticFirstImplication := by
  intro hN F _ _ W p hΔ hp hPrimeThreshold _ hExcludedCase
  have hPowSixteenLeP : 2 ^ 16 ≤ p := by
    rw [hugePrimeThreshold_eq_doubleExponential] at hPrimeThreshold
    exact le_trans (two_pow_sixteen_le_doubleExp (by norm_num)) hPrimeThreshold
  exact j_denominator_bound_of_large_prime hN W hΔ hp hPowSixteenLeP hExcludedCase

theorem j_denominator_bound_threshold_2170 : EllipticArithmeticSecondImplication := by
  intro hN F _ _ W p hΔ hp hPrimeThreshold _ hExcludedCase
  have hPowSixteenLeP : 2 ^ 16 ≤ p := by
    rw [secondThreshold_eq_doubleExponential] at hPrimeThreshold
    exact le_trans (two_pow_sixteen_le_doubleExp (by norm_num)) hPrimeThreshold
  exact j_denominator_bound_of_large_prime hN W hΔ hp hPowSixteenLeP hExcludedCase

end ArithmeticResults
