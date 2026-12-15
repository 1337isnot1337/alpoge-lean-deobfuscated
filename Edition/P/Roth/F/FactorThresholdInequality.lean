/- Reading edition
Proves the algebraic threshold inequality bounding the scaled auxiliary parameter
combination in terms of the leading and gap quantities.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

namespace ArithmeticCore.Roth2

theorem factor_threshold_inequality : factorThresholdInequality := by
  intro d K e t₀ k κ β η s L M hLabelCoord G hHeightPos3 hs hsPos4 hEtaSmall4 hEtaLe4 hL hMNonneg2 hM ht₀ hParam8 hlu hG hκ
  have hCastBound : (0 : ℝ) < (K : ℝ) + e := by exact_mod_cast hHeightPos3
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have ht : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have hT0 : (0 : ℝ) ≤ (t₀ : ℝ) - 2 := by linarith
  have hKeS : ((K : ℝ) + e) * s = 1 := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hKEta : (K : ℝ) * η ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hEtaLe4 hK0, mul_nonneg he0 hs0]
  have hGapLe : 0 ≤ -((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
      ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k := by
    nlinarith [mul_nonneg hT0 (mul_nonneg hs0 hdNonneg), sub_nonneg.2 hM, mul_nonneg hT0 (sub_nonneg.2 hEtaSmall4)]
  have hOneLe34 : (1 + s) * ((K : ℝ) + e) * L = ((K : ℝ) + e + 1) * L := by linear_combination L * hKeS
  have hScaleLe18 : (K : ℝ) * ((1 - η) * L) ≤ K * hLabelCoord := mul_le_mul_of_nonneg_left hlu hK0
  have hG' : ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L) ≤ ((t₀ : ℝ) - 2) * G :=
    mul_le_mul_of_nonneg_left hG hT0
  have key : (K : ℝ) * hLabelCoord + ((t₀ : ℝ) - 2) * G - ((1 + s) * ((K : ℝ) + e) * L -
      ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k) =
      L * (-((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
        ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k) +
      ((K : ℝ) * hLabelCoord - K * ((1 - η) * L)) + (((t₀ : ℝ) - 2) * G - ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L)) +
      (((K : ℝ) + e + 1) * L - (1 + s) * ((K : ℝ) + e) * L) := by
    ring
  nlinarith [mul_nonneg hL hGapLe]

end ArithmeticCore.Roth2
