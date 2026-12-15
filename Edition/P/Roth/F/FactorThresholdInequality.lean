/- Reading edition
Proves the algebraic threshold inequality bounding the scaled auxiliary parameter
combination in terms of the leading and gap quantities.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

namespace ArithmeticCore.Roth2

theorem factor_threshold_inequality : factorThresholdInequality := by
  intro d K e t₀ k κ β η s L M upperL G hKePos hs hsPos4 hEtaSmall hEtaLe hL hMNonneg2 hM ht₀ hParam hlu hG hκ
  have hKeReal : (0 : ℝ) < (K : ℝ) + e := by exact_mod_cast hKePos
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have ht : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have hT0Sub2 : (0 : ℝ) ≤ (t₀ : ℝ) - 2 := by linarith
  have hKeS : ((K : ℝ) + e) * s = 1 := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hKEtaLe : (K : ℝ) * η ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hEtaLe hK0, mul_nonneg he0 hs0]
  have hMainIneq : 0 ≤ -((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
      ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k := by
    nlinarith [mul_nonneg hT0Sub2 (mul_nonneg hs0 hdNonneg), sub_nonneg.2 hM, mul_nonneg hT0Sub2 (sub_nonneg.2 hEtaSmall)]
  have hScaleEq : (1 + s) * ((K : ℝ) + e) * L = ((K : ℝ) + e + 1) * L := by linear_combination L * hKeS
  have hKLe : (K : ℝ) * ((1 - η) * L) ≤ K * upperL := mul_le_mul_of_nonneg_left hlu hK0
  have hG' : ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L) ≤ ((t₀ : ℝ) - 2) * G :=
    mul_le_mul_of_nonneg_left hG hT0Sub2
  have key : (K : ℝ) * upperL + ((t₀ : ℝ) - 2) * G - ((1 + s) * ((K : ℝ) + e) * L -
      ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k) =
      L * (-((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
        ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k) +
      ((K : ℝ) * upperL - K * ((1 - η) * L)) + (((t₀ : ℝ) - 2) * G - ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L)) +
      (((K : ℝ) + e + 1) * L - (1 + s) * ((K : ℝ) + e) * L) := by
    ring
  nlinarith [mul_nonneg hL hMainIneq]

end ArithmeticCore.Roth2
