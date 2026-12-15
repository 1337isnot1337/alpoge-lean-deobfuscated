/- Reading edition
Shows that for each dimension n there is an exponent c within the stage bound such that a
level M exists satisfying a logarithmic inequality and the polynomial bound 2Mⁿ ≤
(d+η+s+2)^c.
-/

import Mathlib
import P.AdditionalResults.T.ThetaDenominatorBoundStatements
import P.AdditionalResults.T.TowerBoundsForReciprocalsAndTheta
set_option autoImplicit false

namespace ThetaMatrixArithmetic

private lemma log_two_pow_add_one_le (n : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    Real.log (2 * M ^ n + 1) ≤ 2 + n * M := by
  have hMPos : 0 < M := by linarith
  have hOneLeMPow : (1 : ℝ) ≤ M ^ n := one_le_pow₀ hM
  have h1 : Real.log (2 * M ^ n + 1) ≤ Real.log (3 * M ^ n) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h4 : Real.log M ≤ M := by
    have := Real.log_le_sub_one_of_pos hMPos
    linarith
  have h5 : (n : ℝ) * Real.log M ≤ n * M := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)
  linarith

theorem exists_level_with_polynomial_bound : AuxiliaryLevelParameterExists := by
  intro n R₀ hR hκ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 90 * (2 * 2 ^ n * (n + 1) + 3) + 2 := ⟨_, rfl⟩
  refine ⟨1 + K * n + 3 * n, GrowthBounds.cross_layer_cons_zero hR (by rw [hK]; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | exact GrowthBounds.AbsLe.sqrt_of_le_base (by with_reducible assumption) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound), ?_⟩
  clear hκ hR
  intro d η s hη hs
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * 2 ^ n * d * (n + 2 + η) + 3 := ⟨_, rfl⟩
  have hB0 : 0 ≤ 90 * s * B := by rw [hB]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈90 * s * B⌉₊ + 1 := ⟨_, rfl⟩
  have hMCastEq : (M : ℝ) = ⌈90 * s * B⌉₊ + 1 := by rw [hM]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ M := by
    rw [hMCastEq]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌈90 * s * B⌉₊)]
  have hScaleLeM : 90 * s * B ≤ M := by
    rw [hMCastEq]; linarith [Nat.le_ceil (90 * s * B)]
  have hMLeScaleAddTwo : (M : ℝ) ≤ 90 * s * B + 2 := by
    rw [hMCastEq]; linarith [Nat.ceil_lt_add_one hB0]
  refine ⟨M, by omega, ?_, ?_⟩
  · have hLogEstimate := log_two_pow_add_one_le n hM1
    have hLogThreeLeTwo : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have e2 : (2 + n * M + η : ℝ) ≤ (n + 2 + η) * M := by
      have : η ≤ η * M := by nlinarith
      nlinarith
    have e1 : 2 * 2 ^ n * (d : ℝ) * (Real.log (2 * (M : ℝ) ^ n + 1) + η)
        ≤ 2 * 2 ^ n * d * ((n + 2 + η) * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hMBLeSquareDiv : (M : ℝ) * B ≤ M ^ 2 / (90 * s) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hExprLtMB : 2 * 2 ^ n * (d : ℝ) * ((n + 2 + η) * M) + 2 < M * B := by
      rw [hB]; nlinarith
    linarith
  · obtain ⟨X, hX⟩ : ∃ X : ℝ, X = d + η + s + 2 := ⟨_, rfl⟩
    rw [← hX]
    have hX2 : 2 ≤ X := by rw [hX]; linarith
    have hXNonneg : 0 ≤ X := by linarith
    have hEightLeXCube : 8 ≤ X ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hX2 3
      norm_num at this
      linarith
    have hFourLeXSquare : 4 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hX2 2
      norm_num at this
      linarith
    have a1 : (n : ℝ) + 2 + η ≤ (n + 1) * X := by nlinarith
    have a2 : (d : ℝ) * (n + 2 + η) ≤ X * ((n + 1) * X) :=
      mul_le_mul (by rw [hX]; linarith) a1 (by positivity) hXNonneg
    have hBX : B ≤ (2 * 2 ^ n * (n + 1) + 3) * X ^ 2 := by
      have : 2 * 2 ^ n * ((d : ℝ) * (n + 2 + η)) ≤ 2 * 2 ^ n * (X * ((n + 1) * X)) :=
        mul_le_mul_of_nonneg_left a2 (by positivity)
      rw [hB]; nlinarith
    have hsB : s * B ≤ X * ((2 * 2 ^ n * (n + 1) + 3) * X ^ 2) :=
      mul_le_mul (by rw [hX]; linarith) hBX (by rw [hB]; positivity) hXNonneg
    have hMLeKXCube : (M : ℝ) ≤ K * X ^ 3 := by
      rw [hK]; push_cast; nlinarith
    have hKX : (K : ℝ) ≤ X ^ K := by
      have h1 : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast (Nat.lt_two_pow_self).le
      exact h1.trans (pow_le_pow_left₀ (by norm_num) hX2 K)
    have hMPowLeProd : (M : ℝ) ^ n ≤ (X ^ K) ^ n * (X ^ 3) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hMLeKXCube.trans
        (mul_le_mul_of_nonneg_right hKX (by positivity))) n
    rw [pow_add, pow_add, pow_one, pow_mul, pow_mul]
    have : 0 ≤ (M : ℝ) ^ n := by positivity
    nlinarith

end ThetaMatrixArithmetic
