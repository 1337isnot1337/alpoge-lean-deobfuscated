/- Reading edition
Uses gaps between dyadic exponents to establish successive modulus ratios of at least T¹⁰
and lower bounds involving Y and hT.
-/

module
public import P.Zeta.I.IterationParametersAndErrorTerms
public import P.Zeta.I.IterationScaleGrowthBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7

theorem two_pow_mul_ten_pow_le_of_gap {a b n : ℕ} {T : ℝ} (hab : a + n ≤ b) (hT : T ^ 10 ≤ (2 : ℝ) ^ n) :
    (2 : ℝ) ^ a * T ^ 10 ≤ 2 ^ b := by
  calc (2 : ℝ) ^ a * T ^ 10 ≤ 2 ^ a * 2 ^ n := by gcongr
    _ = 2 ^ (a + n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem iteration_dyadic_modulus_bounds : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ threshold10 : ℕ, ∀ weight9 : ℕ, threshold10 ≤ weight9 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), IterationInputBounds C cp ϑ A₁ a x η n m L side →
    ∀ (fixedBound A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (indexType2 upperScale xThird xFinal : ℝ),
    ParameterIdentities C cp A₁ a x η n m side fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal →
    ∀ (T h Y E ρ o ε U δ : ℝ), AmbientScaleBounds weight9 B x a n T h Y E ρ o ε U δ →
      ((2 : ℝ) ^ e₁ * T ^ 10 ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ eq₂ * T ^ 10 ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ e₁) ∧
      ((2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ eq₂) ∧
      ((2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ e₁') ∧
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃) ∧
      (eq' ≤ eq₂ + n) ∧
      ((2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ eq₂) ∧
      (Y ^ n * (h * T) ^ c ≤ 2 ^ e₃) := by
  intro C cp ϑ A₁ a c
  refine ⟨c + 10, fun weight9 hExponentLower B => ?_⟩
  by_cases hThetaPos10 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.thetaPos hThetaPos10⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 20 * (|B| + (logTwoCeilMargin C : ℝ) + 10) := ⟨_, rfl⟩
  obtain ⟨x₀, hx₀⟩ := eventual_log_power_bounds K ϑ hThetaPos10
  refine ⟨x₀, fun x hx η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal hw
    T h Y E ρ o ε U δ hW => ?_⟩
  obtain ⟨hXLower, hKLeLogX, -⟩ := hx₀ x hx
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have hSlotCountNonneg : (0 : ℝ) ≤ logTwoCeilMargin C := Nat.cast_nonneg _
  have hNCastNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e₃ := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ side := Nat.cast_nonneg _
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hOneLeLogX : 1 ≤ Real.log x := le_trans hK1 hKLeLogX
  have hx1 : 1 ≤ x := h0.oneLeX
  have hLogXLeSixth : Real.log x ≤ Real.log x ^ 6 := le_self_pow₀ hOneLeLogX (by norm_num)
  have hLogXLeCube : Real.log x ≤ Real.log x ^ 3 := le_self_pow₀ hOneLeLogX (by norm_num)
  have hn_ge : K * Real.log x ^ 6 ≤ n := le_trans hXLower h0.hNBound5
  have hKLogLeN : K * Real.log x ≤ n :=
    le_trans (mul_le_mul_of_nonneg_left hLogXLeSixth (by linarith)) hn_ge
  have hTwentyLe2 : 20 * (|B| * Real.log x) ≤ K * Real.log x := by
    rw [hK]; nlinarith
  have hn1 : (1 : ℝ) ≤ n := by nlinarith
  have hOneLeT : 1 ≤ T := le_trans (one_le_pow₀ hx1) hW.hundred_le_T
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) hW.hPowLeH
  have hTPos : 0 < T := by linarith
  have hOneLeHT : 1 ≤ h * T := by nlinarith
  have hHTPos : 0 < h * T := by linarith
  have hLogHTNonneg : 0 ≤ Real.log (h * T) := Real.log_nonneg hOneLeHT
  have hLogTLeLogHT : Real.log T ≤ Real.log (h * T) := Real.log_le_log hTPos (by nlinarith)
  have hCastExponentLower : (c : ℝ) + 10 ≤ weight9 := by exact_mod_cast hExponentLower
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hβ : (weight9 : ℝ) * Real.log (h * T) ≤ B * Real.log x := hW.betaLogLe
  have hBLogLeAbsBLog : B * Real.log x ≤ |B| * Real.log x :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have hHalfLtLogTwo : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hTenLogHTLe : (10 : ℝ) * Real.log (h * T) ≤ weight9 * Real.log (h * T) :=
    mul_le_mul_of_nonneg_right (by linarith) hLogHTNonneg
  have hcc : (c : ℝ) * Real.log (h * T) ≤ weight9 * Real.log (h * T) :=
    mul_le_mul_of_nonneg_right (by linarith) hLogHTNonneg
  have hn2 : (n : ℝ) / 2 ≤ n * Real.log 2 := by nlinarith
  have hTTenthLeTwoPowN : T ^ 10 ≤ (2 : ℝ) ^ n := by
    rw [← Real.log_le_log_iff (pow_pos hTPos _) (pow_pos two_pos _), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hThreeLeSlotCount : 3 ≤ logTwoCeilMargin C := by show 3 ≤ ⌈Real.logb 2 C⌉₊ + 3; omega
  have hSlotLe : (logTwoCeilMargin C : ℝ) + 6 ≤ Real.log x ^ 3 / 2 := by rw [hK] at hKLeLogX; linarith
  have hSlotProductLeHalfSide : ((logTwoCeilMargin C : ℝ) + 6) * n ≤ side / 2 := by
    have := mul_le_mul_of_nonneg_right hSlotLe hNCastNonneg
    have hs := h0.sideLower
    linarith
  have hSlotSumLeSide : logTwoCeilMargin C * n + 6 * n ≤ side := by
    have : ((logTwoCeilMargin C * n + 6 * n : ℕ) : ℝ) ≤ side := by push_cast; linarith
    exact_mod_cast this
  have hnp : n ≤ logTwoCeilMargin C * n := Nat.le_mul_of_pos_left n (by omega)
  have key : e₁ + n ≤ eq' ∧ eq₂ + n ≤ eq' ∧ e₁' + n ≤ e₁ ∧ e₁' + n ≤ eq₂ ∧ e₃ + n ≤ e₁' ∧
      eq' ≤ eq₂ + n ∧ e₃ + n ≤ eq₂ ∧ e₃ + 6 * n + logTwoCeilMargin C * n = side := by
    have h1 := hw.eq_eq
    have h2 := hw.hEOneEq
    have h3 := hw.eqTwoEq
    have h4 := hw.eOnePrimeEq
    have h5 := hw.eThreeEq
    generalize logTwoCeilMargin C * n = p at h2 hSlotSumLeSide hnp ⊢
    omega
  obtain ⟨hKeyBounds, hKAddTwo, hLower2, hFirstTerm, hMulLe, hLeMulLeft, hSideBound, hSideEq⟩ := key
  have hHalfNLogCubeLeEThree : (n : ℝ) * Real.log x ^ 3 / 2 ≤ e₃ := by
    have hCastSumEqSide : ((e₃ + 6 * n + logTwoCeilMargin C * n : ℕ) : ℝ) = side := by rw [hSideEq]
    push_cast at hCastSumEqSide
    have hs := h0.sideLower
    linarith
  have hOneLeY : 1 ≤ Y := hW.oneLeY
  have hYPos : 0 < Y := by linarith
  have hLogYNonneg : 0 ≤ Real.log Y := Real.log_nonneg hOneLeY
  have hLogYLeAbsBLogX : Real.log Y ≤ |B| * Real.log x := le_trans hW.hLogBound18 hBLogLeAbsBLog
  have hYTriplePowMulLe : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃ := by
    rw [← Real.log_le_log_iff (mul_pos (pow_pos hYPos _) (pow_pos hHTPos _)) (pow_pos two_pos _),
      Real.log_mul (pow_pos hYPos _).ne' (pow_pos hHTPos _).ne', Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have a1 : 20 * |B| ≤ Real.log x := by rw [hK] at hKLeLogX; linarith
    have a2 : 20 * |B| * Real.log x ≤ Real.log x * Real.log x :=
      mul_le_mul_of_nonneg_right a1 (by linarith)
    have a3 : Real.log x * Real.log x ≤ Real.log x ^ 3 := by nlinarith
    have hAbsLogNonneg2 : 0 ≤ |B| * Real.log x := mul_nonneg hB0 (by linarith)
    have hAbsBLogLeCube : 16 * |B| * Real.log x ≤ Real.log x ^ 3 := by linarith
    have hAbsBLogMulNLeCubeMulN : 16 * |B| * Real.log x * n ≤ Real.log x ^ 3 * n :=
      mul_le_mul_of_nonneg_right hAbsBLogLeCube hNCastNonneg
    have hEThreeHalfLeLogTwo : (e₃ : ℝ) * (1 / 2) ≤ e₃ * Real.log 2 := mul_le_mul_of_nonneg_left hHalfLtLogTwo.le he0
    have hOneMulLeNMul : 1 * (|B| * Real.log x) ≤ n * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_right hn1 hAbsLogNonneg2
    have a7 : 3 * n * Real.log Y ≤ 3 * n * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left hLogYLeAbsBLogX (by linarith)
    linarith
  have hYPowMulLe : Y ^ n * (h * T) ^ c ≤ 2 ^ e₃ := by
    refine le_trans ?_ hYTriplePowMulLe
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeY (by omega)) (pow_nonneg hHTPos.le _)
  exact ⟨two_pow_mul_ten_pow_le_of_gap hKeyBounds hTTenthLeTwoPowN, two_pow_mul_ten_pow_le_of_gap hKAddTwo hTTenthLeTwoPowN, two_pow_mul_ten_pow_le_of_gap hLower2 hTTenthLeTwoPowN,
    two_pow_mul_ten_pow_le_of_gap hFirstTerm hTTenthLeTwoPowN, two_pow_mul_ten_pow_le_of_gap hMulLe hTTenthLeTwoPowN, hYTriplePowMulLe, hLeMulLeft,
    two_pow_mul_ten_pow_le_of_gap hSideBound hTTenthLeTwoPowN, hYPowMulLe⟩

end ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7
