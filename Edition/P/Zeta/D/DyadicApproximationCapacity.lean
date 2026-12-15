/- Reading edition
Combines exponential and logarithmic estimates to bound approximation factors by dyadic
moduli and η by the inverse cube of a logarithmic scale.
-/

module
public import P.Zeta.I.IterationScaleGrowthBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7.DyadicCapacity

theorem two_pow_eq_exp_mul_log_two (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log two_pos]

theorem nat_cast_add_one_le_two_pow2 (k : ℕ) : (k : ℝ) + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith

theorem pow_le_exp_mul_of_le_exp {y b : ℝ} (hy : 0 ≤ y) (hyb : y ≤ Real.exp b) (k : ℕ) :
    y ^ k ≤ Real.exp (k * b) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hy hyb k

theorem le_exp_of_log_le2 {y b : ℝ} (hy : 0 < y) (h : Real.log y ≤ b) : y ≤ Real.exp b := by
  rw [← Real.exp_log hy]
  exact Real.exp_le_exp.mpr h

theorem scaleEta_pos_le_one {η s x : ℝ} (hs : 0 < s) (hsx : s ≤ x) (hx : 1 ≤ x) (hη : η ≤ x ^ (-(4 : ℝ))) :
    η ≤ s ^ (-3 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h4 : x ^ (-(4 : ℝ)) = (x ^ (4 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : s ^ (-3 : ℝ) = (s ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
  rw [h3]
  refine hη.trans ?_
  rw [h4]
  apply inv_anti₀ (pow_pos hs 3)
  calc s ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hs.le hsx 3
    _ ≤ x ^ 4 := pow_le_pow_right₀ hx (by norm_num)

end ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7.DyadicCapacity

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7

set_option maxHeartbeats 800000 in
open DyadicCapacity in
theorem iteration_dyadic_capacity_bounds : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ threshold6 : ℕ, ∀ weight9 : ℕ, threshold6 ≤ weight9 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), IterationInputBounds C cp ϑ A₁ a x η n m L side →
    ∀ (fixedBound A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (indexType2 upperScale xThird xFinal : ℝ),
    ParameterIdentities C cp A₁ a x η n m side fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal →
    ∀ (T h Y E ρ o ε U δ : ℝ), AmbientScaleBounds weight9 B x a n T h Y E ρ o ε U δ →
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ side) ∧
      (η ≤ (side * Real.log 2) ^ (-3 : ℝ)) ∧
      (side ≤ eq' + 4 * n) ∧
      ((2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side) ∧
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq') ∧
      ((C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁) ∧
      (Y ^ n * (h * T) ^ c ≤ 2 ^ e₁) ∧
      (η ≤ (eq' * Real.log 2) ^ (-3 : ℝ)) := by
  intro C cp ϑ A₁ a c
  refine ⟨1, fun weight9 hParameter B => ?_⟩
  by_cases hThetaPos8 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.thetaPos hThetaPos8⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (10 + 2 * c) * |B| + 2 * |C| * (2 * |A₁| + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |Real.log C| + |A₁| + (3 + c) * |B| := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ := eventual_log_power_bounds (D + 2 * K' + 4) ϑ hThetaPos8
  obtain ⟨x₃, hx₃⟩ := eventual_iteration_size_bounds C cp ϑ A₁ a
  refine ⟨max x₂ x₃, fun x hx η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal W
    T h Y E ρ o ε U δ hW => ?_⟩
  obtain ⟨hL, hLK, -⟩ := hx₂ x (le_of_max_le_left hx)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsx, hnx, hScaleEstimate, hScaleAux, -, -, -⟩ :=
    hx₃ x (le_of_max_le_right hx) η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal W
  have hx1 : 1 ≤ x := h0.oneLeX
  have hx0 : 0 < x := by linarith
  have hOneLeC : 1 ≤ C := h0.oneLeC
  have hA₁ : 20 ≤ A₁ := h0.twentyLeAOne
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hOneLeK : 1 ≤ K' := by
    have : 0 ≤ (10 + 2 * (c : ℝ)) * |B| + 2 * |C| * (2 * |A₁| + 2) := by positivity
    linarith
  have hOneLeLogX : 1 ≤ Real.log x := by linarith
  have hLogXPos : 0 < Real.log x := by linarith
  have hLogTwoLower : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hLogTwoUpper : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hLogTwoPos : 0 < Real.log 2 := by linarith
  have hOneLeXPowTheta : 1 ≤ x ^ ϑ := Real.one_le_rpow hx1 hThetaPos8.le
  have hn : x ^ ϑ ≤ n := h0.hNBound5
  have hn1 : (1 : ℝ) ≤ n := hOneLeXPowTheta.trans hn
  have hKLogXLeNLogTwo : K' * Real.log x ≤ n * Real.log 2 := by
    have hLogXLeSixthPow : Real.log x ≤ Real.log x ^ 6 := by
      calc Real.log x = Real.log x ^ 1 := (pow_one _).symm
        _ ≤ Real.log x ^ 6 := pow_le_pow_right₀ hOneLeLogX (by norm_num)
    have h1 : K' * Real.log x ≤ K' * Real.log x ^ 6 := mul_le_mul_of_nonneg_left hLogXLeSixthPow (by linarith)
    have h2 : 0 ≤ Real.log x ^ 6 := by positivity
    have h3 : (2 * K') * Real.log x ^ 6 ≤ (D + 2 * K' + 4) * Real.log x ^ 6 :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    have h4 : (n : ℝ) * (1 / 2) ≤ n * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hOneLeY : 1 ≤ Y := hW.oneLeY
  have hYPos : 0 < Y := by linarith
  have hOneLeT : 1 ≤ T := (one_le_pow₀ hx1).trans hW.hundred_le_T
  have hTPos : 0 < T := by linarith
  have hOneLeH : 1 ≤ h := (one_le_pow₀ hOneLeT).trans hW.hPowLeH
  have hOneLeHT : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hLogYNonneg : 0 ≤ Real.log Y := Real.log_nonneg hOneLeY
  have hLogYLeBLogX : Real.log Y ≤ B * Real.log x := hW.hLogBound18
  have hBLogXNonneg : 0 ≤ B * Real.log x := hLogYNonneg.trans hLogYLeBLogX
  have hB : 0 ≤ B := (mul_nonneg_iff_of_pos_right hLogXPos).mp hBLogXNonneg
  have hLogHTNonneg : 0 ≤ Real.log (h * T) := Real.log_nonneg hOneLeHT
  have hOneLeCast : (1 : ℝ) ≤ weight9 := by exact_mod_cast hParameter
  have hLogHTLeBLogX : Real.log (h * T) ≤ B * Real.log x := by
    have h1 := hW.betaLogLe
    have h2 : 1 * Real.log (h * T) ≤ weight9 * Real.log (h * T) := mul_le_mul_of_nonneg_right hOneLeCast hLogHTNonneg
    linarith
  have hLogTLeBLogX : Real.log T ≤ B * Real.log x := by
    have e : Real.log (h * T) = Real.log h + Real.log T := Real.log_mul (by linarith) (by linarith)
    have : 0 ≤ Real.log h := Real.log_nonneg hOneLeH
    linarith
  have hYLeExpBLogX : Y ≤ Real.exp (B * Real.log x) := le_exp_of_log_le2 hYPos hLogYLeBLogX
  have hHTLeExp : h * T ≤ Real.exp (B * Real.log x) := le_exp_of_log_le2 (by linarith) hLogHTLeBLogX
  have hTLeExpBLogX : T ≤ Real.exp (B * Real.log x) := le_exp_of_log_le2 hTPos hLogTLeBLogX
  have hKx : K' * Real.log x =
      (10 + 2 * c) * (B * Real.log x) + 2 * C * (2 * A₁ + 2) * Real.log x + Real.log x := by
    rw [hK', abs_of_nonneg hB, abs_of_nonneg (by linarith : (0 : ℝ) ≤ C),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ A₁)]
    ring
  have hCLogNonneg : 0 ≤ (c : ℝ) * (B * Real.log x) := mul_nonneg (Nat.cast_nonneg _) hBLogXNonneg
  have hScaledLogNonneg : 0 ≤ 2 * C * (2 * A₁ + 2) * Real.log x :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hLogXPos.le
  have hSideLower2 : (logTwoCeilMargin C : ℝ) * n + 7 * n ≤ side := by
    have := hScaleAux
    rw [add_mul] at this
    have : (0 : ℝ) ≤ side := Nat.cast_nonneg _
    linarith
  have hSlotSumLeSide : logTwoCeilMargin C * n + 7 * n ≤ side := by
    have : ((logTwoCeilMargin C * n + 7 * n : ℕ) : ℝ) ≤ side := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨P, hP⟩ : ∃ P, P = logTwoCeilMargin C * n := ⟨_, rfl⟩
  rw [← hP] at hSlotSumLeSide
  have heq : eq' + 4 * n = side := by rw [W.eq_eq]; omega
  have he1 : e₁ + P = eq' := by rw [W.hEOneEq, ← hP]; omega
  have hEOneLeSide : e₁ ≤ side := by omega
  have hEOneLeEq : e₁ ≤ eq' := by omega
  have heqR : (eq' : ℝ) + 4 * n = side := by exact_mod_cast heq
  have hExponentSumEq : (e₁ : ℝ) + logTwoCeilMargin C * n = eq' := by rw [hP] at he1; exact_mod_cast he1
  have hHalfSideLe : (side : ℝ) / 2 ≤ e₁ := by
    have := hScaleAux
    rw [add_mul] at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have hNLogCubeLeSide : (n : ℝ) * Real.log x ^ 3 ≤ side := h0.sideLower
  have hinner : Real.log C + A₁ * Real.log x + (3 + c) * (B * Real.log x) ≤ D * Real.log x := by
    have e1 : Real.log C ≤ |Real.log C| * Real.log x := by
      rw [abs_of_nonneg (Real.log_nonneg hOneLeC)]
      exact le_mul_of_one_le_right (Real.log_nonneg hOneLeC) hOneLeLogX
    have e2 : A₁ * Real.log x ≤ |A₁| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) hLogXPos.le
    have hBLogXLeAbsBLogX : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) hLogXPos.le
    have hScaledBLogXLeAbs : (3 + (c : ℝ)) * (B * Real.log x) ≤ (3 + c) * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left hBLogXLeAbsBLogX (by positivity)
    have hDLogXExpand : D * Real.log x = |Real.log C| * Real.log x + |A₁| * Real.log x + (3 + c) * (|B| * Real.log x) := by
      rw [hD]; ring
    linarith
  have hDAuxBound2 : D ≤ Real.log x ^ 2 * (Real.log 2 / 2) := by
    have hDAddSixLeLogX : D + 6 ≤ Real.log x := by linarith
    have hsq : (D + 6) * (D + 6) ≤ Real.log x ^ 2 := by
      rw [sq]; exact mul_le_mul hDAddSixLeLogX hDAddSixLeLogX (by linarith) (by linarith)
    have hSqMulLogTwoLe : (D + 6) * (D + 6) * Real.log 2 ≤ Real.log x ^ 2 * Real.log 2 :=
      mul_le_mul_of_nonneg_right hsq hLogTwoPos.le
    have hSqMulDecimalLe : (D + 6) * (D + 6) * 0.6931471803 ≤ (D + 6) * (D + 6) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hLogTwoLower.le (by positivity)
    have hDMulSelfNonneg : 0 ≤ D * D := mul_self_nonneg D
    linarith
  have hDLogAux : D * Real.log x ≤ Real.log x ^ 3 * (Real.log 2 / 2) := by
    calc D * Real.log x ≤ Real.log x ^ 2 * (Real.log 2 / 2) * Real.log x :=
          mul_le_mul_of_nonneg_right hDAuxBound2 hLogXPos.le
      _ = Real.log x ^ 3 * (Real.log 2 / 2) := by ring
  have hM : n * (Real.log C + A₁ * Real.log x) + (3 * n + c) * (B * Real.log x) ≤ e₁ * Real.log 2 := by
    have hScaledLogLeMulN : (c : ℝ) * (B * Real.log x) * 1 ≤ c * (B * Real.log x) * n :=
      mul_le_mul_of_nonneg_left hn1 hCLogNonneg
    have h1 : (n : ℝ) * (Real.log C + A₁ * Real.log x + (3 + c) * (B * Real.log x)) ≤ n * (D * Real.log x) :=
      mul_le_mul_of_nonneg_left hinner (by linarith)
    have h2 : (n : ℝ) * (D * Real.log x) ≤ n * (Real.log x ^ 3 * (Real.log 2 / 2)) :=
      mul_le_mul_of_nonneg_left hDLogAux (by linarith)
    have h3 : (n : ℝ) * Real.log x ^ 3 * Real.log 2 ≤ side * Real.log 2 :=
      mul_le_mul_of_nonneg_right hNLogCubeLeSide hLogTwoPos.le
    have h4 : (side : ℝ) * Real.log 2 ≤ 2 * e₁ * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hLogTwoPos.le
    linarith
  have hNLogSumNonneg : 0 ≤ (n : ℝ) * (Real.log C + A₁ * Real.log x) :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Real.log_nonneg hOneLeC) (mul_nonneg (by linarith) hLogXPos.le))
  have hLogProdNonneg : 0 ≤ 3 * (n : ℝ) * (B * Real.log x) := mul_nonneg (by positivity) hBLogXNonneg
  have hYPowHTPowLeTwoPow : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₁ := by
    rw [two_pow_eq_exp_mul_log_two]
    calc Y ^ (3 * n) * (h * T) ^ c
        ≤ Real.exp (((3 * n : ℕ) : ℝ) * (B * Real.log x)) * Real.exp ((c : ℝ) * (B * Real.log x)) :=
          mul_le_mul (pow_le_exp_mul_of_le_exp hYPos.le hYLeExpBLogX _) (pow_le_exp_mul_of_le_exp (by linarith) hHTLeExp _)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((3 * n + c) * (B * Real.log x)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp (e₁ * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
  have hxA : 0 < x ^ A₁ := Real.rpow_pos_of_pos hx0 _
  have hCDivNegPowEq : C / x ^ (-A₁) = C * x ^ A₁ := by rw [Real.rpow_neg hx0.le, div_inv_eq_mul]
  have hw1 : 1 ≤ C * x ^ A₁ := by
    have : 1 ≤ x ^ A₁ := Real.one_le_rpow hx1 (by linarith)
    exact one_le_mul_of_one_le_of_one_le hOneLeC this
  have hLogCMulPowEq : Real.log (C * x ^ A₁) = Real.log C + A₁ * Real.log x := by
    rw [Real.log_mul (by linarith) hxA.ne', Real.log_rpow hx0]
  have hwe : C * x ^ A₁ ≤ Real.exp (Real.log C + A₁ * Real.log x) := by
    rw [← hLogCMulPowEq, Real.exp_log (by linarith)]
  have hrn : 2 * r ≤ n := hScaleEstimate
  have hRLeN : r ≤ n := by omega
  have h7 : (C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁ := by
    rw [hCDivNegPowEq, two_pow_eq_exp_mul_log_two]
    calc (C * x ^ A₁) ^ (2 * r) * T ^ c ≤ (C * x ^ A₁) ^ n * T ^ c :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw1 hrn) (by positivity)
      _ ≤ Real.exp (n * (Real.log C + A₁ * Real.log x)) * Real.exp (c * (B * Real.log x)) :=
          mul_le_mul (pow_le_exp_mul_of_le_exp (by linarith) hwe _) (pow_le_exp_mul_of_le_exp hTPos.le hTLeExpBLogX _) (by positivity)
            (Real.exp_pos _).le
      _ = Real.exp (n * (Real.log C + A₁ * Real.log x) + c * (B * Real.log x)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (e₁ * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
  have hTTenthLeTwoPowN : T ^ 10 ≤ (2 : ℝ) ^ n := by
    rw [two_pow_eq_exp_mul_log_two]
    calc T ^ 10 ≤ Real.exp (((10 : ℕ) : ℝ) * (B * Real.log x)) := pow_le_exp_mul_of_le_exp hTPos.le hTLeExpBLogX 10
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have h4 : (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side := by
    have h6 : (3 : ℝ) ^ r * (r + 1) ≤ 2 ^ (3 * n) := by
      calc (3 : ℝ) ^ r * (r + 1) ≤ 3 ^ r * 2 ^ r :=
            mul_le_mul_of_nonneg_left (nat_cast_add_one_le_two_pow2 r) (by positivity)
        _ = 6 ^ r := by rw [← mul_pow]; norm_num
        _ ≤ 6 ^ n := pow_le_pow_right₀ (by norm_num) hRLeN
        _ ≤ 8 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        _ = 2 ^ (3 * n) := by rw [pow_mul]; norm_num
    have e : (2 : ℝ) ^ side = 2 ^ eq' * (2 ^ (3 * n) * 2 ^ n) := by
      rw [← heq, pow_add, ← pow_add]
      ring_nf
    rw [e]
    calc (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 = 2 ^ eq' * ((3 ^ r * (r + 1)) * T ^ 10) := by ring
      _ ≤ 2 ^ eq' * (2 ^ (3 * n) * 2 ^ n) := by
          gcongr
  have hCLeTwoPowCeilLog : C ≤ 2 ^ (⌈Real.logb 2 C⌉₊) := by
    calc C = (2 : ℝ) ^ (Real.logb 2 C) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 C⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = 2 ^ (⌈Real.logb 2 C⌉₊) := Real.rpow_natCast _ _
  have ha : C ^ (2 * r) ≤ (2 : ℝ) ^ (⌈Real.logb 2 C⌉₊ * n) := by
    calc C ^ (2 * r) ≤ C ^ n := pow_le_pow_right₀ hOneLeC hrn
      _ ≤ (2 ^ ⌈Real.logb 2 C⌉₊) ^ n := pow_le_pow_left₀ (by linarith) hCLeTwoPowCeilLog n
      _ = 2 ^ (⌈Real.logb 2 C⌉₊ * n) := (pow_mul _ _ _).symm
  have hκ : (κ : ℝ) ≤ 2 * x ^ (2 * A₁) := by
    rw [W.hKeyEq, inverseErrorCeilSquare]
    have hz : (x ^ (-A₁))⁻¹ ^ 2 = x ^ (2 * A₁) := by
      rw [Real.rpow_neg hx0.le, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1
      push_cast
      ring
    rw [hz]
    have h1 : 1 ≤ x ^ (2 * A₁) := Real.one_le_rpow hx1 (by linarith)
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x ^ (2 * A₁))
    linarith
  have hb : (((κ * r : ℕ) : ℝ)) ^ (2 * C) ≤ (2 : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos (κ * r) with hz | hpos
    · rw [hz, Nat.cast_zero, Real.zero_rpow (by linarith)]
      positivity
    · have hKappaMulRPos : (0 : ℝ) < ((κ * r : ℕ) : ℝ) := by exact_mod_cast hpos
      have hrx : (r : ℝ) ≤ x := by
        have : (r : ℝ) ≤ n := by exact_mod_cast hRLeN
        linarith
      have hle : ((κ * r : ℕ) : ℝ) ≤ 2 * x ^ (2 * A₁)   * x := by
        push_cast
        exact mul_le_mul hκ hrx (Nat.cast_nonneg _) (by positivity)
      have hLogKappaMulRLe : Real.log ((κ * r : ℕ) : ℝ) ≤ Real.log 2 + 2 * A₁ * Real.log x + Real.log x := by
        calc Real.log ((κ * r : ℕ) : ℝ) ≤ Real.log (2   * x ^ (2 * A₁) * x) := Real.log_le_log hKappaMulRPos hle
          _ = Real.log 2 + 2 * A₁ * Real.log x + Real.log x := by
            rw [Real.log_mul (by positivity) hx0.ne',   Real.log_mul (by norm_num) (by positivity),
              Real.log_rpow hx0]
      have hLogSumLe : Real.log 2 + 2 * A₁ * Real.log x + Real.log x ≤ (2 * A₁ + 2) * Real.log x := by
        linarith
      have hLogSumMulTwoCLe : (Real.log 2 + 2 * A₁ * Real.log x + Real.log x) * (2 * C) ≤
          (2 * A₁ + 2) * Real.log x * (2 * C) :=
        mul_le_mul_of_nonneg_right hLogSumLe (by linarith)
      rw [two_pow_eq_exp_mul_log_two, Real.rpow_def_of_pos hKappaMulRPos]
      apply Real.exp_le_exp.mpr
      have : Real.log ((κ * r : ℕ) : ℝ) * (2 * C) ≤ (Real.log 2 + 2 * A₁ * Real.log x + Real.log x) * (2 * C) :=
        mul_le_mul_of_nonneg_right hLogKappaMulRLe (by linarith)
      linarith
  have hc : T ^ (2 * c) ≤ (2 : ℝ) ^ n := by
    rw [two_pow_eq_exp_mul_log_two]
    calc T ^ (2 * c) ≤ Real.exp (((2 * c : ℕ) : ℝ) * (B * Real.log x)) := pow_le_exp_mul_of_le_exp hTPos.le hTLeExpBLogX _
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have h6 : (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq' := by
    have e : (2 : ℝ) ^ eq' =
        2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n * 2 ^ n := by
      rw [← he1, hP, logTwoCeilMargin, pow_add]
      ring
    rw [e]
    calc (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c)
        ≤ 2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n := by
          gcongr 2 ^ e₁ * ?_ * ?_ * ?_
          all_goals first | exact ha | exact hb | exact hc
      _ ≤ 2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n * 2 ^ n :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hSidePos : (0 : ℝ) < side := by
    have : (0 : ℝ) < n * Real.log x ^ 3 := by positivity
    linarith
  have hEqPos : (0 : ℝ) < eq' := by
    have : (0 : ℝ) < e₁ := by linarith
    have : (e₁ : ℝ) ≤ eq' := by exact_mod_cast hEOneLeEq
    linarith
  have hEqLeSide : (eq' : ℝ) ≤ side := by exact_mod_cast (by omega : eq' ≤ side)
  have hη : η ≤ x ^ (-(4 : ℝ)) := h0.etaLe
  have hEtaLeSideLogPow : η ≤ (side * Real.log 2) ^ (-3 : ℝ) := by
    apply scaleEta_pos_le_one (by positivity) _ hx1 hη
    have : (side : ℝ) * Real.log 2 ≤ side := mul_le_of_le_one_right hSidePos.le (by linarith)
    linarith
  have hEtaLeEqLogPow : η ≤ (eq' * Real.log 2) ^ (-3 : ℝ) := by
    apply scaleEta_pos_le_one (by positivity) _ hx1 hη
    have : (eq' : ℝ) * Real.log 2 ≤ eq' := mul_le_of_le_one_right hEqPos.le (by linarith)
    linarith
  refine ⟨hYPowHTPowLeTwoPow.trans (pow_le_pow_right₀ (by norm_num) hEOneLeSide), hEtaLeSideLogPow, by omega, h4,
    hYPowHTPowLeTwoPow.trans (pow_le_pow_right₀ (by norm_num) hEOneLeEq), h6, h7, ?_, hEtaLeEqLogPow⟩
  calc Y ^ n * (h * T) ^ c ≤ Y ^ (3 * n) * (h * T) ^ c :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeY (by omega)) (by positivity)
    _ ≤ 2 ^ e₁ := hYPowHTPowLeTwoPow

end ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7
