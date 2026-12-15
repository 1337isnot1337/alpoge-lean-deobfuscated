/- Reading edition
Bounds repetition counts and amplified costs by powers of T and shows that the final
repeated reciprocal error is at most T^(−1/2).
-/

module
public import P.Zeta.I.IterationParametersAndErrorTerms
public import P.Zeta.I.IterationScaleGrowthBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7

set_option maxHeartbeats 800000 in
theorem iteration_repetition_error_bounds : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ threshold11 : ℕ, ∀ weight9 : ℕ, threshold11 ≤ weight9 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), IterationInputBounds C cp ϑ A₁ a x η n m L side →
    ∀ (fixedBound A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (indexType2 upperScale xThird xFinal : ℝ),
    ParameterIdentities C cp A₁ a x η n m side fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal →
    ∀ (T h Y E ρ o ε U δ : ℝ), AmbientScaleBounds weight9 B x a n T h Y E ρ o ε U δ →
      (((N₀ * κ : ℕ) : ℝ) ≤ T ^ (1 / 2000 : ℝ)) ∧
      ((N' : ℝ) ≤ T ^ (1 / 2000 : ℝ)) ∧
      ((N'' : ℝ) ≤ T) ∧
      (((N₀ * κ : ℕ) : ℝ) * (h * (L * (m + 1)) * (m * (side * Real.log 2)) + h * (L * (m + 1)) * E) ≤ h * T / 4) ∧
      (h * (L * (r + 1) * N₀ * κ) * m * (side * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ) * X₁ C n m r side E ε ≤ h * T) ∧
      (C * N' * (100 + xThird ^ C) ≤ T ^ (1 / 100 : ℝ)) ∧
      (N'' * (10 * (C * N' * (100 + xThird ^ C)) + 300) ≤ T ^ (1 / 100 : ℝ)) ∧
      (10 * N'' * (C * N' * (C / T)) ≤ T ^ (-(1 / 2 : ℝ))) := by
  intro C cp ϑ A₁ a _
  obtain ⟨x₀, hx₀⟩ := eventual_iteration_size_bounds C cp ϑ A₁ a
  refine ⟨⌈(20000 : ℝ) * totalScaleExponent C A₁ a⌉₊, fun weight9 hExponentLower B => ⟨max x₀ 100, fun x hx η n m L side h0 fixedBound A r k₀ N₀ κ N' N''
    eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal hw T h Y E ρ o ε U δ hW => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, hNLeK, hThetaBound, -, hOneLeN3, -, hN', hNPrime, hM, hSideLeX, hn1, -, -, hOneLe, hCLeX, hCfg⟩ :=
    hx₀ x (le_trans (le_max_left _ _) hx) η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal hw
  obtain ⟨P, hP⟩ : ∃ P, x ^ totalScaleExponent C A₁ a = P := ⟨_, rfl⟩
  rw [hP] at h5 hNPrime
  have hHundredLeX : (100 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := h0.oneLeX
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxP : x ≤ P := h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have hHundredLeP : (100 : ℝ) ≤ P := hHundredLeX.trans hxP
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have hHundredLePPow : ∀ k : ℕ, 1 ≤ k → (100 : ℝ) ≤ P ^ k := fun k hk =>
    hHundredLeP.trans (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) hk)
  have hOneLeT : (1 : ℝ) ≤ T := (one_le_pow₀ hx1).trans hW.hundred_le_T
  have hTPos : (0 : ℝ) < T := by linarith
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hW.hPowLeH
  have hHNonneg : (0 : ℝ) ≤ h := by linarith
  have hPTenthLeTRpow : P ^ 10 ≤ T ^ (1 / 2000 : ℝ) := by
    have hk : 10 * totalScaleExponent C A₁ a ≤ (weight9 : ℝ) * (1 / 2000) := by
      have hc1 : (20000 : ℝ) * totalScaleExponent C A₁ a ≤ weight9 :=
        (Nat.le_ceil _).trans (by exact_mod_cast hExponentLower)
      linarith
    have hRpowEstimate := rpow_le_rpow_of_pow_le hW.hundred_le_T hx1 (by norm_num : (0 : ℝ) < 1 / 2000) hk
    rw [← hP, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    convert hRpowEstimate using 2
    push_cast
    ring
  have hTRpowLeHundredth : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hTRpowLeHalf : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hT : T ^ (1 / 2000 : ℝ) ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num : (1 / 2000 : ℝ) ≤ 1)
  have hPLePTenth : P ≤ P ^ 10 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) (by norm_num : 1 ≤ 10)
  have hPPowLeT : P ^ 10 ≤ T := hPTenthLeTRpow.trans hT
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hNLeX : (n : ℝ) ≤ x := by linarith
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h0.mLeN
  have hm : (m : ℝ) ≤ x := hmn.trans hNLeX
  have hm1 : (m : ℝ) + 1 ≤ x := by linarith
  have hSideLogNonneg : 0 ≤ (side : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hLogTwoPos.le
  have hSideLogLeX : (side : ℝ) * Real.log 2 ≤ x := (mul_le_of_le_one_right (Nat.cast_nonneg _) hLogTwoLeOne).trans hSideLeX
  have hCNonneg : (0 : ℝ) ≤ C := by linarith [h0.oneLeC]
  have hCLeP : C ≤ P := hCLeX.trans hxP
  have hNLeP : (N' : ℝ) ≤ P := hN'.trans h5
  have hOneLeN : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1 h0.thetaPos.le).trans h0.hNBound5
  have hE : E ≤ x ^ 3 := hW.energy_le_cube.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hNLeX 3)
  have hXSqLeCube : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
  have hXCubeLe : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  have hxx : x * x = x ^ 2 := by ring
  have hPowLePow2 : ∀ k : ℕ, x ^ k ≤ P ^ k := fun k => pow_le_pow_left₀ hx0 hxP k
  have hEightPFifthLePTenth : 8 * P ^ 5 ≤ P ^ 10 := by
    have hHundredLePFifth := hHundredLePPow 5 (by norm_num)
    calc 8 * P ^ 5 ≤ P ^ 5 * P ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = P ^ 10 := by ring
  have hA : (N₀ : ℝ) * κ * L * (r + 1) ≤ P := by
    have hAn : N₀ * κ * L * (r + 1) ≤ L * (r + 1) * N₀ * κ * N' * (r + 1) := by
      have e : L * (r + 1) * N₀ * κ * N' * (r + 1) = N₀ * κ * L * (r + 1) * (N' * (r + 1)) := by ring
      rw [e]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have hc := ((Nat.cast_le (α := ℝ)).mpr hAn).trans hM
    push_cast at hc
    exact hc.trans h5
  have hPrefactorNonneg : (0 : ℝ) ≤ (N₀ : ℝ) * κ * L * (r + 1) := by positivity
  have hA' : (N₀ : ℝ) * κ * L ≤ P :=
    (le_mul_of_one_le_right (by positivity) (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])).trans hA
  have hCNPrimeLePMulP : C * (N' : ℝ) ≤ P * P := mul_le_mul hCLeP hNLeP (Nat.cast_nonneg _) hP0
  have hXThirdNonneg : 0 ≤ xThird := by linarith
  have hXThirdPowNonneg : 0 ≤ xThird ^ C := Real.rpow_nonneg hXThirdNonneg C
  have hSumLeDoubleP : 100 + xThird ^ C ≤ P + P := add_le_add hHundredLeP (hThetaBound.trans h5)
  have hProductLeTwicePCube : C * N' * (100 + xThird ^ C) ≤ 2 * P ^ 3 := by
    calc C * N' * (100 + xThird ^ C) ≤ P * P * (P + P) :=
          mul_le_mul hCNPrimeLePMulP hSumLeDoubleP (by linarith) (mul_nonneg hP0 hP0)
      _ = 2 * P ^ 3 := by ring
  have hTermNonneg11 : 0 ≤ C * (N' : ℝ) * (100 + xThird ^ C) :=
    mul_nonneg (mul_nonneg hCNonneg (Nat.cast_nonneg _)) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hNLeK.trans (h3.trans (h4.trans h5))).trans (hPLePTenth.trans hPTenthLeTRpow)
  · exact hNLeP.trans (hPLePTenth.trans hPTenthLeTRpow)
  · exact hNPrime.trans (hPLePTenth.trans hPPowLeT)
  · have hS : (m : ℝ) * (side * Real.log 2) + E ≤ 2 * x ^ 3 := by
      have : (m : ℝ) * (side * Real.log 2) ≤ x * x := mul_le_mul hm hSideLogLeX hSideLogNonneg hx0
      linarith
    have hTwoCubeNonneg : (0 : ℝ) ≤ 2 * x ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hx0 3)
    have hBudget5 : (N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E) ≤ T / 4 := by
      calc (N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E)
          ≤ (N₀ : ℝ) * κ * L * (m + 1) * (2 * x ^ 3) := mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ P * x * (2 * x ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA' hm1 (by positivity) hP0) hTwoCubeNonneg
        _ ≤ P * P * (2 * P ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxP hP0)
            (mul_le_mul_of_nonneg_left (hPowLePow2 3) (by norm_num)) hTwoCubeNonneg (mul_nonneg hP0 hP0)
        _ = 2 * P ^ 5 := by ring
        _ ≤ T / 4 := by linarith
    calc _ = h * ((N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E)) := by push_cast; ring
      _ ≤ h * (T / 4) := mul_le_mul_of_nonneg_left hBudget5 hHNonneg
      _ = h * T / 4 := by ring
  · have hEpsMulNLeOne : ε * n ≤ 1 := by
      have hε := hW.epsBound
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two] at hε
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by linarith) 2
      calc ε * n ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hW.hEpsNonneg3
        _ ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hε hn2.le
        _ = 1 := inv_mul_cancel₀ hn2.ne'
    have hEpsLogSqNonneg : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
      mul_nonneg (mul_nonneg hW.hEpsNonneg3 (Nat.cast_nonneg _)) (sq_nonneg _)
    have hq : ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 := by
      have hSideLogSqLeXSq : ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hSideLogNonneg hSideLogLeX 2
      calc ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ 1 * x ^ 2 :=
            mul_le_mul hEpsMulNLeOne hSideLogSqLeXSq (sq_nonneg _) (by norm_num)
        _ = x ^ 2 := one_mul _
    have hNSqLe3 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNLeX 2
    have hSumNonneg : 0 ≤ E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
      linarith [hW.energyNonneg, sq_nonneg (n : ℝ)]
    have hWs : E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 ≤ 4 * x ^ 3 := by
      have : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx1
      linarith
    have hX : X₁ C n m r side E ε ≤ 4 * x ^ 4 := by
      have hc : C * (((m : ℝ) + 1) / (r + 1)) ≤ x := by
        calc C * (((m : ℝ) + 1) / (r + 1)) ≤ C * (4 / cp) := mul_le_mul_of_nonneg_left hOneLe hCNonneg
          _ = 4 * C / cp := by ring
          _ ≤ x := hCfg
      unfold X₁
      refine (mul_le_mul_of_nonneg_right hc hSumNonneg).trans ?_
      calc x * (E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1) ≤ x * (4 * x ^ 3) :=
            mul_le_mul_of_nonneg_left hWs hx0
        _ = 4 * x ^ 4 := by ring
    have hB : (m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε ≤ 5 * x ^ 4 := by
      have : (m : ℝ) * (side * Real.log 2) ≤ x * x := mul_le_mul hm hSideLogLeX hSideLogNonneg hx0
      linarith
    have hScaledSumLeT : (N₀ : ℝ) * κ * L * (r + 1) * ((m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε) ≤ T := by
      have s1 := mul_le_mul_of_nonneg_left hB hPrefactorNonneg
      have s2 : (N₀ : ℝ) * κ * L * (r + 1) * (5 * x ^ 4) ≤ P * (5 * P ^ 4) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left (hPowLePow2 4) (by norm_num)) (by positivity) hP0
      have hPFiveFourthLeT : P * (5 * P ^ 4) ≤ T := by
        have e : P * (5 * P ^ 4) = 5 * P ^ 5 := by ring
        rw [e]
        linarith [hHundredLePPow 5 (by norm_num)]
      exact s1.trans (s2.trans hPFiveFourthLeT)
    calc _ = h * ((N₀ : ℝ) * κ * L * (r + 1) * ((m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε)) := by
          ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left hScaledSumLeT hHNonneg
  · have hTwicePCubeLePTenth : 2 * P ^ 3 ≤ P ^ 10 := by
      calc 2 * P ^ 3 ≤ P ^ 7 * P ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith [hHundredLePPow 7 (by norm_num)]) (pow_nonneg hP0 3)
        _ = P ^ 10 := by ring
    exact hProductLeTwicePCube.trans (hTwicePCubeLePTenth.trans (hPTenthLeTRpow.trans hTRpowLeHundredth))
  · have hThreeHundredLePCube : (300 : ℝ) ≤ P ^ 3 := by
      have hHundredCubeLePCube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hHundredLeP 3
      norm_num at hHundredCubeLePCube
      linarith
    have hBudget5 : 10 * (C * N' * (100 + xThird ^ C)) + 300 ≤ 21 * P ^ 3 := by linarith
    have h7 : (N'' : ℝ) * (10 * (C * N' * (100 + xThird ^ C)) + 300) ≤ P ^ 10 := by
      calc (N'' : ℝ) * (10 * (C * N' * (100 + xThird ^ C)) + 300) ≤ P * (21 * P ^ 3) :=
            mul_le_mul hNPrime hBudget5 (by linarith) hP0
        _ = 21 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [hHundredLePPow 6 (by norm_num)]) (pow_nonneg hP0 4)
        _ = P ^ 10 := by ring
    exact h7.trans (hPTenthLeTRpow.trans hTRpowLeHundredth)
  · have hnum : 10 * (N'' : ℝ) * C * N' * C ≤ T ^ (1 / 2 : ℝ) := by
      have e1 : (N'' : ℝ) * (C * N') ≤ P * (P * P) :=
        mul_le_mul hNPrime hCNPrimeLePMulP (mul_nonneg hCNonneg (Nat.cast_nonneg _)) hP0
      have e2 : (N'' : ℝ) * (C * N') * C ≤ P * (P * P) * P :=
        mul_le_mul e1 hCLeP hCNonneg (mul_nonneg hP0 (mul_nonneg hP0 hP0))
      calc 10 * (N'' : ℝ) * C * N' * C = 10 * ((N'' : ℝ) * (C * N') * C) := by ring
        _ ≤ 10 * (P * (P * P) * P) := by linarith
        _ = 10 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [hHundredLePPow 6 (by norm_num)]) (pow_nonneg hP0 4)
        _ = P ^ 10 := by ring
        _ ≤ T ^ (1 / 2 : ℝ) := hPTenthLeTRpow.trans hTRpowLeHalf
    have hTNegHalfEq : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) / T := by
      rw [show (-(1 / 2 : ℝ)) = 1 / 2 - 1 by norm_num, Real.rpow_sub hTPos, Real.rpow_one]
    rw [hTNegHalfEq]
    calc 10 * (N'' : ℝ) * (C * N' * (C / T)) = (10 * (N'' : ℝ) * C * N' * C) / T := by ring
      _ ≤ T ^ (1 / 2 : ℝ) / T := div_le_div_of_nonneg_right hnum hTPos.le

end ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7
