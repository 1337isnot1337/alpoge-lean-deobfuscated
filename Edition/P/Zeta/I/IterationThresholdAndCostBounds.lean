/- Reading edition
Bounds cumulative losses in the valuation threshold to retain at least half its initial
value and controls the iterated cost by a multiple of E + n².
-/

module
public import P.Zeta.I.IterationParametersAndErrorTerms
public import P.Zeta.I.IterationScaleGrowthBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7

theorem iteration_threshold_and_cost_bounds : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ indexThreshold : ℕ, ∀ weight9 : ℕ, indexThreshold ≤ weight9 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), IterationInputBounds C cp ϑ A₁ a x η n m L side →
    ∀ (fixedBound A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (indexType2 upperScale xThird xFinal : ℝ),
    ParameterIdentities C cp A₁ a x η n m side fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal →
    ∀ (T h Y E ρ o ε U δ : ℝ), AmbientScaleBounds weight9 B x a n T h Y E ρ o ε U δ →
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - c * Real.log T) ∧
      (T ^ (1 / 1000 : ℝ) / 5 ≤ U - side * Real.log 2 - C * n - 2 * c * Real.log T) ∧
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - 3 * c * Real.log T) ∧
      (U / 2 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - C * r - 4 * c * Real.log T) ∧
      (C * (sizeBase C n (sizeBase C n (X₁ C n m r side E ε)) + 1) ≤ fixedBound * (E + n ^ 2)) := by
  intro C cp ϑ A₁ a c
  refine ⟨3000, fun weight9 hIndexGe B => ?_⟩
  by_cases hThetaPos7 : 0 < ϑ
  swap
  · refine ⟨0, fun x _ η n m L side H0 => ?_⟩
    exact absurd H0.thetaPos hThetaPos7
  obtain ⟨xF, hxF⟩ := eventual_iteration_size_bounds C cp ϑ A₁ a
  obtain ⟨xL, hxL⟩ := eventual_log_power_bounds 4 ϑ hThetaPos7
  refine ⟨|xF| + |xL| + 320000 * c + 160, ?_⟩
  intro x hx η n m L side H0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal W T h Y E ρ o ε U δ hDeltaAux
  have hxFLeX : xF ≤ x := by linarith [le_abs_self xF, abs_nonneg xL, abs_nonneg xF]
  have hxLLeX : xL ≤ x := by linarith [le_abs_self xL, abs_nonneg xL, abs_nonneg xF]
  have hxc : 320000 * (c : ℝ) + 160 ≤ x := by linarith [abs_nonneg xL, abs_nonneg xF]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hValid, hn1, hTwoPos, -, hOneLe, hCx, -⟩ :=
    hxF x hxFLeX η n m L side H0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal W
  obtain ⟨hLBound, -, -⟩ := hxL x hxLLeX
  have hx1 : 1 ≤ x := H0.oneLeX
  have hx0 : 0 < x := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hOneLeC : 1 ≤ C := H0.oneLeC
  have hcp : 0 < cp := H0.cpPos
  have hOneLeT : 1 ≤ T := (one_le_pow₀ hx1).trans hDeltaAux.hundred_le_T
  have hTPos : 0 < T := by linarith
  have hIndexGe : (3000 : ℝ) ≤ weight9 := by exact_mod_cast hIndexGe
  have hu : x ≤ T ^ (1 / 2000 : ℝ) := by
    have h := rpow_le_rpow_of_pow_le (k := 1) (s := 1 / 2000) hDeltaAux.hundred_le_T hx1 (by norm_num) (by linarith)
    simpa using h
  set u := T ^ (1 / 2000 : ℝ) with huDef
  have hu0 : 0 < u := by linarith
  have htu : T ^ (1 / 1000 : ℝ) = u ^ 2 := by
    rw [huDef, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hLogTLeMulU : Real.log T ≤ 2000 * u := by
    have h1 : Real.log u = (1 / 2000) * Real.log T := by rw [huDef, Real.log_rpow hTPos]
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
    linarith
  have hLogTNonneg : 0 ≤ Real.log T := Real.log_nonneg hOneLeT
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hnCastNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ side := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ eq' := Nat.cast_nonneg _
  have hnx : (n : ℝ) ≤ x := by linarith
  have hrn : (r : ℝ) ≤ n := by
    have : r ≤ n := by omega
    exact_mod_cast this
  have heq : (eq' : ℝ) ≤ side := by
    have : eq' ≤ side := by rw [W.eq_eq]; omega
    exact_mod_cast this
  have hSumLeFourXSq : side * Real.log 2 + C * n + eq' * Real.log 2 + C * r ≤ 4 * x ^ 2 := by
    have h1 : side * Real.log 2 ≤ x := by
      have := mul_le_mul_of_nonneg_left hLogTwoLeOne hs0
      linarith
    have h2 : eq' * Real.log 2 ≤ x := by
      have := mul_le_mul_of_nonneg_left hLogTwoLeOne he0
      linarith
    have h3 : C * n ≤ x * x := mul_le_mul hCx hnx hnCastNonneg hx0.le
    have h4 : C * r ≤ x * x := mul_le_mul hCx (hrn.trans hnx) hr0 hx0.le
    have hxx : x ≤ x * x := by
      have := mul_le_mul_of_nonneg_left hx1 hx0.le
      linarith
    have hsq : x ^ 2 = x * x := by ring
    linarith
  have hx3 : x ^ 3 ≤ u ^ 2 := by
    rw [← htu]
    have h := rpow_le_rpow_of_pow_le (k := 3) (s := 1 / 1000) hDeltaAux.hundred_le_T hx1 (by norm_num) (by linarith)
    have h' : x ^ (3 : ℝ) = x ^ 3 := by norm_num
    rwa [h'] at h
  have hFourXSqLeUSqDiv : 4 * x ^ 2 ≤ u ^ 2 / 40 := by
    have h := mul_le_mul_of_nonneg_right (show (160 : ℝ) ≤ x by linarith) (sq_nonneg x)
    have h' : x * x ^ 2 = x ^ 3 := by ring
    linarith
  have hFourCLogTLeUSqDiv : 4 * c * Real.log T ≤ u ^ 2 / 40 := by
    have h1 : 4 * c * Real.log T ≤ 4 * c * (2000 * u) := by
      apply mul_le_mul_of_nonneg_left hLogTLeMulU; positivity
    have h2 : 320000 * (c : ℝ) ≤ u := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hu0.le
    have h4 : u * u = u ^ 2 := by ring
    linarith
  have hS : side * Real.log 2 + C * n + eq' * Real.log 2 + C * r + 4 * c * Real.log T ≤
      T ^ (1 / 1000 : ℝ) / 20 := by rw [htu]; linarith
  have hU := hDeltaAux.hULower8
  have hCnNonneg : 0 ≤ C * n := by positivity
  have hCrNonneg : 0 ≤ C * r := by positivity
  have hSideLogTwoNonneg2 : 0 ≤ side * Real.log 2 := by positivity
  have hEqLogTwoNonneg : 0 ≤ eq' * Real.log 2 := by positivity
  have hcLogTNonneg : 0 ≤ c * Real.log T := by positivity
  have hTRpowNonneg : 0 ≤ T ^ (1 / 1000 : ℝ) := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hOneLeNCast : (1 : ℝ) ≤ n := by
    have h := H0.hNBound5
    have : (1 : ℝ) ≤ x ^ ϑ := Real.one_le_rpow hx1 hThetaPos7.le
    linarith
  have hε := hDeltaAux.epsBound
  have hEpsNSqLeOne : ε * (n : ℝ) ^ 2 ≤ 1 := by
    rw [Real.rpow_neg hnCastNonneg, Real.rpow_two] at hε
    have h := mul_le_mul_of_nonneg_right hε (sq_nonneg (n : ℝ))
    rwa [inv_mul_cancel₀ (by positivity)] at h
  have hLogXNonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hz : side * Real.log 2 ≤ 2 * n * Real.log x ^ 3 := by
    have := mul_le_mul_of_nonneg_left hLogTwoLeOne hs0
    linarith [H0.hSideLe]
  have hSideLogTwoNonneg : 0 ≤ side * Real.log 2 := hSideLogTwoNonneg2
  have hε0 := hDeltaAux.hEpsNonneg3
  have hFourLogXPowSixLeN : 4 * Real.log x ^ 6 ≤ n := by linarith [H0.hNBound5]
  have hEpsNSideLogSqLeNSq : ε * n * (side * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h1 : (side * Real.log 2) ^ 2 ≤ (2 * n * Real.log x ^ 3) ^ 2 := pow_le_pow_left₀ hSideLogTwoNonneg hz 2
    have h2 : ε * n * (side * Real.log 2) ^ 2 ≤ ε * n * (2 * n * Real.log x ^ 3) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : ε * n * (2 * n * Real.log x ^ 3) ^ 2 = (ε * (n : ℝ) ^ 2) * (n * (4 * Real.log x ^ 6)) := by ring
    have h4 : (ε * (n : ℝ) ^ 2) * (n * (4 * Real.log x ^ 6)) ≤ 1 * (n * n) := by
      apply mul_le_mul hEpsNSqLeOne (mul_le_mul_of_nonneg_left hFourLogXPowSixLeN hnCastNonneg) (by positivity) (by norm_num)
    rw [h3] at h2
    have h5 : (1 : ℝ) * (n * n) = (n : ℝ) ^ 2 := by ring
    linarith
  set ePlusNSq : ℝ := E + n ^ 2 with hWAux2
  have hESpec := hDeltaAux.energyNonneg
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hOneLeNCast
  have hOneLeEPlusNSq : 1 ≤ ePlusNSq := by linarith
  have hRatioNonneg : 0 ≤ ((m : ℝ) + 1) / (r + 1) := by positivity
  have hSumLeThreeEPlusNSq : E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 ≤ 3 * ePlusNSq := by linarith
  have hSumNonneg : 0 ≤ E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 := by positivity
  set P : ℝ := 12 * C / cp with hP
  have hP0 : 0 ≤ P := by positivity
  have hX1 : X₁ C n m r side E ε ≤ P * ePlusNSq := by
    unfold X₁
    have h1 : ((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
        4 / cp * (3 * ePlusNSq) := mul_le_mul hOneLe hSumLeThreeEPlusNSq hSumNonneg (by positivity)
    have h2 : C * (((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) ≤
        C * (4 / cp * (3 * ePlusNSq)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : C * (4 / cp * (3 * ePlusNSq)) = P * ePlusNSq := by rw [hP]; field_simp; ring
    calc C * (((m : ℝ) + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)
        = C * (((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by ring
      _ ≤ P * ePlusNSq := h2.trans h3.le
  have hNSqLe2 : (n : ℝ) ^ 2 ≤ ePlusNSq := by linarith
  have hBoundStep : ∀ X K : ℝ, X ≤ K * ePlusNSq → sizeBase C n X ≤ C * (K + 1) * ePlusNSq := by
    intro X K hX
    unfold sizeBase
    have : X + n ^ 2 ≤ (K + 1) * ePlusNSq := by linarith
    calc C * (X + n ^ 2) ≤ C * ((K + 1) * ePlusNSq) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = C * (K + 1) * ePlusNSq := by ring
  have hA1 := hBoundStep _ _ hX1
  have hA2 := hBoundStep _ _ hA1
  have hfin : C * (sizeBase C n (sizeBase C n (X₁ C n m r side E ε)) + 1) ≤ C * (C * (C * (P + 1) + 1) + 1) * ePlusNSq := by
    have : sizeBase C n (sizeBase C n (X₁ C n m r side E ε)) + 1 ≤ (C * (C * (P + 1) + 1) + 1) * ePlusNSq := by linarith
    calc C * (sizeBase C n (sizeBase C n (X₁ C n m r side E ε)) + 1) ≤ C * ((C * (C * (P + 1) + 1) + 1) * ePlusNSq) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = C * (C * (C * (P + 1) + 1) + 1) * ePlusNSq := by ring
  have hNestedCLeBound : C * (C * (C * (P + 1) + 1) + 1) ≤ fixedBound := by
    rw [W.squareSiteEq]
    unfold squareSite2
    have hSlotLabelsNonneg : (0 : ℝ) ≤ logTwoCeilMargin C := Nat.cast_nonneg _
    have hCCubeLeFourth : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ hOneLeC (by norm_num)
    have hCSqLeFourth : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hOneLeC (by norm_num)
    have hCLeFourth : C ≤ C ^ 4 := by
      have := pow_le_pow_right₀ hOneLeC (show 1 ≤ 4 by norm_num)
      simpa using this
    have hNestedCExpand : C * (C * (C * (P + 1) + 1) + 1) = 12 * C ^ 4 * (1 / cp) + C ^ 3 + C ^ 2 + C := by
      rw [hP]; field_simp
    have hInvCpNonneg : 0 ≤ 1 / cp := by positivity
    have hCFourthNonneg : 0 ≤ C ^ 4 := by positivity
    have hCPowInvCpNonneg : 0 ≤ C ^ 4 * (1 / cp) := by positivity
    rw [hNestedCExpand]
    linarith
  calc C * (sizeBase C n (sizeBase C n (X₁ C n m r side E ε)) + 1) ≤ C * (C * (C * (P + 1) + 1) + 1) * ePlusNSq := hfin
    _ ≤ fixedBound * ePlusNSq := mul_le_mul_of_nonneg_right hNestedCLeBound (by linarith)

end ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7
