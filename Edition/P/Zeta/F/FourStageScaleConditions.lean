/- Reading edition
Combines polynomial scale bounds and logarithmic estimates to verify the required scale
conditions for the index counts at all four iteration stages.
-/

module
public import P.Zeta.I.IterationScaleGrowthBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7

private theorem scale_conditions_of_power_bounds {c weight9 : ℕ} {Θ T h Y η x p : ℝ} {n M : ℕ}
    (hx : 100 ≤ x) (h1 : x ≤ Θ) (hP : Θ ≤ x ^ p) (hPcLe : p * c ≤ weight9) (hT : x ^ weight9 ≤ T)
    (hM : (M : ℝ) ≤ Θ) (hη : η⁻¹ ≤ Θ) (hEtaPos13 : 0 < η) (hEtaUpper3 : η ≤ x ^ (-(4 : ℝ)))
    (hYNormBound : n * Real.log Y ≤ Θ) (hLogHTLe3 : Real.log (h * T) ≤ Θ) (hn : 2 ≤ n) :
    ScaleBounds6 c Θ T h Y η n M := by
  have hx0 : 0 ≤ x := by linarith
  refine ⟨by linarith, ?_, hM, hη, hYNormBound, hLogHTLe3, hEtaPos13, ?_, hn⟩
  · calc Θ ^ c ≤ (x ^ p) ^ c := pow_le_pow_left₀ (by linarith) hP c
      _ = x ^ (p * c) := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
      _ ≤ x ^ (weight9 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hPcLe
      _ = x ^ weight9 := Real.rpow_natCast x weight9
      _ ≤ T := hT
  · have h4 : x ^ (-(4 : ℝ)) = (x ^ 4)⁻¹ := by
      rw [Real.rpow_neg hx0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hXPowLe6 : (100 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
    rw [h4] at hEtaUpper3
    calc η ≤ (x ^ 4)⁻¹ := hEtaUpper3
      _ ≤ ((100 : ℝ) ^ 4)⁻¹ := inv_anti₀ (by norm_num) hXPowLe6
      _ ≤ 1 / 10000 := by norm_num

set_option maxHeartbeats 400000 in
theorem iteration_four_scale_conditions : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ threshold8 : ℕ, ∀ weight9 : ℕ, threshold8 ≤ weight9 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), IterationInputBounds C cp ϑ A₁ a x η n m L side →
    ∀ (fixedBound A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (indexType2 upperScale xThird xFinal : ℝ),
    ParameterIdentities C cp A₁ a x η n m side fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal →
    ∀ (T h Y E ρ o ε U δ : ℝ), AmbientScaleBounds weight9 B x a n T h Y E ρ o ε U δ →
      (ScaleBounds6 c indexType2 T h Y η n (L * (m + 1))) ∧
      (ScaleBounds6 c upperScale T h Y η n (L * (r + 1) * N₀ * κ)) ∧
      (ScaleBounds6 c xThird T h Y η n (L * (r + 1) * N₀ * κ * (r + 1))) ∧
      (ScaleBounds6 c xFinal T h Y η n (L * (r + 1) * N₀ * κ * N' * (r + 1))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈totalScaleExponent C A₁ a * c⌉₊ + 1, fun weight9 hPcLe B => ?_⟩
  by_cases hVarthetaPos : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.thetaPos hVarthetaPos⟩
  obtain ⟨x₁, hx₁⟩ := eventual_iteration_size_bounds C cp ϑ A₁ a
  obtain ⟨x₂, hx₂⟩ := eventual_log_power_bounds (|B| + 2) ϑ hVarthetaPos
  refine ⟨max (max x₁ x₂) 100, ?_⟩
  intro x hx η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal hw T h Y E ρ o ε U δ hW
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hHundredLeX : 100 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have hOneLeX : 1 ≤ x := by linarith
  obtain ⟨f1, hIdxLeSecond, hSecondLeThird, hFamilyData, hFamilyCondition2, -, -, -, -, -, -, -, hFamilyProperty, -, hFamilyEstimate3, fr, -, -, -, -⟩ :=
    hx₁ x hx1 η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal hw
  obtain ⟨xWitness, hxProp, hxSpec3⟩ := hx₂ x hx2
  have hProductLeCeilBound : totalScaleExponent C A₁ a * c ≤ weight9 := by
    have h1 : totalScaleExponent C A₁ a * c ≤ (⌈totalScaleExponent C A₁ a * c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈totalScaleExponent C A₁ a * c⌉₊ : ℝ) ≤ weight9 := by exact_mod_cast le_trans (Nat.le_succ _) hPcLe
    linarith
  have hOneLeCeilBound : (1 : ℝ) ≤ weight9 := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hPcLe
  have hTwoLeLog : 2 ≤ Real.log x := by linarith [abs_nonneg B]
  have hLogNonneg : 0 ≤ Real.log x := by linarith
  have hp1 : 1 ≤ x ^ (0.95 : ℝ) := Real.one_le_rpow hOneLeX (by norm_num)
  have hLogLeCube : Real.log x ≤ Real.log x ^ 3 := by
    nlinarith [mul_nonneg hLogNonneg (by nlinarith : (0 : ℝ) ≤ Real.log x ^ 2 - 1)]
  have hBLogLe : |B| * Real.log x ≤ (|B| + 2) * Real.log x ^ 3 := by
    calc |B| * Real.log x ≤ |B| * Real.log x ^ 3 := mul_le_mul_of_nonneg_left hLogLeCube (abs_nonneg B)
      _ ≤ (|B| + 2) * Real.log x ^ 3 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < Real.log x) 3]
  have hRpowLogLeX : x ^ (0.95 : ℝ) * (|B| * Real.log x) ≤ x := by
    calc x ^ (0.95 : ℝ) * (|B| * Real.log x) ≤ x ^ (0.95 : ℝ) * ((|B| + 2) * Real.log x ^ 3) :=
          mul_le_mul_of_nonneg_left hBLogLe (by linarith)
      _ = (|B| + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 := by ring
      _ ≤ x := hxSpec3
  have hBLogLeX : |B| * Real.log x ≤ x :=
    le_trans (le_mul_of_one_le_left (mul_nonneg (abs_nonneg B) hLogNonneg) hp1) hRpowLogLeX
  have hBLogLeAbs : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hLogNonneg
  have hYNormBound : (n : ℝ) * Real.log Y ≤ x := by
    have hLogYNonneg : 0 ≤ Real.log Y := Real.log_nonneg hW.oneLeY
    have hLogYLe : Real.log Y ≤ |B| * Real.log x := le_trans hW.hLogBound18 hBLogLeAbs
    exact le_trans (mul_le_mul h0.scaled_linear_term_le_fourth_pow hLogYLe hLogYNonneg (Real.rpow_nonneg hx0 _)) hRpowLogLeX
  have hLogHTLe3 : Real.log (h * T) ≤ x := by
    rcases le_or_gt (Real.log (h * T)) 0 with hneg | hpos
    · linarith
    · have h1 : Real.log (h * T) ≤ weight9 * Real.log (h * T) := le_mul_of_one_le_left hpos.le hOneLeCeilBound
      linarith [hW.betaLogLe]
  have hRpowPos : 0 < x ^ (-a) := Real.rpow_pos_of_pos (by linarith) _
  have hEtaPos13 : 0 < η := lt_of_lt_of_le hRpowPos h0.hEtaLower6
  have hInvEtaLe : η⁻¹ ≤ x ^ a := by
    have := inv_anti₀ hRpowPos h0.hEtaLower6
    rwa [Real.rpow_neg hx0, inv_inv] at this
  have hn2 : 2 ≤ n := by
    have hOneLeLogXSix : 1 ≤ Real.log x ^ 6 := one_le_pow₀ (by linarith)
    have h7 : 2 ≤ (|B| + 2) * Real.log x ^ 6 := by nlinarith [abs_nonneg B]
    have : (2 : ℝ) ≤ n := by linarith [h0.hNBound5]
    exact_mod_cast this
  have hr : (r : ℝ) + 1 ≤ x := by
    have : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
    linarith
  have hm : (m : ℝ) + 1 ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h0.mLeN
    linarith
  have hALeBlock : a + 1 ≤ baseExponent5 a := by unfold baseExponent5; linarith [le_max_left a 4]
  have hSixLeBlock : 6 ≤ baseExponent5 a := by unfold baseExponent5; linarith [le_max_right a 4]
  have hIdxEq : indexType2 = x ^ baseExponent5 a := by rw [hw.xFirstEq]; rfl
  have hSecondEq : upperScale = indexType2 ^ scaleExponent4 C A₁ := by rw [hw.xSecondEq, hw.xFirstEq]; rfl
  have hThirdEq : xThird = upperScale ^ scaleExponent4 C A₁ := by rw [hw.xThirdEq, hw.xSecondEq]; rfl
  have hK : 2 * ⌈A₁⌉₊ + 28 ≤ scaleExponent4 C A₁ := by unfold scaleExponent4; omega
  have hK2 : 2 ≤ scaleExponent4 C A₁ := by unfold scaleExponent4; omega
  have hHundredLeIdx : 100 ≤ indexType2 := by linarith
  have hIdxNonneg : 0 ≤ indexType2 := by linarith
  have hXPowLeIdx : x ^ a ≤ indexType2 := by
    rw [hIdxEq]; exact Real.rpow_le_rpow_of_exponent_le hOneLeX (by linarith)
  have hXPowMulXLeIdx : x ^ a * x ≤ indexType2 := by
    rw [hIdxEq, ← Real.rpow_add_one (by linarith : x ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeX hALeBlock
  have hNZeroLe : (N₀ : ℝ) ≤ indexType2 ^ 26 := by
    have hN : N₀ = ⌈indexType2 ^ 25⌉₊ := by rw [hw.hNEq5, hw.xFirstEq]; rfl
    have hlt := Nat.ceil_lt_add_one (pow_nonneg hIdxNonneg 25)
    have hp : 1 ≤ indexType2 ^ 25 := one_le_pow₀ (by linarith)
    have hMulBound29 := mul_le_mul_of_nonneg_left hHundredLeIdx (by linarith : (0 : ℝ) ≤ indexType2 ^ 25)
    have hIdxPowSucc : indexType2 ^ 26 = indexType2 ^ 25 * indexType2 := pow_succ indexType2 25
    rw [hN]
    linarith
  have hκ : (κ : ℝ) ≤ indexType2 ^ (2 * ⌈A₁⌉₊ + 1) := by
    have hk : κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊ := by rw [hw.hKeyEq]; rfl
    have hinv : (x ^ (-A₁))⁻¹ = x ^ A₁ := by rw [Real.rpow_neg hx0, inv_inv]
    have hCeilNonneg : (0 : ℝ) ≤ ⌈A₁⌉₊ := Nat.cast_nonneg _
    have hALeCeil : A₁ ≤ ⌈A₁⌉₊ := Nat.le_ceil A₁
    have hy1 : 1 ≤ x ^ A₁ := Real.one_le_rpow hOneLeX (by linarith [h0.twentyLeAOne])
    have hy : x ^ A₁ ≤ indexType2 ^ ⌈A₁⌉₊ := by
      calc x ^ A₁ ≤ x ^ (baseExponent5 a * ⌈A₁⌉₊) :=
            Real.rpow_le_rpow_of_exponent_le hOneLeX
              (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ baseExponent5 a - 1) hCeilNonneg,
                (by ring : baseExponent5 a * ⌈A₁⌉₊ = (baseExponent5 a - 1) * ⌈A₁⌉₊ + ⌈A₁⌉₊)])
        _ = (x ^ baseExponent5 a) ^ ⌈A₁⌉₊ := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
        _ = indexType2 ^ ⌈A₁⌉₊ := by rw [hIdxEq]
    have hy2 : (x ^ A₁) ^ 2 ≤ (indexType2 ^ ⌈A₁⌉₊) ^ 2 := pow_le_pow_left₀ (by linarith) hy 2
    have hlt := Nat.ceil_lt_add_one (pow_nonneg (inv_nonneg.2 (Real.rpow_nonneg hx0 (-A₁))) 2)
    rw [← hk, hinv] at hlt
    have hP0 : 0 ≤ (indexType2 ^ ⌈A₁⌉₊) ^ 2 := by positivity
    have hMulBound29 := mul_le_mul_of_nonneg_left hHundredLeIdx hP0
    have hOneLeSq : 1 ≤ (x ^ A₁) ^ 2 := one_le_pow₀ hy1
    have e : indexType2 ^ (2 * ⌈A₁⌉₊ + 1) = (indexType2 ^ ⌈A₁⌉₊) ^ 2 * indexType2 := by
      rw [pow_succ, mul_comm 2 ⌈A₁⌉₊, pow_mul]
    linarith
  have hLr : (L : ℝ) * (r + 1) ≤ indexType2 :=
    le_trans (mul_le_mul h0.hLLe5 hr (by positivity) (Real.rpow_nonneg hx0 _)) hXPowMulXLeIdx
  have hM2 : (L : ℝ) * (r + 1) * N₀ * κ ≤ upperScale := by
    calc (L : ℝ) * (r + 1) * N₀ * κ ≤ indexType2 * indexType2 ^ 26 * indexType2 ^ (2 * ⌈A₁⌉₊ + 1) :=
          mul_le_mul (mul_le_mul hLr hNZeroLe (by positivity) hIdxNonneg) hκ (by positivity)
            (mul_nonneg hIdxNonneg (pow_nonneg hIdxNonneg _))
      _ = indexType2 ^ (2 * ⌈A₁⌉₊ + 28) := by ring
      _ ≤ indexType2 ^ scaleExponent4 C A₁ := pow_le_pow_right₀ (by linarith) hK
      _ = upperScale := hSecondEq.symm
  have hOneLeSecond : 1 ≤ upperScale := by linarith
  have hM3 : (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ xThird := by
    calc (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ upperScale * upperScale :=
          mul_le_mul hM2 (hr.trans (f1.trans hIdxLeSecond)) (by positivity) (by linarith)
      _ = upperScale ^ 2 := by ring
      _ ≤ upperScale ^ scaleExponent4 C A₁ := pow_le_pow_right₀ hOneLeSecond hK2
      _ = xThird := hThirdEq.symm
  have hP : xFinal ≤ x ^ totalScaleExponent C A₁ a := hFamilyCondition2
  have hInvEtaLeIdx : η⁻¹ ≤ indexType2 := hInvEtaLe.trans hXPowLeIdx
  have hXLeSecond : x ≤ upperScale := f1.trans hIdxLeSecond
  have hx3 : x ≤ xThird := hXLeSecond.trans hSecondLeThird
  have hXPowLe6 : x ≤ xFinal := hx3.trans hFamilyData
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine scale_conditions_of_power_bounds hHundredLeX f1 (hIdxLeSecond.trans (hSecondLeThird.trans (hFamilyData.trans hP))) hProductLeCeilBound hW.hundred_le_T ?_ hInvEtaLeIdx hEtaPos13
      h0.etaLe (hYNormBound.trans f1) (hLogHTLe3.trans f1) hn2
    push_cast
    exact le_trans (mul_le_mul h0.hLLe5 hm (by positivity) (Real.rpow_nonneg hx0 _)) hXPowMulXLeIdx
  · exact scale_conditions_of_power_bounds hHundredLeX hXLeSecond (hSecondLeThird.trans (hFamilyData.trans hP)) hProductLeCeilBound hW.hundred_le_T (by exact_mod_cast hM2)
      (hInvEtaLeIdx.trans hIdxLeSecond) hEtaPos13 h0.etaLe (hYNormBound.trans hXLeSecond) (hLogHTLe3.trans hXLeSecond) hn2
  · exact scale_conditions_of_power_bounds hHundredLeX hx3 (hFamilyData.trans hP) hProductLeCeilBound hW.hundred_le_T (by exact_mod_cast hM3)
      (hInvEtaLeIdx.trans (hIdxLeSecond.trans hSecondLeThird)) hEtaPos13 h0.etaLe (hYNormBound.trans hx3) (hLogHTLe3.trans hx3) hn2
  · exact scale_conditions_of_power_bounds hHundredLeX hXPowLe6 hP hProductLeCeilBound hW.hundred_le_T hFamilyProperty
      (hInvEtaLeIdx.trans (hIdxLeSecond.trans (hSecondLeThird.trans hFamilyData))) hEtaPos13 h0.etaLe (hYNormBound.trans hXPowLe6) (hLogHTLe3.trans hXPowLe6) hn2

end ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7
