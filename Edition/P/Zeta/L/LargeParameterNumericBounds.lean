/- Reading edition
Collects many elementary numeric inequalities that hold for all sufficiently large x,
including bounds on n, log x, T and negative powers, used to absorb error terms.
-/

module
public import P.Zeta.A.AsymptoticPowerLogBounds

@[expose] public section

noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction.LargeParameterBounds

theorem large_x_numeric_bounds (CP ϑ powExponent A' h₀ B : ℝ) (cG cS cutBoxAtSix : ℕ) (hTheta13 : 0 < ϑ) (hTwelveLeExp : 12 ≤ powExponent) (hh₀ : 2 * A' + 60 ≤ h₀)
    (hCutBoxLarge : 1000 * (⌈A'⌉₊ + ⌈powExponent⌉₊ + cG + cS + 20) ≤ cutBoxAtSix) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ T : ℝ, x ^ cutBoxAtSix ≤ T →
      1 ≤ x ∧ 1 ≤ Real.log x ∧ 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ x ∧ 10 ^ 9 ≤ (n : ℝ) ^ 4 ∧
      2 * Real.log x ^ 3 / Real.log 2 ≤ n ∧ max CP 0 * Real.log x + 1 ≤ n ∧ |B| * Real.log x ≤ n ∧
      (cG : ℝ) + cS + 2 ≤ n ∧ 0 < T ∧ Real.log 5 ≤ Real.log T ∧
      T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) / 2 ∧ 2 * n * Real.log x ^ 3 ≤ T ^ (1 / 2000 : ℝ) ∧
      T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      2 * T ^ (1 / 2000 : ℝ) + ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 3 ∧
      12 * ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) ∧ T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T / 4 ∧
      x ^ powExponent * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ T ^ (1 / 1000 : ℝ) ∧ ((n : ℝ) ^ 4) ^ 3 ≤ x ^ powExponent ∧
      2 * T ^ (-(3 / 4 : ℝ)) + T⁻¹ ≤ T ^ (-(7 / 10 : ℝ)) ∧
      ∀ η : ℝ, 0 < η → η ≤ x ^ (-h₀) →
        2 * x ^ (-(A' + 1)) + ((n : ℝ) ^ 4) ^ 6 * (T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η) ≤
          x ^ (-A') := by
  obtain ⟨powerThreshold, h5⟩ := AsymptoticBounds.eventually_log_pow_le_rpow ϑ hTheta13 0 0 ((10 : ℝ) ^ 9)
  obtain ⟨logCubeThreshold, hLogCubeThreshold⟩ := AsymptoticBounds.eventually_log_pow_le_rpow ϑ hTheta13 3 (2 / Real.log 2) 0
  obtain ⟨linearLogThreshold, h7⟩ := AsymptoticBounds.eventually_log_pow_le_rpow ϑ hTheta13 1 (max CP 0) 1
  obtain ⟨absBThreshold, hAbsBThreshold⟩ := AsymptoticBounds.eventually_log_pow_le_rpow ϑ hTheta13 1 |B| 0
  obtain ⟨TangentDimensionTransfer, hConstSumThreshold⟩ := AsymptoticBounds.eventually_log_pow_le_rpow ϑ hTheta13 0 0 ((cG : ℝ) + cS + 2)
  obtain ⟨cThree, h13⟩ := AsymptoticBounds.eventually_log_pow_le_self 3 1 0
  obtain ⟨cFour2, hLargeCoeffThreshold⟩ := AsymptoticBounds.eventually_log_pow_le_self 1 45000 0
  refine ⟨max (max (max 64 (Real.exp 1)) (max powerThreshold logCubeThreshold)) (max (max linearLogThreshold absBThreshold) (max TangentDimensionTransfer (max cThree cFour2))), ?_⟩
  intro x hx n hxn hnx T hT
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hMulLe, hex⟩, hPowerBound, hNLe⟩, ⟨hPowAux, hEightLower⟩, hNinthBound, hxProp, hxFinalBound⟩ := hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hOneLeLogX : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hex
  have hn1 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1 hTheta13.le).trans hxn
  have hnLeX : (n : ℝ) ≤ x := hnx.trans (by
    calc x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x)
  have hnNonneg : (0 : ℝ) ≤ n := by linarith
  have hNFourthLower : (10 : ℝ) ^ 9 ≤ (n : ℝ) ^ 4 := by
    have := h5 x hPowerBound
    simp only [zero_mul, zero_add] at this
    exact (this.trans hxn).trans (le_self_pow₀ hn1 (by norm_num))
  have hLogCubeRatioLeN : 2 * Real.log x ^ 3 / Real.log 2 ≤ n := by
    have := hLogCubeThreshold x hNLe
    have e : 2 * Real.log x ^ 3 / Real.log 2 = 2 / Real.log 2 * Real.log x ^ 3 := by ring
    rw [e]; linarith
  have hLinearLogLeN : max CP 0 * Real.log x + 1 ≤ n := by
    have := h7 x hPowAux; rw [pow_one] at this; linarith
  have hAbsBLogLeN : |B| * Real.log x ≤ n := by
    have := hAbsBThreshold x hEightLower; rw [pow_one] at this; linarith
  have hConstSumLeN : (cG : ℝ) + cS + 2 ≤ n := by
    have := hConstSumThreshold x hNinthBound
    simp only [zero_mul, zero_add] at this
    linarith
  have hTPos : 0 < T := lt_of_lt_of_le (pow_pos hx0 _) hT
  have hCutLarge : (1000 : ℝ) * (⌈A'⌉₊ + ⌈powExponent⌉₊ + cG + cS + 20) ≤ cutBoxAtSix := by exact_mod_cast hCutBoxLarge
  have hA : A' ≤ (⌈A'⌉₊ : ℝ) := Nat.le_ceil A'
  have hAC : powExponent ≤ (⌈powExponent⌉₊ : ℝ) := Nat.le_ceil powExponent
  have hCeilANonneg : (0 : ℝ) ≤ ⌈A'⌉₊ := Nat.cast_nonneg _
  have hcGNonneg : (0 : ℝ) ≤ cG := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have hCutLargeA : (1000 : ℝ) * (⌈A'⌉₊ + 32) ≤ cutBoxAtSix := by linarith
  have hCutDiv : powExponent + 20 ≤ (cutBoxAtSix : ℝ) * (1 / 1000) := by linarith
  have hxLeT : x ≤ T := (le_self_pow₀ hx1 (by omega : cutBoxAtSix ≠ 0)).trans hT
  have hOneLeT : 1 ≤ T := by linarith
  have hLogFiveLeLogT : Real.log 5 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have hNegThreeQuartersLe : T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) / 2 := by
    have q : x ^ 1 ≤ T ^ (1 / 4 : ℝ) :=
      AsymptoticBounds.pow_le_rpow_of_pow_le (k := 1) hx1 hT (r := 1 / 4) (by norm_num) (by push_cast; linarith)
    rw [pow_one] at q
    have e : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 4 : ℝ) * T ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hTPos]; norm_num
    rw [e]
    have h0 := Real.rpow_nonneg hTPos.le (-(3 / 4 : ℝ))
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ T ^ (1 / 4 : ℝ) by linarith) h0
    linarith
  have hLogCubeLeX : Real.log x ^ 3 ≤ x := by have := h13 x hxProp; linarith
  have hx3 : x ^ 3 ≤ T ^ (1 / 2000 : ℝ) :=
    AsymptoticBounds.pow_le_rpow_of_pow_le (k := 3) hx1 hT (r := 1 / 2000) (by norm_num) (by push_cast; linarith)
  have hTwoNLogCubeLe : 2 * n * Real.log x ^ 3 ≤ T ^ (1 / 2000 : ℝ) := by
    have hLogCubeNonneg : 0 ≤ Real.log x ^ 3 := pow_nonneg (by linarith) 3
    have a1 : 2 * (n : ℝ) * Real.log x ^ 3 ≤ 2 * x * x := mul_le_mul (by linarith) hLogCubeLeX hLogCubeNonneg (by linarith)
    have a2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ x by linarith) (sq_nonneg x)
    linarith
  have hz : x ≤ T ^ (1 / 2000 : ℝ) := by
    have h1 : x ^ 1 ≤ T ^ (1 / 2000 : ℝ) :=
      AsymptoticBounds.pow_le_rpow_of_pow_le (k := 1) hx1 hT (r := 1 / 2000) (by norm_num) (by push_cast; linarith)
    rwa [pow_one] at h1
  have hyx : x ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 : x ^ 1 ≤ T ^ (1 / 1000 : ℝ) :=
      AsymptoticBounds.pow_le_rpow_of_pow_le (k := 1) hx1 hT (r := 1 / 1000) (by norm_num) (by push_cast; linarith)
    rwa [pow_one] at h1
  have hyz : T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) = T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_add hTPos]; norm_num
  have hXThirtyTwoLeRootT : x ^ 32 ≤ T ^ (1 / 1000 : ℝ) :=
    AsymptoticBounds.pow_le_rpow_of_pow_le (k := 32) hx1 hT (r := 1 / 1000) (by norm_num) (by push_cast; linarith)
  have scaled_y_two_le_two_pow_T_two : T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 := hLargeCoeffThreshold (T ^ (1 / 1000 : ℝ)) (hxFinalBound.trans hyx)
    rw [pow_one, Real.log_rpow hTPos] at h1
    linarith
  have hNFourthCubeLeXTwelve : ((n : ℝ) ^ 4) ^ 3 ≤ x ^ 12 := by
    rw [← pow_mul]; exact pow_le_pow_left₀ hnNonneg hnLeX _
  have hScaledXTwelveLeRootT : 18 * x ^ 12 ≤ T ^ (1 / 1000 : ℝ) := by
    have a1 : x ≤ x ^ 20 := le_self_pow₀ hx1 (by norm_num)
    have a2 := mul_le_mul_of_nonneg_left (show (18 : ℝ) ≤ x ^ 20 by linarith) (pow_nonneg hx0.le 12)
    have e : x ^ 12 * x ^ 20 = x ^ 32 := by ring
    linarith
  have hRootTNonneg : 0 ≤ T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg hTPos.le _
  have scaled_sigma_three_le_n_two : 2 * T ^ (1 / 2000 : ℝ) + ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 3 := by
    have := mul_le_mul_of_nonneg_right (show (36 : ℝ) ≤ T ^ (1 / 2000 : ℝ) by linarith) hRootTNonneg
    linarith
  have hScaledNFourthCubeLe : 12 * ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by linarith
  have second_admissible_scale : T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T / 4 := by
    have q : x ^ 1 ≤ T ^ (999 / 1000 : ℝ) :=
      AsymptoticBounds.pow_le_rpow_of_pow_le (k := 1) hx1 hT (r := 999 / 1000) (by norm_num) (by push_cast; linarith)
    rw [pow_one] at q
    have e : T ^ (1 / 1000 : ℝ) * T ^ (999 / 1000 : ℝ) = T := by
      rw [← Real.rpow_add hTPos]; norm_num
    have hy0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos.le _
    have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ T ^ (999 / 1000 : ℝ) by linarith) hy0
    linarith
  have hxa : 0 ≤ x ^ powExponent := Real.rpow_nonneg hx0.le _
  have second_combined_count_bound : x ^ powExponent * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ T ^ (1 / 1000 : ℝ) := by
    have a1 : (n : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ hnNonneg hnLeX 4
    have a2 : ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ (2 * x) * (4 * x ^ 4) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have a3 : x ≤ x ^ 10 := le_self_pow₀ hx1 (by norm_num)
    have hXFiveMulEightLe := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ x ^ 10 by linarith) (pow_nonneg hx0.le 5)
    have hSuccMulFourthLe : ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ x ^ 15 := by linarith
    have hRpowFifteen : x ^ (15 : ℝ) = x ^ (15 : ℕ) := by exact_mod_cast Real.rpow_natCast x 15
    calc x ^ powExponent * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) = x ^ powExponent * (((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4)) := by ring
      _ ≤ x ^ powExponent * x ^ 15 := mul_le_mul_of_nonneg_left hSuccMulFourthLe hxa
      _ = x ^ (powExponent + 15) := by rw [Real.rpow_add hx0, hRpowFifteen]
      _ ≤ T ^ (1 / 1000 : ℝ) := AsymptoticBounds.rpow_le_rpow_of_pow_le2 hx1 hT (by norm_num) (by linarith)
  have second_scaled_n_two_bound : ((n : ℝ) ^ 4) ^ 3 ≤ x ^ powExponent := by
    have hRpowTwelve : x ^ (12 : ℝ) = x ^ (12 : ℕ) := by exact_mod_cast Real.rpow_natCast x 12
    calc ((n : ℝ) ^ 4) ^ 3 ≤ x ^ 12 := hNFourthCubeLeXTwelve
      _ = x ^ (12 : ℝ) := hRpowTwelve.symm
      _ ≤ x ^ powExponent := Real.rpow_le_rpow_of_exponent_le hx1 hTwelveLeExp
  have hxi : 8 * x⁻¹ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ x by linarith) (inv_nonneg.2 hx0.le)
    rwa [mul_inv_cancel₀ hx0.ne'] at this
  have hRpowNegOne : x ^ (-(1 : ℝ)) = x⁻¹ := Real.rpow_neg_one x
  have class_counts_le_two_pow_Lambda : 2 * T ^ (-(3 / 4 : ℝ)) + T⁻¹ ≤ T ^ (-(7 / 10 : ℝ)) := by
    have hw := Real.rpow_nonneg hTPos.le (-(7 / 10 : ℝ))
    have e1 : T ^ (-(3 / 4 : ℝ)) = T ^ (-(7 / 10 : ℝ)) * T ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add hTPos]; norm_num
    have e2 : T⁻¹ = T ^ (-(7 / 10 : ℝ)) * T ^ (-(3 / 10 : ℝ)) := by
      rw [← Real.rpow_add hTPos, ← Real.rpow_neg_one T]; norm_num
    have hNegTwentiethLeInvX : T ^ (-(1 / 20 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
      AsymptoticBounds.neg_rpow_le_of_pow_le hx1 hT (by norm_num) (by linarith)
    have hNegThreeTenthsLeInvX : T ^ (-(3 / 10 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
      AsymptoticBounds.neg_rpow_le_of_pow_le hx1 hT (by norm_num) (by linarith)
    rw [hRpowNegOne] at hNegTwentiethLeInvX hNegThreeTenthsLeInvX
    rw [e1, e2]
    have c1 := mul_le_mul_of_nonneg_left hNegTwentiethLeInvX hw
    have c2 := mul_le_mul_of_nonneg_left hNegThreeTenthsLeInvX hw
    have hMulLe50 := mul_le_mul_of_nonneg_left hxi hw
    linarith
  refine ⟨hx1, hOneLeLogX, hn1, hnLeX, hNFourthLower, hLogCubeRatioLeN, hLinearLogLeN, hAbsBLogLeN, hConstSumLeN, hTPos, hLogFiveLeLogT, hNegThreeQuartersLe, hTwoNLogCubeLe, scaled_y_two_le_two_pow_T_two, scaled_sigma_three_le_n_two, hScaledNFourthCubeLe, second_admissible_scale, second_combined_count_bound, second_scaled_n_two_bound, class_counts_le_two_pow_Lambda, ?_⟩
  intro η hη hEtaUpper
  have hP := Real.rpow_nonneg hx0.le (-A')
  have f1 : x ^ (-(A' + 1)) = x ^ (-A') * x⁻¹ := by
    rw [show -(A' + 1) = -A' + -1 by ring, Real.rpow_add hx0, hRpowNegOne]
  have hR := Real.rpow_nonneg hx0.le (-(A' + 30))
  have f2 : x ^ (24 : ℕ) * x ^ (-(A' + 30)) ≤ x ^ (-(A' + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have g1 : T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have g2 : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ x ^ (-(A' + 30)) :=
    AsymptoticBounds.neg_rpow_le_of_pow_le hx1 hT (by positivity) (by norm_num; linarith)
  have hSqrtEtaLe : Real.sqrt η ≤ x ^ (-(A' + 30)) := by
    have s1 : Real.sqrt (x ^ (-h₀)) = x ^ (-h₀ * (1 / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    calc Real.sqrt η ≤ Real.sqrt (x ^ (-h₀)) := Real.sqrt_le_sqrt hEtaUpper
      _ = x ^ (-h₀ * (1 / 2)) := s1
      _ ≤ x ^ (-(A' + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hErrorSumNonneg : 0 ≤ T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η :=
    add_nonneg (add_nonneg (Real.rpow_nonneg hTPos.le _) (Real.rpow_nonneg hTPos.le _)) (Real.sqrt_nonneg _)
  have hNPowTwentyFour : ((n : ℝ) ^ 4) ^ 6 ≤ x ^ (24 : ℕ) := by
    rw [← pow_mul]; exact pow_le_pow_left₀ hnNonneg hnLeX _
  have hScaledErrorSumLe : ((n : ℝ) ^ 4) ^ 6 * (T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η) ≤
      x ^ (24 : ℕ) * (3 * x ^ (-(A' + 30))) :=
    mul_le_mul hNPowTwentyFour (by linarith) hErrorSumNonneg (pow_nonneg hx0.le _)
  have hMulLe50 := mul_le_mul_of_nonneg_left hxi hP
  rw [f1] at f2 ⊢
  linarith

end ZetaTheory.ProfileFamilyConstruction.LargeParameterBounds
