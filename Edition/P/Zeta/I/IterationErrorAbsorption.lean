/- Reading edition
Combines negative power comparisons with the iteration parameter bounds to control
accumulated errors by scaled input errors and a remainder of x^(−A1/3).
-/

module
public import P.Zeta.I.IterationParametersAndErrorTerms
public import P.Zeta.I.IterationScaleGrowthBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ErrorPowerBounds

open ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7

theorem rpow_neg_le_of_pow_le {x T s k : ℝ} {weight9 : ℕ} (hT : x ^ weight9 ≤ T) (hx : 1 ≤ x) (hs : 0 < s)
    (hk : k ≤ weight9 * s) : T ^ (-s) ≤ x ^ (-k) := by
  have hx0 : 0 < x := by linarith
  have hTPos4 : 0 < T := lt_of_lt_of_le (pow_pos hx0 weight9) hT
  rw [Real.rpow_neg hTPos4.le, Real.rpow_neg hx0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx0 k) (rpow_le_rpow_of_pow_le hT hx hs hk)

theorem neg_rpow_antitone_base {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : 0 ≤ z) :
    y ^ (-z) ≤ x ^ (-z) := by
  rw [Real.rpow_neg (hx.le.trans hxy), Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx z) (Real.rpow_le_rpow hx.le hxy hz)

theorem rpow_mul_rpow_of_add_eq {x u v w : ℝ} (hx : 0 < x) (h : u + v = w) : x ^ u * x ^ v = x ^ w := by
  rw [← Real.rpow_add hx, h]

end ZetaTheory.DefectVanishesOn.BlockApproximation.ErrorPowerBounds

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7

open ZetaTheory.DefectVanishesOn.BlockApproximation.ErrorPowerBounds

set_option maxHeartbeats 800000 in
theorem iteration_error_absorption : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ threshold5 : ℕ, ∀ weight9 : ℕ, threshold5 ≤ weight9 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), IterationInputBounds C cp ϑ A₁ a x η n m L side →
    ∀ (fixedBound A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (indexType2 upperScale xThird xFinal : ℝ),
    ParameterIdentities C cp A₁ a x η n m side fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal →
    ∀ (T h Y E ρ o ε U δ : ℝ), AmbientScaleBounds weight9 B x a n T h Y E ρ o ε U δ →
      (intermediateError C A r N₀ κ upperScale T o ε ≤ 1 / 4) ∧
      (intermediateError C A r N₀ κ upperScale T o ε * n * (eq' * Real.log 2) ^ 2 ≤ n ^ 2) ∧
      (hEqS C A r N₀ κ upperScale T o ε ≤ 1) ∧
      (10 * hEqS C A r N₀ κ upperScale T o ε + ninthRootIterationError T ≤ fixedBound * ε + x ^ (-(A₁ / 3))) ∧
      (10 * finalError C A r N₀ κ upperScale T o δ + ninthRootIterationError T ≤ fixedBound * δ + x ^ (-(A₁ / 3))) ∧
      (C * finalBlockError C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + ninthRootIterationError T ≤ x ^ (-(A₁ / 3))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈(3 : ℝ) ^ 9 * (|A₁| + 4) + 2 * (|totalScaleExponent C A₁ a| + |A₁| + 6)⌉₊, ?_⟩
  intro weight9 hThresholdCondition B
  by_cases hThetaPos5 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.thetaPos hThetaPos5⟩
  obtain ⟨xThresholdA, hThresholdA⟩ := eventual_iteration_size_bounds C cp ϑ A₁ a
  obtain ⟨xThresholdB, hThresholdB⟩ := eventual_log_power_bounds (8 * C ^ 2) ϑ hThetaPos5
  refine ⟨max (max xThresholdA xThresholdB) (10 ^ 9 * |C| ^ 9 + 2), ?_⟩
  intro x hx η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal w
    T hh Y E ρ o ε U δ hw
  have hxa : xThresholdA ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : xThresholdB ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc : 10 ^ 9 * |C| ^ 9 + 2 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hInitialBound, hLeXSecond, hXSecondUpper, hIntermediateLe, hLeXPow, hNZeroKappaBound, -, -, -, -, hParameterBound2, -, -, -, hnx, hTwiceRLeN, -, -, -, -⟩ :=
    hThresholdA x hxa η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal w
  obtain ⟨hLogSixLowerBound, hThresholdAux, -⟩ := hThresholdB x hxb
  have hC : 1 ≤ C := h0.oneLeC
  have hCNonneg : 0 ≤ C := by linarith
  have hA₁ : 20 ≤ A₁ := h0.twentyLeAOne
  have hx1 : 1 ≤ x := h0.oneLeX
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg hCNonneg] at hxc
  have hCLeCSq : C ≤ C ^ 2 := by nlinarith [mul_nonneg hCNonneg (sub_nonneg.2 hC)]
  have hCSqLeCCube : C ^ 2 ≤ C ^ 3 := by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.2 hC)]
  have hCCubeLeFourth : C ^ 3 ≤ C ^ 4 := by nlinarith [mul_nonneg (pow_nonneg hCNonneg 3) (sub_nonneg.2 hC)]
  have hCCubeLeNinth : C ^ 3 ≤ C ^ 9 := pow_le_pow_right₀ hC (by norm_num)
  have hCSqNonneg : 0 ≤ C ^ 2 := sq_nonneg C
  have hCCubeNonneg : 0 ≤ C ^ 3 := pow_nonneg hCNonneg 3
  have hxC : 10 ^ 9 * C ^ 3 ≤ x := by linarith
  have hMaxAFourNonneg : 0 ≤ baseExponent5 a := by unfold baseExponent5; have := le_max_right a 4; linarith
  have hActionNonneg : 0 ≤ totalScaleExponent C A₁ a := by
    unfold totalScaleExponent
    have : 0 ≤ 200 * C * baseExponent5 a * (scaleExponent4 C A₁ : ℝ) ^ 3 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCNonneg) hMaxAFourNonneg) (by positivity)
    linarith
  have hParameterSumLeThreshold : (3 : ℝ) ^ 9 * (|A₁| + 4) + 2 * (|totalScaleExponent C A₁ a| + |A₁| + 6) ≤ weight9 :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hThresholdCondition)
  rw [abs_of_nonneg hActionNonneg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ A₁),
    show (3 : ℝ) ^ 9 = 19683 by norm_num] at hParameterSumLeThreshold
  have hT : x ^ weight9 ≤ T := hw.hundred_le_T
  have hTPos4 : 0 < T := lt_of_lt_of_le (pow_pos hx0 weight9) hT
  have hε0 : 0 ≤ ε := hw.hEpsNonneg3
  have hDeltaNonneg : 0 ≤ δ := hw.firstNonneg
  have hONonneg : 0 ≤ o := hw.oNonneg
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = x ^ (-(A₁ + 4)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = x ^ (-(A₁ / 3)) := ⟨_, rfl⟩
  rw [← hQ]
  have hqNonneg : 0 ≤ q := by rw [hq]; exact (Real.rpow_pos_of_pos hx0 _).le
  have hQNonneg : 0 ≤ Q := by rw [hQ]; exact (Real.rpow_pos_of_pos hx0 _).le
  have hQLeOne : Q ≤ 1 := by rw [hQ]; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hq4 : q * x ^ 4 ≤ Q := by
    rw [hq, hQ, ← Real.rpow_natCast,
      rpow_mul_rpow_of_add_eq hx0 (show -(A₁ + 4) + ((4 : ℕ) : ℝ) = -A₁ by push_cast; ring)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hqMulXEightLeOne : q * x ^ 8 ≤ 1 := by
    rw [hq, ← Real.rpow_natCast,
      rpow_mul_rpow_of_add_eq hx0 (show -(A₁ + 4) + ((8 : ℕ) : ℝ) = 4 - A₁ by push_cast; ring)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hXLeXFourth : x ≤ x ^ 4 := le_self_pow₀ hx1 (by norm_num)
  have hxq : x * q ≤ Q := by linarith [mul_le_mul_of_nonneg_right hXLeXFourth hqNonneg]
  have hK : 10 ^ 9 * C ^ 3 * q ≤ Q := by linarith [mul_le_mul_of_nonneg_right hxC hqNonneg]
  have hTTermLeQ : ninthRootIterationError T ≤ q := by
    rw [hq]; unfold ninthRootIterationError
    exact rpow_neg_le_of_pow_le hT hx1 (by norm_num) (by norm_num; linarith)
  have hTTermNonneg : 0 ≤ ninthRootIterationError T := by unfold ninthRootIterationError; exact (Real.rpow_pos_of_pos hTPos4 _).le
  have ho : o ≤ x ^ (-(totalScaleExponent C A₁ a + A₁ + 6)) :=
    le_trans hw.scaled_neg_pow_le_neg_pow (rpow_neg_le_of_pow_le hT hx1 (by norm_num) (by linarith))
  have hTNegNineTenthsLeXPow : T ^ (-(9 / 10 : ℝ)) ≤ x ^ (-(A₁ + 6)) :=
    rpow_neg_le_of_pow_le hT hx1 (by norm_num) (by linarith)
  have hInvTLeXPow : T⁻¹ ≤ x ^ (-(totalScaleExponent C A₁ a + A₁ + 4)) := by
    have := rpow_neg_le_of_pow_le (s := 1) (k := totalScaleExponent C A₁ a + A₁ + 4) hT hx1 (by norm_num)
      (by linarith)
    rwa [Real.rpow_neg_one] at this
  have hXSecondLeXPow : upperScale ≤ x ^ totalScaleExponent C A₁ a := hXSecondUpper.trans (hIntermediateLe.trans hLeXPow)
  have hP1 : 1 ≤ x ^ totalScaleExponent C A₁ a := Real.one_le_rpow hx1 hActionNonneg
  have hNZeroKappaLeXPow : (N₀ : ℝ) * κ ≤ x ^ totalScaleExponent C A₁ a := by push_cast at hNZeroKappaBound; linarith
  have hsq : Real.sqrt ((N₀ : ℝ) * κ) ≤ x ^ totalScaleExponent C A₁ a := by
    calc Real.sqrt ((N₀ : ℝ) * κ) ≤ Real.sqrt ((x ^ totalScaleExponent C A₁ a) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = x ^ totalScaleExponent C A₁ a := Real.sqrt_sq (by linarith)
  have hN' : (N' : ℝ) ≤ x ^ totalScaleExponent C A₁ a := hParameterBound2.trans hLeXPow
  have hTermNonneg4 : 0 ≤ errorBound6 N₀ κ T o := by
    unfold errorBound6
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hONonneg) (Real.rpow_pos_of_pos hTPos4 _).le
  have hErrorLeTwiceXPow : errorBound6 N₀ κ T o ≤ 2 * x ^ (-(A₁ + 6)) := by
    unfold errorBound6
    have h1 : Real.sqrt ((N₀ : ℝ) * κ) * o ≤ x ^ totalScaleExponent C A₁ a * x ^ (-(totalScaleExponent C A₁ a + A₁ + 6)) :=
      mul_le_mul hsq ho hONonneg (by linarith)
    rw [rpow_mul_rpow_of_add_eq hx0 (show totalScaleExponent C A₁ a + -(totalScaleExponent C A₁ a + A₁ + 6) = -(A₁ + 6) by ring)] at h1
    linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hNNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hTwoRLeN : (2 : ℝ) * r ≤ n := by exact_mod_cast hTwiceRLeN
  have hr : (r : ℝ) ≤ x := by linarith
  have hRSqLeXSq : (r : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have hx2 : x ^ 2 * x ^ (-(A₁ + 6)) = q := by
    rw [hq, ← Real.rpow_natCast,
      rpow_mul_rpow_of_add_eq hx0 (show ((2 : ℕ) : ℝ) + -(A₁ + 6) = -(A₁ + 4) by push_cast; ring)]
  have hRSqMulErrorNonneg : 0 ≤ (r : ℝ) ^ 2 * errorBound6 N₀ κ T o := mul_nonneg (sq_nonneg _) hTermNonneg4
  have hO : (r : ℝ) ^ 2 * errorBound6 N₀ κ T o ≤ 2 * q := by
    have := mul_le_mul hRSqLeXSq hErrorLeTwiceXPow hTermNonneg4 (sq_nonneg x)
    linarith
  have hA : A = A₁ + 4 := w.hAEq11
  have hXLeXSecond : x ≤ upperScale := hInitialBound.trans hLeXSecond
  have hXSecondNegAPosOrZero : 0 ≤ upperScale ^ (-A) := (Real.rpow_pos_of_pos (by linarith) _).le
  have hG : upperScale ^ (-A) ≤ q := by rw [hA, hq]; exact neg_rpow_antitone_base hx0 hXLeXSecond (by linarith)
  have hInvTLeQ : T⁻¹ ≤ q :=
    hInvTLeXPow.trans (by rw [hq]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hNPrimeMulInvTLeQ : (N' : ℝ) * T⁻¹ ≤ q := by
    have := mul_le_mul hN' hInvTLeXPow (inv_nonneg.2 hTPos4.le) (by linarith)
    rw [rpow_mul_rpow_of_add_eq hx0 (show totalScaleExponent C A₁ a + -(totalScaleExponent C A₁ a + A₁ + 4) = -(A₁ + 4) by ring)] at this
    rw [hq]; exact this
  have hEightCSqLogXSixLeN : 8 * C ^ 2 * Real.log x ^ 6 ≤ n := hLogSixLowerBound.trans h0.hNBound5
  have hLogXNonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hOneLeLogXSix : 1 ≤ Real.log x ^ 6 := one_le_pow₀ (by linarith)
  have hLogXSixNonneg : 0 ≤ Real.log x ^ 6 := pow_nonneg hLogXNonneg 6
  have hEightCSqLeN : 8 * C ^ 2 ≤ n := by linarith [mul_le_mul_of_nonneg_left hOneLeLogXSix (by positivity : (0 : ℝ) ≤ 8 * C ^ 2)]
  have hnpos : (0 : ℝ) < n := by linarith
  have hEpsilonNSqLeOne : ε * (n : ℝ) ^ 2 ≤ 1 := by
    have hEpsilonBound := hw.epsBound
    rw [Real.rpow_neg hNNonneg, Real.rpow_two] at hEpsilonBound
    calc ε * (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hEpsilonBound (sq_nonneg _)
      _ = 1 := inv_mul_cancel₀ (pow_pos hnpos 2).ne'
  have hSixtyFourCFourEpsLeOne : 64 * (C ^ 4 * ε) ≤ 1 := by
    have hSixtyFourCFourLeNSq : 64 * C ^ 4 ≤ (n : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hEightCSqLeN 2
      have e : (8 * C ^ 2) ^ 2 = 64 * C ^ 4 := by ring
      linarith
    linarith [mul_le_mul_of_nonneg_right hSixtyFourCFourLeNSq hε0]
  have hCf : 10 * C ^ 3 ≤ fixedBound := by
    rw [w.squareSiteEq]; unfold squareSite2
    have h1 : 0 ≤ 100 * C ^ 4 * (1 / cp) := mul_nonneg (by positivity) (one_div_pos.2 h0.cpPos).le
    have h2 : (0 : ℝ) ≤ (logTwoCeilMargin C : ℝ) := Nat.cast_nonneg _
    have e : 100 * C ^ 4 * (1 + 1 / cp) = 100 * C ^ 4 + 100 * C ^ 4 * (1 / cp) := by ring
    linarith
  have heU : intermediateError C A r N₀ κ upperScale T o ε
      = C ^ 2 * ε + C * ninthRootIterationError T + C * ((r : ℝ) ^ 2 * errorBound6 N₀ κ T o) + upperScale ^ (-A) := by
    unfold intermediateError; ring
  have hEpsilonExpansion : hEqS C A r N₀ κ upperScale T o ε = C ^ 3 * ε + C ^ 2 * ninthRootIterationError T
      + C ^ 2 * ((r : ℝ) ^ 2 * errorBound6 N₀ κ T o) + C * upperScale ^ (-A) + C * ninthRootIterationError T := by
    unfold hEqS intermediateError; ring
  have hDeltaExpansion : finalError C A r N₀ κ upperScale T o δ = C ^ 3 * δ + C ^ 2 * ninthRootIterationError T
      + C ^ 2 * ((r : ℝ) ^ 2 * errorBound6 N₀ κ T o) + C * upperScale ^ (-A) + C * ninthRootIterationError T := by
    unfold finalError; ring
  have p1 := mul_le_mul_of_nonneg_left hTTermLeQ hCNonneg
  have p2 := mul_le_mul_of_nonneg_left hO hCNonneg
  have hCSqMulBound := mul_le_mul_of_nonneg_left hTTermLeQ hCSqNonneg
  have hCSqMulOBound := mul_le_mul_of_nonneg_left hO hCSqNonneg
  have hCMulGBound := mul_le_mul_of_nonneg_left hG hCNonneg
  have hComparisonMulQ := mul_le_mul_of_nonneg_right hCLeCSq hqNonneg
  have hCSqMulQLeCCubeMulQ := mul_le_mul_of_nonneg_right hCSqLeCCube hqNonneg
  have hQLeCMulQ := mul_le_mul_of_nonneg_right hC hqNonneg
  have hCCubeEpsLeCFourEps := mul_le_mul_of_nonneg_right hCCubeLeFourth hε0
  have hCSqEpsLeCFourEps := mul_le_mul_of_nonneg_right (hCSqLeCCube.trans hCCubeLeFourth) hε0
  have p11 := mul_le_mul_of_nonneg_right hCf hε0
  have hCfMulDelta := mul_le_mul_of_nonneg_right hCf hDeltaNonneg
  have hCCubeDeltaLeCFourDelta := mul_le_mul_of_nonneg_right hCCubeLeFourth hDeltaNonneg
  have he0 : 0 ≤ intermediateError C A r N₀ κ upperScale T o ε := by
    rw [heU]
    have := mul_nonneg hCSqNonneg hε0; have := mul_nonneg hCNonneg hTTermNonneg; have := mul_nonneg hCNonneg hRSqMulErrorNonneg
    linarith
  have heB : intermediateError C A r N₀ κ upperScale T o ε ≤ C ^ 2 * ε + 4 * (C * q) := by rw [heU]; linarith
  have hLogXLeX : Real.log x ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hLogXSixLeXSix : Real.log x ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ hLogXNonneg hLogXLeX 6
  have hNLeX : (n : ℝ) ≤ x := by linarith
  have heqs : (eq' : ℝ) ≤ side := by
    have : eq' ≤ side := by rw [w.eq_eq]; exact Nat.sub_le _ _
    exact_mod_cast this
  have hLogTwoBounds : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 :=
    ⟨Real.log_nonneg (by norm_num), by have := Real.log_two_lt_d9; norm_num at this; linarith⟩
  have hS : ((eq' : ℝ) * Real.log 2) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
    have h1 : (eq' : ℝ) * Real.log 2 ≤ 2 * n * Real.log x ^ 3 := by
      have := h0.hSideLe
      have : (eq' : ℝ) * Real.log 2 ≤ eq' := mul_le_of_le_one_right (Nat.cast_nonneg _) hLogTwoBounds.2
      linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg eq') hLogTwoBounds.1) h1 2
    calc _ ≤ (2 * n * Real.log x ^ 3) ^ 2 := h2
      _ = 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by ring
  have h32 : 32 * C ≤ x := by linarith
  have hNLogXSixLeXSeven : (n : ℝ) * Real.log x ^ 6 ≤ x ^ 7 := by
    have := mul_le_mul hNLeX hLogXSixLeXSix hLogXSixNonneg hx0.le
    calc _ ≤ x * x ^ 6 := this
      _ = x ^ 7 := by ring
  have hThirtyTwoCQNLogXSixLeOne : 32 * C * q * ((n : ℝ) * Real.log x ^ 6) ≤ 1 := by
    have k := mul_le_mul h32 (mul_le_mul_of_nonneg_left hNLogXSixLeXSeven hqNonneg)
      (mul_nonneg hqNonneg (mul_nonneg hNNonneg hLogXSixNonneg)) hx0.le
    have e : x * (q * x ^ 7) = q * x ^ 8 := by ring
    linarith
  have hLogSqTermLeNSq : intermediateError C A r N₀ κ upperScale T o ε * n * ((eq' : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hErrorNLogTwoSqBound : intermediateError C A r N₀ κ upperScale T o ε * n * ((eq' : ℝ) * Real.log 2) ^ 2
        ≤ intermediateError C A r N₀ κ upperScale T o ε * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg he0 hNNonneg)
    have hErrorNLogXSixBound : intermediateError C A r N₀ κ upperScale T o ε * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)
        ≤ (C ^ 2 * ε + 4 * (C * q)) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heB hNNonneg)
      positivity
    have hEpsilonNSqProductBound : (ε * (n : ℝ) ^ 2) * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6))
        ≤ 1 * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6)) :=
      mul_le_mul_of_nonneg_right hEpsilonNSqLeOne (by positivity)
    have hBoundMulN := mul_le_mul_of_nonneg_right hEightCSqLogXSixLeN hNNonneg
    have hUpperMulNSq := mul_le_mul_of_nonneg_right hThirtyTwoCQNLogXSixLeOne (sq_nonneg (n : ℝ))
    have hEpsilonQProductBound : (C ^ 2 * ε + 4 * (C * q)) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)
        = (ε * (n : ℝ) ^ 2) * (4 * C ^ 2 * ((n : ℝ) * Real.log x ^ 6))
          + (32 * C * q * ((n : ℝ) * Real.log x ^ 6)) * (n : ℝ) ^ 2 / 2 := by ring
    linarith
  have hCombinedErrorBound : C * finalBlockError C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + ninthRootIterationError T
      = C ^ 3 * ((r : ℝ) ^ 3 * Real.sqrt (x ^ (-A₁))) + C ^ 3 * ((r : ℝ) ^ 2 * errorBound6 N₀ κ T o)
        + 2 * (C ^ 2 * ninthRootIterationError T) + C ^ 3 * T⁻¹ + C ^ 3 * ((N' : ℝ) * T⁻¹) + ninthRootIterationError T := by
    unfold finalBlockError; simp only [div_eq_mul_inv]; ring
  have hs : Real.sqrt (x ^ (-A₁)) = x ^ (-A₁ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hr' : (r : ℝ) ≤ x ^ (0.95 : ℝ) / 2 := by have := h0.scaled_linear_term_le_fourth_pow; linarith
  have hRCubeLeXPowDivEight : (r : ℝ) ^ 3 ≤ x ^ (2.85 : ℝ) / 8 := by
    have := pow_le_pow_left₀ hr0 hr' 3
    have e : (x ^ (0.95 : ℝ) / 2) ^ 3 = x ^ (2.85 : ℝ) / 8 := by
      rw [div_pow, ← Real.rpow_natCast (x ^ (0.95 : ℝ)) 3, ← Real.rpow_mul hx0.le]; norm_num
    linarith
  have hXPowProductLeQMulXPow : x ^ (2.85 : ℝ) * x ^ (-A₁ / 2) ≤ Q * x ^ (-(1 / 3 : ℝ)) := by
    rw [hQ, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num; linarith)
  have hu0 : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx0 _
  have hu3 : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hThousandCCubeLeXThird : 1000 * C ^ 3 ≤ x ^ ((1 : ℝ) / 3) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hu0.le
    rw [hu3]
    have e : (1000 * C ^ 3) ^ 3 = 10 ^ 9 * C ^ 9 := by ring
    rw [e]; linarith
  have hCCubeInvXThirdBound : C ^ 3 * x ^ (-(1 / 3 : ℝ)) ≤ 1 / 1000 := by
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_iff₀ hu0]; linarith
  have hs0 : 0 ≤ x ^ (-A₁ / 2) := (Real.rpow_pos_of_pos hx0 _).le
  have m1 : C ^ 3 * ((r : ℝ) ^ 3 * x ^ (-A₁ / 2)) ≤ C ^ 3 * (x ^ (2.85 : ℝ) / 8 * x ^ (-A₁ / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRCubeLeXPowDivEight hs0) hCCubeNonneg
  have hCCubeMulBound := mul_le_mul_of_nonneg_left hXPowProductLeQMulXPow hCCubeNonneg
  have hQMulVBound := mul_le_mul_of_nonneg_left hCCubeInvXThirdBound hQNonneg
  have hCCubeMulOBound := mul_le_mul_of_nonneg_left hO hCCubeNonneg
  have hCCubeMulAuxBound := mul_le_mul_of_nonneg_left hInvTLeQ hCCubeNonneg
  have hCCubeMulTBound := mul_le_mul_of_nonneg_left hNPrimeMulInvTLeQ hCCubeNonneg
  refine ⟨?_, hLogSqTermLeNSq, ?_, ?_, ?_, ?_⟩
  · rw [heU]; linarith
  · rw [hEpsilonExpansion]; linarith
  · rw [hEpsilonExpansion]; linarith
  · rw [hDeltaExpansion]; linarith
  · rw [hCombinedErrorBound, hs]; linarith

end ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7
