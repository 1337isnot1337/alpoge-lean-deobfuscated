/- Reading edition
For sufficiently large x and x^ϑ ≤ n ≤ x⁰·⁹, bounds a branch total by a leading term plus
explicit logarithmic contributions in n and x.
-/

module

public import P.Zeta.D.DyadicDepthPowerBounds

@[expose] public section

open scoped NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le

open ZetaTheory ZetaTheory.GridApproximation ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem symmetricTowerExcess (w₀ : Setup2 L) (ϖ : 𝓞 L) {β₀ : ℝ} (hβ₀ : 0 < β₀) (hFrickeTransform : β₀ ≤ 1 / 100) (C : ℝ)
    {ϑ δ : ℝ} (hTheta13 : 0 < ϑ) (hδ : 0 < δ) {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    ∀ W weightTotal K₀ : ℝ, 0 ≤ W → W ≤ ((N * n * M : ℕ) : ℝ) * n →
    ((N * n * M * ((fiftyTimes n + 1) * 2 ^ binaryPrecision A x) : ℕ) : ℝ) ≤ 61 * K₀ →
    (2 : ℝ) ^ binaryPrecision A x / (64 * n) * stageCount2 (Fintype.card (L ≃ₐ[ℚ] L)) n * W -
        Fintype.card (L ≃ₐ[ℚ] L) * ((N * n * M : ℕ) : ℝ) * (fiftyTimes n + 1) * (4 * n) ≤ weightTotal →
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ lq logUpper : ℝ, x ^ 2 ≤ lq → lq ≤ 2 * x ^ 2 → x ^ 2 ≤ logUpper →
    logUpper ≤ lq + logHeightBound w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ eL : ℝ, 0 ≤ eL → eL ≤ 1 →
      heightConst (binaryPrecision A x) (64 * n) (invSqrtGridCard N n M)
          (heightBudget5 (Fintype.card (L ≃ₐ[ℚ] L)) n (invSqrtGridCard N n M)
            (h * W * logUpper + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
              (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
            (x ^ c₀) h ν (assemblyConstant w₀ ϖ) eL) (x ^ c₀) ≤
        h * weightTotal * lq + K₀ * h * n ^ 2 *
          (1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + logHeightBound w₀ ϖ + |assemblyConstant w₀ ϖ| + 1) * Real.log n +
            δ * Real.log x) := by
  classical
  have hOneLeAutCard : (1 : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hGenericFiberNonneg : 0 ≤ logHeightBound w₀ ϖ := by
    unfold logHeightBound
    have : 0 ≤ Real.log (max (baseAssemblyConstant w₀ ϖ) 4) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    linarith
  have hc0 : 0 < 32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) := by positivity
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) hTheta13).bound hc0)
  refine ⟨max (max x₁ 3) (max (max (Real.exp (1 / ϑ))
    ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) / (128 * (δ / 488))))
    (max ((4 * A + 28) / (δ / 488)) (5 * |assemblyConstant w₀ ϖ| / (δ / 488)))), ?_⟩
  intro x hx n hn1 hxn hN0 N M hN hM hPa W weightTotal K₀ hWNeZero hPowerEstimate hK hValid h hLower hHPowLower lq logUpper hLqLower hLqUpper
    sign_estimate hSignEstimate ν hNuNonneg6 hNuTwo eL hELNonneg hELLeOne
  have hxa := le_trans (le_max_left _ _) hx
  have hxb := le_trans (le_max_right _ _) hx
  have hXOneLeX : x₁ ≤ x := le_trans (le_max_left _ _) hxa
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hxa
  have hxc := le_trans (le_max_left _ _) hxb
  have hxd := le_trans (le_max_right _ _) hxb
  have hxe : Real.exp (1 / ϑ) ≤ x := le_trans (le_max_left _ _) hxc
  have hAutCardDivLeX : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) / (128 * (δ / 488)) ≤ x :=
    le_trans (le_max_right _ _) hxc
  have hxA : (4 * A + 28) / (δ / 488) ≤ x := le_trans (le_max_left _ _) hxd
  have hAbsTermDivLeX : 5 * |assemblyConstant w₀ ϖ| / (δ / 488) ≤ x := le_trans (le_max_right _ _) hxd
  rw [div_le_iff₀ (by positivity)] at hAutCardDivLeX hxA hAbsTermDivLeX
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hOneLeLogX : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hInvThetaLeLogX : 1 / ϑ ≤ Real.log x := by
    rw [← Real.log_exp (1 / ϑ)]; exact Real.log_le_log (Real.exp_pos _) hxe
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hNPos : (0 : ℝ) < n := by linarith
  have hOneLeLogN : 1 ≤ Real.log n := by
    have h1 : Real.log (x ^ ϑ) ≤ Real.log n := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hxn
    rw [Real.log_rpow hx0] at h1
    have h2 : ϑ * (1 / ϑ) ≤ ϑ * Real.log x := mul_le_mul_of_nonneg_left hInvThetaLeLogX hTheta13.le
    rw [mul_one_div_cancel hTheta13.ne'] at h2
    linarith
  have hlo : 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log x ^ 3 ≤ δ / 488 * n := by
    have h1 := hx₁ x hXOneLeX
    have hExpEqPow2 : Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log x) 3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _), hExpEqPow2] at h1
    have h2 : Real.log x ^ 3 ≤ 32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) * n :=
      (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hxn hc0.le))
    calc 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log x ^ 3
        ≤ 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          (32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) * n) := by gcongr
      _ = δ / 488 * n := by field_simp
  have hP1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul hN hn1) hM : 1 * 1 * 1 ≤ N * n * M)
  have hProductLeXPow : ((N * n * M : ℕ) : ℝ) ≤ x ^ c₀ := by
    refine hPa.trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
    linarith [le_abs_self aQ]
  have hxS : x ≤ x ^ c₀ := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ])
  have hScaledXPowLeTwoPow : 1024 * x ^ 7 ≤ (2 : ℝ) ^ binaryPrecision A x := by
    have h1 := pow_dyadicDepth_lower hA hx1
    have h2 : x ^ (7 : ℝ) ≤ x ^ (2 * A + 7) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h3 : x ^ (7 : ℝ) = x ^ (7 : ℕ) := by exact_mod_cast Real.rpow_natCast x 7
    rw [h3] at h2; linarith
  have hg : (binaryPrecision A x : ℝ) ≤ (4 * A + 25) * x := by
    have h1 := dyadicDepth_le_log_bound hA hx1
    have h2 : Real.logb 2 x ≤ 2 * x := by
      rw [Real.logb]
      have hHalfLtLogTwo : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hLogXLeX : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
      rw [div_le_iff₀ (by linarith)]
      have h4 := mul_lt_mul_of_pos_left hHalfLtLogTwo (by linarith : (0 : ℝ) < 2 * x)
      linarith only [h4, hLogXLeX]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * A + 7)
    linarith only [h1, h3, hx1]
  have hg0 : (0 : ℝ) ≤ (binaryPrecision A x : ℝ) := Nat.cast_nonneg _
  have hnp : ((stageCount2 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℕ) : ℝ) =
      26 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * n * (50 * n + 1) := by
    have h2 : fiftyTimes n * (fiftyTimes n + 1) / 2 = 25 * n * (50 * n + 1) := by
      unfold fiftyTimes; exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
    unfold stageCount2; rw [h2]; unfold fiftyTimes; push_cast; ring
  have hCoeffEqInvSqrt : ((invSqrtGridCard N n M : NNReal) : ℝ) = (Real.sqrt ((N * n * M : ℕ) : ℝ))⁻¹ := by
    unfold invSqrtGridCard
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (by linarith) _), Real.rpow_neg (by linarith),
      Real.sqrt_eq_rpow]
  unfold heightConst heightBudget5
  rw [hCoeffEqInvSqrt, hnp]
  rw [hnp] at hValid
  simp only [div_inv_eq_mul]
  simp only [fiftyTimes, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow]
    at hValid hK hP1 hProductLeXPow hPowerEstimate ⊢
  have hss : Real.sqrt ((N : ℝ) * n * M) * Real.sqrt ((N : ℝ) * n * M) = (N : ℝ) * n * M :=
    Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt ((N : ℝ) * n * M) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hP1
  generalize hcc : assemblyConstant w₀ ϖ = cc at *
  generalize hGenericFiberEq4 : logHeightBound w₀ ϖ = logCoeff4 at *
  generalize hsg : Real.sqrt ((N : ℝ) * n * M) = s at *
  generalize hPGood : (N : ℝ) * n * M = P at *
  generalize third_joint_of_generation_and_bounds : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d at *
  generalize hDegreeEstimate : (2 : ℝ) ^ binaryPrecision A x = T at *
  generalize hCellDef : x ^ c₀ = S at *
  generalize hgg : (binaryPrecision A x : ℝ) = g at *
  generalize exists_homogenization12 : (n : ℝ) = m at *
  clear hx hxa hxb hxc hxd hx₁ hc0 hCoeffEqInvSqrt hxe hInvThetaLeLogX hXOneLeX hN0
  have hm : (1 : ℝ) ≤ m := hn
  have hm0 : (0 : ℝ) < m := by linarith only [hm]
  have hs0 : (0 : ℝ) < s := by linarith only [hs1]
  have hP0 : (0 : ℝ) < P := by linarith only [hP1]
  have hDPos : (0 : ℝ) < d := by linarith only [hOneLeAutCard]
  have hTPos : (0 : ℝ) < T := by have := pow_pos hx0 7; linarith only [this, hScaledXPowLeTwoPow]
  have hS1 : (1 : ℝ) ≤ S := by linarith only [hxS, hx1]
  have hS0 : (0 : ℝ) < S := by linarith only [hS1]
  have hHPos : (0 : ℝ) < h := by linarith only [hLower]
  have hLqNonneg : (0 : ℝ) ≤ lq := by have := pow_pos hx0 2; linarith only [this, hLqLower]
  have hLogMNonneg : 0 ≤ Real.log m := by linarith only [hOneLeLogN]
  have hsP : s ≤ P := by
    have := mul_le_mul_of_nonneg_left hs1 hs0.le; linarith only [this, hss]
  have hε : (0 : ℝ) < δ / 488 := by positivity
  have hScaledLqTermLe : h * lq * (d * P * (50 * m + 1) * (4 * m)) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by
    have hXLePowFive : x ≤ x ^ 5 := le_self_pow₀ hx1 (by norm_num)
    have hDLeScaledXPowFive : d ≤ 128 * (δ / 488) * x ^ 5 := by
      have := mul_le_mul_of_nonneg_right hXLePowFive (by positivity : (0 : ℝ) ≤ 128 * (δ / 488))
      linarith only [this, hAutCardDivLeX]
    have hMulDBound : 8 * x ^ 2 * d ≤ 8 * x ^ 2 * (128 * (δ / 488) * x ^ 5) :=
      mul_le_mul_of_nonneg_left hDLeScaledXPowFive (by positivity)
    have hScaledSeventhLe : 1024 * x ^ 7 * (δ / 488) ≤ T * (δ / 488) := mul_le_mul_of_nonneg_right hScaledXPowLeTwoPow hε.le
    have hSeventhIdentity : 8 * x ^ 2 * (128 * (δ / 488) * x ^ 5) = 1024 * x ^ 7 * (δ / 488) := by ring
    have hLogMulDLe : lq * d ≤ 2 * x ^ 2 * d := mul_le_mul_of_nonneg_right hLqUpper hDPos.le
    have hScaledTLeMul : T * (δ / 488) ≤ T * (δ / 488) * m := le_mul_of_one_le_right (by positivity) hm
    have hFourLqDLe : lq * d * 4 ≤ T * (δ / 488) * m := by linarith only [hMulDBound, hScaledSeventhLe, hSeventhIdentity, hLogMulDLe, hScaledTLeMul]
    calc h * lq * (d * P * (50 * m + 1) * (4 * m))
        = (h * P * (50 * m + 1) * m) * (lq * d * 4) := by ring
      _ ≤ (h * P * (50 * m + 1) * m) * (T * (δ / 488) * m) :=
          mul_le_mul_of_nonneg_left hFourLqDLe (by positivity)
      _ = P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by ring
  have hLinearLogSumNonneg : 0 ≤ logCoeff4 * m + Real.log x ^ 3 :=
    add_nonneg (mul_nonneg hGenericFiberNonneg hm0.le) (pow_nonneg (by linarith only [hOneLeLogX]) 3)
  have hScaledLogSumLe2 : 13 / 32 * d * (50 * m + 1) * T * h * W * (logCoeff4 * m + Real.log x ^ 3) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (13 / 32 * d * logCoeff4 + δ / 488) := by
    have hScaledLogSumLe : 13 / 32 * d * (50 * m + 1) * T * h * W * (logCoeff4 * m + Real.log x ^ 3) ≤
        13 / 32 * d * (50 * m + 1) * T * h * (P * m) * (logCoeff4 * m + Real.log x ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowerEstimate (by positivity)) hLinearLogSumNonneg
    have hScaledLower := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ P * (50 * m + 1) * T * h * m)
    linarith only [hScaledLogSumLe, hScaledLower]
  have hTs : T / (64 * m) * s ≤ P * (50 * m + 1) * T * m ^ 2 := by
    have t1 : T / (64 * m) ≤ T := div_le_self hTPos.le (by linarith only [hm])
    have t2 : 1 ≤ (50 * m + 1) * m ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hm]) (one_le_pow₀ hm)
    calc T / (64 * m) * s ≤ T * P := mul_le_mul t1 hsP hs0.le hTPos.le
      _ ≤ T * P * ((50 * m + 1) * m ^ 2) := le_mul_of_one_le_right (by positivity) t2
      _ = P * (50 * m + 1) * T * m ^ 2 := by ring
  have hY : S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46 ≤ δ / 488 * h := by
    have p1 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have p2 : S ^ 31 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have hPowFortyLeFortySeven : S ^ 40 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have hPowFortyEightLeFifty : S ^ 48 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    have hGPowTermLe : g * S ^ 46 ≤ (4 * A + 25) * S * S ^ 46 :=
      mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left hxS (by linarith only [hA])))
        (by positivity)
    have q0 : x * (δ / 488) ≤ δ / 488 * S := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hxS hε.le
    have hCoeffPowTermLe : (4 * A + 28) * S ^ 47 ≤ δ / 488 * S * S ^ 47 :=
      mul_le_mul_of_nonneg_right (hxA.trans q0) (by positivity)
    have e1 : (4 * A + 25) * S * S ^ 46 = (4 * A + 25) * S ^ 47 := by ring
    have e2 : δ / 488 * S * S ^ 47 = δ / 488 * S ^ 48 := by ring
    have hScaledPowLeH : δ / 488 * S ^ 48 ≤ δ / 488 * h := mul_le_mul_of_nonneg_left (hPowFortyEightLeFifty.trans hHPowLower) hε.le
    linarith only [p1, p2, hPowFortyLeFortySeven, hGPowTermLe, hCoeffPowTermLe, hScaledPowLeH, e1, e2]
  have hPowerSumNonneg : 0 ≤ S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46 := by positivity
  have hScaledPowerSumLe : T / (64 * m) * s * (S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by
    calc _ ≤ (P * (50 * m + 1) * T * m ^ 2) * (δ / 488 * h) :=
          mul_le_mul hTs hY hPowerSumNonneg (by positivity)
      _ = _ := by ring
  have hy1 : 1 ≤ 2 * h * S ^ 5 * s := by
    have h0 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have h1 : 1 ≤ h * S ^ 5 := one_le_mul_of_one_le_of_one_le hLower h0
    have h2 : 1 ≤ h * S ^ 5 * s := one_le_mul_of_one_le_of_one_le h1 hs1
    linarith only [h2]
  have hSquareLogSumNonneg : 0 ≤ h * s * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 * s) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (Real.log_nonneg hy1))
  have hq : (ν + 3 * eL + 2) ^ 2 ≤ 4050 * d * m ^ 4 := by
    have hdm : 1 ≤ d * m ^ 4 := one_le_mul_of_one_le_of_one_le hOneLeAutCard (one_le_pow₀ hm)
    nlinarith only [sq_nonneg (ν - (3 * eL + 2)), mul_nonneg hELNonneg (by linarith only [hELLeOne] : (0 : ℝ) ≤ 1 - eL), hELLeOne, hELNonneg, hNuTwo, hdm]
  have hr : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hHPos.le
  have hSPowLeSqrtH : S ^ 25 ≤ Real.sqrt h := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ S ^ 25)]
    exact Real.sqrt_le_sqrt (by calc (S ^ 25) ^ 2 = S ^ 50 := by ring
                                   _ ≤ h := hHPowLower)
  have hLogProductLe : Real.log (2 * h * S ^ 5 * s) ≤ 2 * (Real.sqrt h * S ^ 4) := by
    have hy0 : 0 < 2 * h * S ^ 5 * s := by linarith only [hy1]
    have l1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy0)
    rw [Real.log_sqrt hy0.le] at l1
    have hSqrtProductLe : Real.sqrt (2 * h * S ^ 5 * s) ≤ Real.sqrt h * S ^ 4 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt h * S ^ 4)]
      apply Real.sqrt_le_sqrt
      have e : (Real.sqrt h * S ^ 4) ^ 2 = h * S ^ 8 := by
        rw [mul_pow, Real.sq_sqrt hHPos.le]; ring
      rw [e]
      have u0 : 2 * s ≤ S * S := mul_le_mul (by linarith only [hxS, hx3] : (2 : ℝ) ≤ S) (hsP.trans hProductLeXPow) hs0.le hS0.le
      have u1 := mul_le_mul_of_nonneg_left u0 (by positivity : (0 : ℝ) ≤ S ^ 5)
      have hPowSevenLeEight : S ^ 7 ≤ S ^ 8 := pow_le_pow_right₀ hS1 (by norm_num)
      have hPowFiveMulSq : S ^ 5 * (S * S) = S ^ 7 := by ring
      have u4 := mul_le_mul_of_nonneg_left (show S ^ 5 * (2 * s) ≤ S ^ 8 by linarith only [u1, hPowSevenLeEight, hPowFiveMulSq]) hHPos.le
      linarith only [u4]
    linarith only [l1, hSqrtProductLe]
  have hAbsLogTermLe : |cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s)) ≤ δ / 488 * h := by
    have v1 : |cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s)) ≤
        |cc| * (S ^ 5 * (2 * (Real.sqrt h * S ^ 4))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogProductLe (by positivity)) (abs_nonneg _)
    have v2 : 2 * |cc| ≤ δ / 488 * S := by
      have := mul_le_mul_of_nonneg_right hxS hε.le
      linarith only [this, hAbsTermDivLeX, abs_nonneg cc]
    have v3 : S ^ 10 ≤ Real.sqrt h := (pow_le_pow_right₀ hS1 (by norm_num)).trans hSPowLeSqrtH
    have hAbsCoeffPowNineLe : 2 * |cc| * S ^ 9 ≤ δ / 488 * S ^ 10 := by
      have := mul_le_mul_of_nonneg_right v2 (by positivity : (0 : ℝ) ≤ S ^ 9)
      calc 2 * |cc| * S ^ 9 ≤ δ / 488 * S * S ^ 9 := this
        _ = δ / 488 * S ^ 10 := by ring
    have hScaledPowTenSqrtLe : δ / 488 * S ^ 10 * Real.sqrt h ≤ δ / 488 * Real.sqrt h * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v3 hε.le) (Real.sqrt_nonneg h)
    have v6 := mul_le_mul_of_nonneg_right hAbsCoeffPowNineLe (Real.sqrt_nonneg h)
    have hr' : δ / 488 * Real.sqrt h * Real.sqrt h = δ / 488 * h := by rw [mul_assoc, hr]
    have hAbsCoeffSqrtEq : |cc| * (S ^ 5 * (2 * (Real.sqrt h * S ^ 4))) = 2 * |cc| * S ^ 9 * Real.sqrt h := by ring
    linarith only [v1, hScaledPowTenSqrtLe, v6, hr', hAbsCoeffSqrtEq]
  have hScaledLogTermLe : T / (64 * m) * s * (|cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s))) ≤
      P * (50 * m + 1) * T * m ^ 2 * (δ / 488 * h) :=
    mul_le_mul hTs hAbsLogTermLe (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (Real.log_nonneg hy1)))
      (by positivity)
  have hScaledSquareTermLe : T / (64 * m) * s * (|cc| * (h * s * (ν + 3 * eL + 2) ^ 2)) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (81 / 64 * d * |cc|) := by
    have hScaledSquareTermEq : T / (64 * m) * s * (|cc| * (h * s * (ν + 3 * eL + 2) ^ 2)) =
        T * P * |cc| * h * (ν + 3 * eL + 2) ^ 2 / (64 * m) := by rw [← hss]; ring
    have hSquareQuotientLe : T * P * |cc| * h * (ν + 3 * eL + 2) ^ 2 / (64 * m) ≤
        T * P * |cc| * h * (4050 * d * m ^ 4) / (64 * m) := by gcongr
    have hPowFourQuotientEq : T * P * |cc| * h * (4050 * d * m ^ 4) / (64 * m) =
        4050 / 64 * (T * P * |cc| * h * d * m ^ 3) := by field_simp
    have hScaledDMSqNonneg : 0 ≤ T * P * |cc| * h * d * m ^ 2 := by positivity
    rw [hScaledSquareTermEq]; linarith only [hSquareQuotientLe, hPowFourQuotientEq, hScaledDMSqNonneg]
  have hScaledWLe : 13 / 32 * d * (50 * m + 1) * T * W ≤ weightTotal + d * P * (50 * m + 1) * (4 * m) := by
    have e : T / (64 * m) * (26 * d * m * (50 * m + 1)) * W = 13 / 32 * d * (50 * m + 1) * T * W := by
      field_simp; ring
    linarith only [hValid, e]
  have m1 := mul_le_mul_of_nonneg_left hScaledWLe (by positivity : (0 : ℝ) ≤ h * lq)
  have hScaledWEstimate := mul_le_mul_of_nonneg_left hSignEstimate
    (by positivity : (0 : ℝ) ≤ 13 / 32 * d * (50 * m + 1) * T * h * W)
  have hMulLeAbsMul := mul_le_mul_of_nonneg_right (le_abs_self cc) hSquareLogSumNonneg
  have hScaledAbsMulLe := mul_le_mul_of_nonneg_left hMulLeAbsMul (by positivity : (0 : ℝ) ≤ T / (64 * m) * s)
  have f1 := mul_le_mul_of_nonneg_left hOneLeLogN (by positivity : (0 : ℝ) ≤ d * logCoeff4)
  have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) hLogMNonneg) hDPos.le
  have hScaledLogMLower := mul_le_mul_of_nonneg_left hOneLeLogN (by positivity : (0 : ℝ) ≤ d * |cc|)
  have hScaledLogXLower := mul_le_mul_of_nonneg_left hOneLeLogX hε.le
  have g1 : 0 ≤ d * logCoeff4 * Real.log m := mul_nonneg (by positivity) hLogMNonneg
  have g2 : 0 ≤ d * |C| * Real.log m := mul_nonneg (by positivity) hLogMNonneg
  have hDAbsCoeffLogMNonneg : 0 ≤ d * |cc| * Real.log m := mul_nonneg (by positivity) hLogMNonneg
  have hDLogMNonneg : 0 ≤ d * Real.log m := mul_nonneg hDPos.le hLogMNonneg
  have hDeltaLogXNonneg : 0 ≤ δ * Real.log x := mul_nonneg hδ.le (by linarith)
  have hCoeffSumBound : 13 / 32 * d * logCoeff4 + 13 / 32 * d * C * Real.log m + 81 / 64 * d * |cc| +
      13 / 32000 * δ * Real.log x + 4 * (δ / 488) ≤
      (1000 * d * (|C| + logCoeff4 + |cc| + 1) * Real.log m + δ * Real.log x) / 61 := by
    linarith only [f1, f2, hScaledLogMLower, hScaledLogXLower, g1, g2, hDAbsCoeffLogMNonneg, hDLogMNonneg, hDeltaLogXNonneg]
  have hWp : 0 ≤ 1000 * d * (|C| + logCoeff4 + |cc| + 1) * Real.log m + δ * Real.log x :=
    add_nonneg (mul_nonneg (by positivity) hLogMNonneg) hDeltaLogXNonneg
  have hScaledMSqEstimate := mul_le_mul_of_nonneg_left hCoeffSumBound (by positivity : (0 : ℝ) ≤ P * (50 * m + 1) * T * h * m ^ 2)
  have hB : P * (50 * m + 1) * T * h * m ^ 2 / 61 ≤ K₀ * h * m ^ 2 := by
    have := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ h * m ^ 2)
    linarith only [this]
  have hBMulWLe := mul_le_mul_of_nonneg_right hB hWp
  have hExpEqPow2 : 13 / 32 * d * (50 * m + 1) * T *
      (P * h * m ^ 2 * (C * Real.log m + δ / (1000 * d) * Real.log x)) =
      P * (50 * m + 1) * T * h * m ^ 2 *
        (13 / 32 * d * C * Real.log m + 13 / 32000 * δ * Real.log x) := by
    field_simp; ring
  have hSNeZero : s ≠ 0 := hs0.ne'
  have hMNeZero : m ≠ 0 := hm0.ne'
  calc _ = 13 / 32 * d * (50 * m + 1) * T * (h * W * logUpper) +
        13 / 32 * d * (50 * m + 1) * T *
          (P * h * m ^ 2 * (C * Real.log m + δ / (1000 * d) * Real.log x)) +
        T / (64 * m) * s * (S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46) +
        T / (64 * m) * s * (cc * (h * s * (ν + 3 * eL + 2) ^ 2 +
          S ^ 5 * Real.log (2 * h * S ^ 5 * s))) := by
        field_simp; ring
    _ ≤ _ := by
        linarith only [m1, hScaledWEstimate, hScaledLqTermLe, hScaledLogSumLe2, hExpEqPow2, hScaledPowerSumLe, hScaledAbsMulLe, hScaledSquareTermLe, hScaledLogTermLe, hScaledMSqEstimate, hBMulWLe]

end ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le
