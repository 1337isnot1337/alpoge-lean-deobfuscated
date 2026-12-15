/- Reading edition
Combines smallness assumptions on the errors and a lower bound on the iteration count to
establish four inequalities controlling accumulated errors and growth.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.IterationParameters

theorem iteration_parameter_bounds2 {N r r' H ε e κ : ℝ} {K : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (hH : 0 ≤ H) (hε : 0 < ε) (hEpsLeOne2 : ε ≤ 1) (he : 0 < e) (hErrorLe4 : e ≤ (ε / (40 * N * r * r')) ^ 4)
    (hκ : 0 ≤ κ)
    (hK1 : 152 * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1)
    (hK2 : 152 * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) ≤ K) :
    e + 2 * κ ≤ 1 ∧
    2 * N * r * r' + ε / 2 + 2 * κ * N * (8 * N * r * r' / e) ≤ 8 * N * r * r' / e * e ∧
    2 * N * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) + 2 * κ * N * (8 * N * r * r' / e) ≤
      ε / 2 ∧
    8 * N * r * r' / e * (N * H) + N * (H + r * r) + N * (r * r) < K * (ε / 2) := by
  have hNNonneg : 0 ≤ N := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hRPrimeNonneg : 0 ≤ r' := by linarith
  have hNLeNMulR : N ≤ N * r := le_mul_of_one_le_right hNNonneg hr
  have hNrLeProduct : N * r ≤ N * r * r' := le_mul_of_one_le_right (by linarith) hr'
  have hRLeNr : r ≤ N * r := le_mul_of_one_le_left hr0 hN
  have hM1 : 1 ≤ N * r * r' := by linarith
  have hG : N * r * r' ≤ N * (H + 1) * r * r' := by
    rw [show N * (H + 1) * r * r' = N * r * r' * (H + 1) by ring]
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hNHSuccLeScaled : N * (H + 1) ≤ N * (H + 1) * r * r' := by
    rw [show N * (H + 1) * r * r' = N * (H + 1) * (r * r') by ring]
    exact le_mul_of_one_le_right (mul_nonneg hNNonneg (by linarith)) (one_le_mul_of_one_le_of_one_le hr hr')
  have hden : (0 : ℝ) < 40 * N * r * r' := by linarith
  have hEpsRatioPos : 0 < ε / (40 * N * r * r') := div_pos hε hden
  have hEpsRatioLeEpsDivForty : ε / (40 * N * r * r') ≤ ε / 40 :=
    div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have hEpsRatioLeOne : ε / (40 * N * r * r') ≤ 1 := by linarith
  have hEpsRatioPowFourLeSelf : (ε / (40 * N * r * r')) ^ 4 ≤ ε / (40 * N * r * r') :=
    pow_le_of_le_one hEpsRatioPos.le hEpsRatioLeOne (by norm_num)
  have hFortyELeEps : 40 * e ≤ ε := by linarith
  have he1 : e ≤ 1 / 40 := by linarith
  obtain ⟨X, hXDef⟩ : ∃ X, X = N * (H + 1) * r * r' / e := ⟨_, rfl⟩
  rw [← hXDef] at hK1 hK2
  have hXe : X * e = N * (H + 1) * r * r' := by
    rw [hXDef]
    exact div_mul_cancel₀ _ he.ne'
  have hGX : N * (H + 1) * r * r' ≤ X := by
    rw [hXDef, le_div_iff₀ he]
    nlinarith
  have hX1 : 1 ≤ X := by linarith
  have hXPos : 0 < X := by linarith
  have hX2 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have hXCubeLeFourth : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have hXSqLeCube : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have hXPowOneLeCube : X ^ 1 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have hXPowOneLeSq : X ^ 1 ≤ X ^ 2 := pow_le_pow_right₀ hX1 (by norm_num)
  have hOneLeXFourth : 1 ≤ X ^ 4 := one_le_pow₀ hX1
  have hOneLeXCube2 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have hXC : X ^ 4 ≤ X ^ (152 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1 (show (4 : ℝ) ≤ 152 by norm_num)
    rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  obtain ⟨q, hQDef⟩ : ∃ q, q = κ ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hQDef] at hK1
  have hQNonneg : 0 ≤ q := hQDef ▸ Real.rpow_nonneg hκ _
  have hKappaEqQPow : κ = q ^ 4 := by
    rw [hQDef, ← Real.rpow_natCast, ← Real.rpow_mul hκ]
    norm_num
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hScaledXFourthQLeOne : 152 * X ^ 4 * q ≤ 1 := by
    have h1 : q ≤ (K + 1) * q := le_mul_of_one_le_left hQNonneg (by linarith)
    have h2 : 152 * X ^ 4 ≤ 152 * X ^ (152 : ℝ) := by linarith
    calc 152 * X ^ 4 * q ≤ 152 * X ^ (152 : ℝ) * ((K + 1) * q) :=
          mul_le_mul h2 h1 hQNonneg (by linarith)
      _ ≤ 1 := hK1
  have hQLeOneDiv152 : q ≤ 1 / 152 := by nlinarith [mul_le_mul_of_nonneg_right hOneLeXFourth hQNonneg]
  have hKappaLeQ : κ ≤ q := by
    rw [hKappaEqQPow]
    exact pow_le_of_le_one hQNonneg (by linarith) (by norm_num)
  have hKX : 152 * X ^ 4 ≤ K := by linarith
  have ha0 : 0 ≤ 8 * N * r * r' / e := div_nonneg (by linarith) he.le
  have hae : 8 * N * r * r' / e * e = 8 * N * r * r' := div_mul_cancel₀ _ he.ne'
  have hEightNRRatioLeEightX : 8 * N * r * r' / e ≤ 8 * X := by
    rw [hXDef, div_le_iff₀ he,
      show 8 * (N * (H + 1) * r * r' / e) * e = 8 * (N * (H + 1) * r * r') by
        rw [mul_assoc, div_mul_cancel₀ _ he.ne']]
    linarith
  have hNX : N ≤ X := by linarith
  have hNHLeX : N * H ≤ X := by linarith
  have hNRRPrimeLeX : N * r * r' ≤ X := by linarith
  have hrX : r ≤ X := by linarith
  have hNrLeX : N * r ≤ X := by linarith
  have hFortyLeEpsX : 40 ≤ ε * X := by
    have h := mul_le_mul_of_nonneg_right hFortyELeEps hXPos.le
    linarith
  have hKappaNProductBound : κ * N * (8 * N * r * r' / e) ≤ q * X * (8 * X) :=
    mul_le_mul (mul_le_mul hKappaLeQ hNX hNNonneg hQNonneg) hEightNRRatioLeEightX ha0 (mul_nonneg hQNonneg hXPos.le)
  have hXSqMulLe := mul_le_mul_of_nonneg_right hX2 hQNonneg
  have hCubeMulLe := mul_le_mul_of_nonneg_right hXCubeLeFourth hQNonneg
  have hsq : √r' ≤ r' := by
    have h := Real.sqrt_le_sqrt (show r' ≤ r' ^ 2 by nlinarith)
    rwa [Real.sqrt_sq hRPrimeNonneg] at h
  have hSqrtRPrimeNonneg : 0 ≤ √r' := Real.sqrt_nonneg _
  obtain ⟨t, hTDef⟩ : ∃ t, t = ε / (40 * N * r * r') := ⟨_, rfl⟩
  rw [← hTDef] at hEpsRatioPos hEpsRatioPowFourLeSelf hErrorLe4
  have hNRRPrimeTFortyEqEps : N * r * r' * t * 40 = ε := by
    rw [hTDef, show N * r * r' * (ε / (40 * N * r * r')) * 40 =
      ε / (40 * N * r * r') * (40 * N * r * r') by ring]
    exact div_mul_cancel₀ ε hden.ne'
  have h4 : e + 2 * κ ≤ (t + 2 * q) ^ 4 := by
    have hTAddTwoQFourth : (t + 2 * q) ^ 4 =
        t ^ 4 + 16 * q ^ 4 + (8 * (t ^ 3 * q) + 24 * (t ^ 2 * q ^ 2) + 32 * (t * q ^ 3)) := by ring
    have h3 := mul_nonneg (pow_nonneg hEpsRatioPos.le 3) hQNonneg
    have h2 := mul_nonneg (pow_nonneg hEpsRatioPos.le 2) (pow_nonneg hQNonneg 2)
    have h1 := mul_nonneg hEpsRatioPos.le (pow_nonneg hQNonneg 3)
    have h0 := pow_nonneg hQNonneg 4
    rw [hTAddTwoQFourth, hKappaEqQPow]
    linarith
  have hw : (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ t + 2 * q := by
    have hQuarterEqInvFour : (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
    calc (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ ((t + 2 * q) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith) h4 (by norm_num)
      _ = t + 2 * q := by
          rw [hQuarterEqInvFour]
          exact Real.pow_rpow_inv_natCast (by linarith) (by norm_num)
  have hA1 : N * r * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ N * r * √r' * (t + 2 * q) :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg hNNonneg hr0) hSqrtRPrimeNonneg)
  have hA2 : N * r * √r' ≤ N * r * r' := mul_le_mul_of_nonneg_left hsq (mul_nonneg hNNonneg hr0)
  have hSqrtRPrimeTBound : N * r * √r' * t ≤ N * r * r' * t := mul_le_mul_of_nonneg_right hA2 hEpsRatioPos.le
  have hSqrtRPrimeQLeXQ : N * r * √r' * q ≤ X * q := mul_le_mul_of_nonneg_right (hA2.trans hNRRPrimeLeX) hQNonneg
  have hNKappaLeXQ : N * κ ≤ X * q := mul_le_mul hNX hKappaLeQ hκ hXPos.le
  have hErrorMulXBound : (22 * X * q + 16 * X ^ 2 * q) * X ≤ 38 * (X ^ 4 * q) := by linarith
  have hErrorLeEpsQuarter : 22 * X * q + 16 * X ^ 2 * q ≤ ε / 4 := by
    have h : (22 * X * q + 16 * X ^ 2 * q) * X ≤ ε / 4 * X := by linarith
    exact le_of_mul_le_mul_right h hXPos
  have hB1 : 8 * N * r * r' / e * (N * H) ≤ 8 * X * X :=
    mul_le_mul hEightNRRatioLeEightX hNHLeX (mul_nonneg hNNonneg hH) (by linarith)
  have hNRSqLeXX : N * (r * r) ≤ X * X := by
    rw [show N * (r * r) = N * r * r by ring]
    exact mul_le_mul hNrLeX hrX hr0 hXPos.le
  have hXCubeMulBound := mul_le_mul_of_nonneg_left hFortyLeEpsX (pow_nonneg hXPos.le 3)
  have hKXMulEps := mul_le_mul_of_nonneg_right hKX hε.le
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  rw [hae]
  linarith

end ZetaTheory.ScalarExtensionEquiv.IterationParameters
