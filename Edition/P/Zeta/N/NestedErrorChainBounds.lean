/- Reading edition
Proves that iterated error expressions built from Θ³o and T^(-9/10), scaled by square
roots of N3 and N4, stay below T^(-1/2) and are finally bounded by
Θ¹⁰⁰√(N3N4)(o+T^(-9/10)).
-/

module

public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.SegmentReindex

theorem nested_error_le_theta_pow_100 {T Θ o N₃ N₄ : ℝ} (hT : 100 ≤ T) (hΘ : 100 ≤ Θ) (hThetaPowLe14 : Θ ^ 602000 ≤ T) (ho : 0 ≤ o)
    (ho' : o ≤ T ^ (-(3 / 5 : ℝ))) (hN₃ : 1 ≤ N₃) (hNThreeUpper : N₃ ≤ Θ ^ 301) (hNFour : 1 ≤ N₄) :
    Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧ N₃ ≤ T ^ (1 / 2000 : ℝ) ∧
      Real.sqrt N₃ * (Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
      Real.sqrt N₄ * (Real.sqrt N₃ * (Θ ^ 3 * o + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ))) +
          T ^ (-(9 / 10 : ℝ)) ≤ Θ ^ 100 * Real.sqrt (N₃ * N₄) * (o + T ^ (-(9 / 10 : ℝ))) := by
  have hTPos : 0 < T := by linarith
  have hOneLeTheta : 1 ≤ Θ := by linarith
  set u : ℝ := T ^ (-(1 / 10 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hTPos _
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hTPowEqUPow : ∀ k : ℕ, T ^ (-((k : ℝ) / 10)) = u ^ k := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    congr 1
    ring
  have h5 : T ^ (-(1 / 2 : ℝ)) = u ^ 5 := by rw [← hTPowEqUPow 5]; norm_num
  have hTPowEqUSix : T ^ (-(3 / 5 : ℝ)) = u ^ 6 := by rw [← hTPowEqUPow 6]; norm_num
  have hTPowEqUNine : T ^ (-(9 / 10 : ℝ)) = u ^ 9 := by rw [← hTPowEqUPow 9]; norm_num
  have hUTenMulT : u ^ 10 * T = 1 := by
    rw [← hTPowEqUPow 10]
    have e : (-(((10 : ℕ) : ℝ) / 10)) = -1 := by norm_num
    rw [e, Real.rpow_neg_one, inv_mul_cancel₀ hTPos.ne']
  set a : ℝ := Θ ^ 154 * u with haDef
  have ha0 : 0 ≤ a := by positivity
  have ha : a ≤ 1 / 4 := by
    have hb : Θ ^ 1540 * 4 ^ 10 ≤ T := by
      calc Θ ^ 1540 * 4 ^ 10 ≤ Θ ^ 1540 * Θ ^ 10 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by norm_num) (by linarith) 10
        _ = Θ ^ 1550 := by ring
        _ ≤ Θ ^ 602000 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
        _ ≤ T := hThetaPowLe14
    have e : a ^ 10 * T = Θ ^ 1540 * (u ^ 10 * T) := by rw [haDef]; ring
    rw [hUTenMulT, mul_one] at e
    have h1 : (a ^ 10 * 4 ^ 10) * T ≤ 1 * T := by
      have : (a ^ 10 * 4 ^ 10) * T = (a ^ 10 * T) * 4 ^ 10 := by ring
      rw [this, e]
      linarith
    have h2 : a ^ 10 * 4 ^ 10 ≤ 1 := le_of_mul_le_mul_right h1 hTPos
    have h3 : a ^ 10 ≤ (1 / 4) ^ 10 := by
      have : ((1 : ℝ) / 4) ^ 10 = 1 / 4 ^ 10 := by norm_num
      rw [this, le_div_iff₀ (by positivity)]
      exact h2
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h3
  have hUFourLeU : u ^ 4 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
  have hULeA : u ≤ a := by
    rw [haDef]
    exact le_mul_of_one_le_left hu0.le (one_le_pow₀ hOneLeTheta)
  have hThetaCubeMulULeA : Θ ^ 3 * u ≤ a := by
    rw [haDef]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeTheta (by norm_num)) hu0.le
  have hThetaPowMulLeA : Θ ^ 151 * u ^ 4 ≤ a := by
    rw [haDef]
    exact mul_le_mul (pow_le_pow_right₀ hOneLeTheta (by norm_num)) hUFourLeU (by positivity) (by positivity)
  rw [hTPowEqUSix] at ho'
  rw [h5, hTPowEqUNine]
  have hUFiveNonneg : 0 ≤ u ^ 5 := by positivity
  have p1 : Θ ^ 3 * o ≤ Θ ^ 3 * u ^ 6 := mul_le_mul_of_nonneg_left ho' (by positivity)
  have hThetaCubeUSixBound : Θ ^ 3 * u ^ 6 ≤ (1 / 4) * u ^ 5 := by
    have : Θ ^ 3 * u ^ 6 = (Θ ^ 3 * u) * u ^ 5 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (hThetaCubeMulULeA.trans ha) hUFiveNonneg
  have hUNineLeQuarterUFive : u ^ 9 ≤ (1 / 4) * u ^ 5 := by
    have : u ^ 9 = u ^ 4 * u ^ 5 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right ((hUFourLeU.trans hULeA).trans ha) hUFiveNonneg
  have hSqrtNThreeBound : Real.sqrt N₃ ≤ Θ ^ 151 := by
    have h := Real.sqrt_le_sqrt (show N₃ ≤ (Θ ^ 151) ^ 2 by
      calc N₃ ≤ Θ ^ 301 := hNThreeUpper
        _ ≤ Θ ^ 302 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
        _ = (Θ ^ 151) ^ 2 := by ring)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hSumNonneg : 0 ≤ Θ ^ 3 * o + u ^ 9 := by positivity
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ Θ ^ 602000) hThetaPowLe14 (by norm_num : (0 : ℝ) ≤ 1 / 2000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((602000 : ℕ) : ℝ) * (1 / 2000) = ((301 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    linarith
  · have r1 : Real.sqrt N₃ * (Θ ^ 3 * o + u ^ 9) ≤ Θ ^ 151 * (Θ ^ 3 * u ^ 6 + u ^ 9) :=
      mul_le_mul hSqrtNThreeBound (by linarith) hSumNonneg (by positivity)
    have r2 : Θ ^ 151 * (Θ ^ 3 * u ^ 6 + u ^ 9) = (Θ ^ 154 * u) * u ^ 5 + (Θ ^ 151 * u ^ 4) * u ^ 5 := by ring
    have hThetaPowUSixBound : (Θ ^ 154 * u) * u ^ 5 ≤ (1 / 4) * u ^ 5 := mul_le_mul_of_nonneg_right ha hUFiveNonneg
    have hThetaPowUNineBound : (Θ ^ 151 * u ^ 4) * u ^ 5 ≤ (1 / 4) * u ^ 5 := mul_le_mul_of_nonneg_right (hThetaPowMulLeA.trans ha) hUFiveNonneg
    linarith
  · set b : ℝ := u ^ 9 with hbDef2
    have hb : 0 ≤ b := by positivity
    have h3 : 1 ≤ Real.sqrt N₃ := Real.one_le_sqrt.mpr hN₃
    have h4 : 1 ≤ Real.sqrt N₄ := Real.one_le_sqrt.mpr hNFour
    rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ N₃)]
    set sqrtNThree := Real.sqrt N₃
    set sqrtNFour := Real.sqrt N₄
    have hP : 1 ≤ sqrtNThree * sqrtNFour := one_le_mul_of_one_le_of_one_le h3 h4
    have hSqrtNFourLeProd : sqrtNFour ≤ sqrtNThree * sqrtNFour := le_mul_of_one_le_left (by linarith) h3
    have hThetaCubeLeHundredPow : Θ ^ 3 ≤ Θ ^ 100 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
    have hThreeLeThetaPow : (3 : ℝ) ≤ Θ ^ 100 := le_trans (by linarith) (le_self_pow₀ hOneLeTheta (by norm_num))
    have s1 : (sqrtNThree * sqrtNFour) * (Θ ^ 3 * o) ≤ (sqrtNThree * sqrtNFour) * (Θ ^ 100 * o) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hThetaCubeLeHundredPow ho) (by positivity)
    have s2 : sqrtNFour * b ≤ (sqrtNThree * sqrtNFour) * b := mul_le_mul_of_nonneg_right hSqrtNFourLeProd hb
    have hBLeProdMulB : b ≤ (sqrtNThree * sqrtNFour) * b := le_mul_of_one_le_left hb hP
    have hThreeMulLeThetaPowMul : 3 * ((sqrtNThree * sqrtNFour) * b) ≤ Θ ^ 100 * ((sqrtNThree * sqrtNFour) * b) := mul_le_mul_of_nonneg_right hThreeLeThetaPow (by positivity)
    have e1 : sqrtNFour * (sqrtNThree * (Θ ^ 3 * o + b) + b) + b = (sqrtNThree * sqrtNFour) * (Θ ^ 3 * o) + (sqrtNThree * sqrtNFour) * b + sqrtNFour * b + b := by ring
    have e2 : Θ ^ 100 * (sqrtNThree * sqrtNFour) * (o + b) = (sqrtNThree * sqrtNFour) * (Θ ^ 100 * o) + Θ ^ 100 * ((sqrtNThree * sqrtNFour) * b) := by ring
    rw [e1, e2]
    linarith

end ZetaTheory.SieveParams.Sieve.SegmentReindex
