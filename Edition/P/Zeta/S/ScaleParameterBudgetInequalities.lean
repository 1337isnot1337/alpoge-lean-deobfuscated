/- Reading edition
One numeric budget lemma. It assumes `20000 ≤ c`, `(100 : ℝ) ^ c ≤ T`, `100 ≤ Θ`,
`Θ ^ c ≤ T`, `T ^ c ≤ h`, `1 ≤ N`, `N ≤ T ^ (1 / 2000 : ℝ)`, `(M : ℝ) ≤ Θ`,
`Real.log T ≤ Θ`, `z ≤ Θ`, `(n : ℝ) ≤ 2 * T ^ (1 / (c : ℝ))`, and bounds on `D`, `ε`, `o`,
and `U` stated in the signature. Only `0 ≤ δ` is assumed for `δ`, with no upper bound. The
conclusion is the conjunction of the displayed error, scale, and logarithmic inequalities. No
valuation statement occurs.

Warnings: `hLogTLe2` binds `Real.log T ≤ Θ`, not a bound by two. The namespace
`DefectVanishesOn` states no defect vanishing result in this module.
-/

module

public import Mathlib

@[expose] public section

noncomputable section

namespace ZetaTheory.DefectVanishesOn.GridAssembly.ScaleBudget

theorem scale_parameter_budget {T h Θ N z D ε δ o U : ℝ} {n M c : ℕ} (hc : 20000 ≤ c) (hT : (100 : ℝ) ^ c ≤ T)
    (hΘ : 100 ≤ Θ) (hThetaPowLeT : Θ ^ c ≤ T) (hh : T ^ c ≤ h) (hN1 : 1 ≤ N) (hNLeTPow : N ≤ T ^ (1 / 2000 : ℝ))
    (hM : (M : ℝ) ≤ Θ) (hLogTLe2 : Real.log T ≤ Θ) (hz : z ≤ Θ) (hn : (n : ℝ) ≤ 2 * T ^ (1 / (c : ℝ)))
    (hD : 0 ≤ D) (hNDLeHalfHT : N * D ≤ h * T / 2) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) (ho : 0 ≤ o)
    (ho' : o ≤ T ^ (-(6 / 10 : ℝ))) (hδ : 0 ≤ δ) (hU : T ^ (1 / 1000 : ℝ) / 10 ≤ U) :
    (0 ≤ o + T ^ (-(19 / 20 : ℝ)) ∧ o + T ^ (-(19 / 20 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ 2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) ∧ 2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ 1 ∧
        0 ≤ 2 * δ + T ^ (-((1 / 3 : ℝ) ^ 5)) ∧ N * D ≤ h * T) ∧
      (1 ≤ Θ ^ 5 * Real.sqrt N ∧ Θ ^ 5 * Real.sqrt N ≤ T ∧ 0 ≤ N * D + h ∧ N * D + h ≤ h * T ∧
        0 ≤ Real.sqrt N * (o + T ^ (-(19 / 20 : ℝ))) + 1 / T ∧
        Real.sqrt N * (o + T ^ (-(19 / 20 : ℝ))) + 1 / T ≤ ((2 * Θ) ^ 10)⁻¹ ∧
        0 ≤ 2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) ∧
        2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T ≤ T ∧ 1 ≤ h * T ∧
      (Real.sqrt N * (o + T ^ (-(19 / 20 : ℝ))) + 1 / T) + 2 / T + 2 * (1 / T) ≤
        Real.sqrt N * o + T ^ (-(9 / 10 : ℝ)) ∧
      z + 2 * n * Real.log 2 ≤ U - 20 * Real.log T ∧ 0 ≤ Real.log T := by
  have hOneLeT : 1 ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTPos : 0 < T := lt_of_lt_of_le one_pos hOneLeT
  obtain ⟨u, hUEqRoot⟩ : ∃ u : ℝ, u = T ^ (1 / 20000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hUEqRoot ▸ Real.rpow_pos_of_pos hTPos _
  have hRpowEqUPow : ∀ (k : ℕ) (r : ℝ), r = k / 20000 → T ^ r = u ^ k := by
    intro k r hr
    rw [show r = (1 / 20000 : ℝ) * (k : ℝ) by rw [hr]; ring, Real.rpow_mul hTPos.le, ← hUEqRoot,
      Real.rpow_natCast]
  have hNegPowEqInv3 : ∀ (k : ℕ) (r : ℝ), r = k / 20000 → T ^ (-r) = (u ^ k)⁻¹ := by
    intro k r hr
    rw [Real.rpow_neg hTPos.le, hRpowEqUPow k r hr]
  have hTEqUPow : T = u ^ 20000 := by
    have h := hRpowEqUPow 20000 1 (by norm_num)
    rwa [Real.rpow_one] at h
  have hHundredLeU : 100 ≤ u := by
    have h1 : (100 : ℝ) ^ 20000 ≤ u ^ 20000 := by
      rw [← hTEqUPow]
      exact le_trans (pow_le_pow_right₀ (by norm_num) hc) hT
    exact (pow_le_pow_iff_left₀ (by norm_num) hu0.le (by norm_num)).mp h1
  have hu1 : 1 ≤ u := by linarith
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hThetaLeU : Θ ≤ u := by
    have h1 : Θ ^ 20000 ≤ u ^ 20000 := by
      rw [← hTEqUPow]
      exact le_trans (pow_le_pow_right₀ hOneLeTheta hc) hThetaPowLeT
    exact (pow_le_pow_iff_left₀ (by linarith) hu0.le (by norm_num)).mp h1
  have hNLeUTenth : N ≤ u ^ 10 := by
    rw [hRpowEqUPow 10 (1 / 2000) (by norm_num)] at hNLeTPow
    exact hNLeTPow
  have hUTwentiethDivTenLeU : u ^ 20 / 10 ≤ U := by
    rw [hRpowEqUPow 20 (1 / 1000) (by norm_num)] at hU
    exact hU
  have hcu : T ^ (1 / (c : ℝ)) ≤ u := by
    rw [hUEqRoot]
    apply Real.rpow_le_rpow_of_exponent_le hOneLeT
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc)
  have hn2 : (n : ℝ) ≤ 2 * u := le_trans hn (by linarith)
  have hSqrtNLeUFifth : Real.sqrt N ≤ u ^ 5 := by
    calc Real.sqrt N ≤ Real.sqrt ((u ^ 5) ^ 2) :=
          Real.sqrt_le_sqrt (le_trans hNLeUTenth (le_of_eq (by ring)))
      _ = u ^ 5 := Real.sqrt_sq (pow_nonneg hu0.le 5)
  have hOneLeSqrtN2 : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN1
  have hLogTNonneg : 0 ≤ Real.log T := Real.log_nonneg hOneLeT
  have hp : ∀ k : ℕ, 0 ≤ (u ^ k)⁻¹ := fun k => inv_nonneg.mpr (pow_nonneg hu0.le k)
  have hInvPowMulHundredLe : ∀ a b : ℕ, a < b → (u ^ b)⁻¹ * 100 ≤ (u ^ a)⁻¹ := by
    intro a b hab
    obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
    have hd : 100 ≤ u ^ (d + 1) := le_trans hHundredLeU (le_self_pow₀ hu1 (Nat.succ_ne_zero d))
    have hUSuccPowPos : 0 < u ^ (d + 1) := pow_pos hu0 _
    rw [pow_add, mul_inv]
    have h1 : (u ^ (d + 1))⁻¹ * 100 ≤ 1 := by
      rw [inv_mul_le_iff₀ hUSuccPowPos]
      linarith
    calc (u ^ a)⁻¹ * (u ^ (d + 1))⁻¹ * 100 = (u ^ a)⁻¹ * ((u ^ (d + 1))⁻¹ * 100) := by ring
      _ ≤ (u ^ a)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (hp a)
      _ = (u ^ a)⁻¹ := mul_one _
  have hPowCancel : ∀ a b k : ℕ, a + b = k → u ^ a * (u ^ k)⁻¹ = (u ^ b)⁻¹ := by
    intro a b k h
    subst h
    rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu0.ne'), one_mul]
  have hNegRpowLeHundredth : ∀ r : ℝ, 1 / 20000 ≤ r → T ^ (-r) ≤ 1 / 100 := by
    intro r hr
    have h1 : 100 ≤ T ^ r :=
      le_trans hHundredLeU (by rw [hUEqRoot]; exact Real.rpow_le_rpow_of_exponent_le hOneLeT hr)
    rw [Real.rpow_neg hTPos.le, one_div]
    exact inv_anti₀ (by norm_num) h1
  have hTRpowNonneg : ∀ r : ℝ, 0 ≤ T ^ r := fun r => Real.rpow_nonneg hTPos.le r
  have h0 : 0 ≤ h := le_trans (pow_nonneg hTPos.le c) hh
  have hULeT : u ≤ T := by
    rw [hTEqUPow]
    exact le_self_pow₀ hu1 (by norm_num)
  have hOneDivTEqInvUPow : 1 / T = (u ^ 20000)⁻¹ := by rw [hTEqUPow, one_div]
  have hThetaPowSqrtNLeUTenth : Θ ^ 5 * Real.sqrt N ≤ u ^ 10 := by
    calc Θ ^ 5 * Real.sqrt N ≤ u ^ 5 * u ^ 5 :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hThetaLeU 5) hSqrtNLeUFifth (Real.sqrt_nonneg _) (pow_nonneg hu0.le 5)
      _ = u ^ 10 := by ring
  have hUTenthLeT : u ^ 10 ≤ T := by
    rw [hTEqUPow]
    exact pow_le_pow_right₀ hu1 (by norm_num)
  have hu2 : 10000 ≤ u ^ 2 := by nlinarith
  rw [hNegPowEqInv3 12000 (6 / 10) (by norm_num)] at ho'
  rw [hNegPowEqInv3 19000 (19 / 20) (by norm_num), hNegPowEqInv3 10000 (1 / 2) (by norm_num),
    hNegPowEqInv3 18000 (9 / 10) (by norm_num)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, hLogTNonneg⟩
  · exact add_nonneg ho (hp _)
  · have := hInvPowMulHundredLe 10000 12000 (by norm_num)
    have := hInvPowMulHundredLe 10000 19000 (by norm_num)
    linarith [hp 19000, hp 12000]
  · exact add_nonneg (by linarith) (hTRpowNonneg _)
  · have := hNegRpowLeHundredth ((1 / 3 : ℝ) ^ 5) (by norm_num)
    linarith
  · exact add_nonneg (by linarith) (hTRpowNonneg _)
  · nlinarith [mul_nonneg h0 hTPos.le]
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeTheta) hOneLeSqrtN2
  · linarith
  · exact add_nonneg (mul_nonneg (by linarith) hD) h0
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr (le_trans (by norm_num : (2 : ℝ) ≤ 100) (le_trans hHundredLeU hULeT)))]
  · exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg ho (hp _))) (by rw [hOneDivTEqInvUPow]; exact hp _)
  · have hsum : o + (u ^ 19000)⁻¹ ≤ 2 * (u ^ 12000)⁻¹ := by
      have := hInvPowMulHundredLe 12000 19000 (by norm_num)
      linarith [hp 19000]
    have hs1 : Real.sqrt N * (o + (u ^ 19000)⁻¹) ≤ u ^ 5 * (2 * (u ^ 12000)⁻¹) :=
      mul_le_mul hSqrtNLeUFifth hsum (add_nonneg ho (hp _)) (pow_nonneg hu0.le 5)
    have e1 := hPowCancel 5 11995 12000 (by norm_num)
    have hle : (2 * Θ) ^ 10 ≤ 1024 * u ^ 10 := by
      calc (2 * Θ) ^ 10 ≤ (2 * u) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
        _ = 1024 * u ^ 10 := by ring
    have hInvScaledUPowLe : (1024 * u ^ 10)⁻¹ ≤ ((2 * Θ) ^ 10)⁻¹ := inv_anti₀ (pow_pos (by linarith) 10) hle
    have e2 : (1024 * u ^ 10)⁻¹ = 1024⁻¹ * (u ^ 10)⁻¹ := mul_inv _ _
    have s1 := hInvPowMulHundredLe 10 11994 (by norm_num)
    have s2 := hInvPowMulHundredLe 11994 11995 (by norm_num)
    have hInvPredPowLeInvTenth := hInvPowMulHundredLe 10 19999 (by norm_num)
    have hInvFullPowLeInvPred := hInvPowMulHundredLe 19999 20000 (by norm_num)
    rw [hOneDivTEqInvUPow]
    have hPullOutTwo : u ^ 5 * (2 * (u ^ 12000)⁻¹) = 2 * (u ^ 5 * (u ^ 12000)⁻¹) := by ring
    linarith [hp 11995, hp 20000, hp 10]
  · exact add_nonneg (add_nonneg (by linarith) (hTRpowNonneg _)) (hTRpowNonneg _)
  · have := hNegRpowLeHundredth ((1 / 3 : ℝ) ^ 5) (by norm_num)
    have := hNegRpowLeHundredth ((1 / 3 : ℝ) ^ 6) (by norm_num)
    linarith
  · have hA : (2 * Θ) ^ 11 ≤ 2048 * u ^ 11 := by
      calc (2 * Θ) ^ 11 ≤ (2 * u) ^ 11 := pow_le_pow_left₀ (by linarith) (by linarith) 11
        _ = 2048 * u ^ 11 := by ring
    have hM' : (M : ℝ) ≤ u := le_trans hM hThetaLeU
    have hMN : (M : ℝ) * N ≤ (u ^ 6) ^ 2 := by
      calc (M : ℝ) * N ≤ u * u ^ 10 := mul_le_mul hM' hNLeUTenth (by linarith) hu0.le
        _ = u ^ 11 := by ring
        _ ≤ u ^ 12 := pow_le_pow_right₀ hu1 (by norm_num)
        _ = (u ^ 6) ^ 2 := by ring
    have hB : Real.sqrt ((M : ℝ) * N) ≤ u ^ 6 := by
      calc Real.sqrt ((M : ℝ) * N) ≤ Real.sqrt ((u ^ 6) ^ 2) := Real.sqrt_le_sqrt hMN
        _ = u ^ 6 := Real.sqrt_sq (pow_nonneg hu0.le 6)
    have hC : Real.log T ≤ u := le_trans hLogTLe2 hThetaLeU
    have hThetaSqrtLogBound : (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T ≤ 2048 * u ^ 11 * u ^ 6 * u :=
      mul_le_mul (mul_le_mul hA hB (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hu0.le 11)))
        hC hLogTNonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu0.le 11)) (pow_nonneg hu0.le 6))
    have hCombineUPowers : 2048 * u ^ 11 * u ^ 6 * u = 2048 * u ^ 18 := by ring
    have huTenLeEighteen : u ^ 10 ≤ u ^ 18 := pow_le_pow_right₀ hu1 (by norm_num)
    have huEighteenScaled : 10000 * u ^ 18 ≤ u ^ 20 := by
      calc 10000 * u ^ 18 ≤ u ^ 2 * u ^ 18 := mul_le_mul_of_nonneg_right hu2 (pow_nonneg hu0.le _)
        _ = u ^ 20 := by ring
    have huTwentyLeT : u ^ 20 ≤ T := by
      rw [hTEqUPow]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    linarith [pow_nonneg hu0.le 18]
  · exact one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ hOneLeT) hh) hOneLeT
  · have hSqrtNMulInvPowLe : Real.sqrt N * (u ^ 19000)⁻¹ ≤ u ^ 5 * (u ^ 19000)⁻¹ :=
      mul_le_mul_of_nonneg_right hSqrtNLeUFifth (hp _)
    have e1 := hPowCancel 5 18995 19000 (by norm_num)
    have s1 := hInvPowMulHundredLe 18000 18995 (by norm_num)
    have s2 := hInvPowMulHundredLe 18000 20000 (by norm_num)
    have hTwoDivTEqMulInv : 2 / T = 2 * (u ^ 20000)⁻¹ := by rw [hTEqUPow]; ring
    have ex : Real.sqrt N * (o + (u ^ 19000)⁻¹) = Real.sqrt N * o + Real.sqrt N * (u ^ 19000)⁻¹ := by ring
    rw [hOneDivTEqInvUPow, hTwoDivTEqMulInv, ex]
    linarith [hp 18995, hp 20000]
  · have hLogTwoLeOne : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hnl : (n : ℝ) * Real.log 2 ≤ 2 * u * 1 := mul_le_mul hn2 hLogTwoLeOne hLogTwoNonneg (by linarith)
    have huNineteenLower : 250 ≤ u ^ 19 := by
      have : u ^ 2 ≤ u ^ 19 := pow_le_pow_right₀ hu1 (by norm_num)
      linarith
    have hScaledULeTwentiethPow : 250 * u ≤ u ^ 20 := by
      calc 250 * u ≤ u ^ 19 * u := mul_le_mul_of_nonneg_right huNineteenLower hu0.le
        _ = u ^ 20 := by ring
    have hC : Real.log T ≤ u := le_trans hLogTLe2 hThetaLeU
    linarith

end ZetaTheory.DefectVanishesOn.GridAssembly.ScaleBudget
