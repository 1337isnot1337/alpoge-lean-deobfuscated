/- Reading edition
Proves real inequalities absorbing logarithmic and power error terms into hT²/10⁹, bounds
10/T by T^(−9/10), and expands a squared norm sum into a linear bound.
-/

module
public import P.Zeta.R.RestrictedTransferErrorBound
public import P.Zeta.T.TransferHelperMonotonicityLemmas

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound.ErrorAbsorption

open ZeroEstimates ZetaTheory.SieveParams

theorem error_terms_le_height_scale {carrier2 D C h W ρ E T Θ : ℝ} {K : ℕ} (hLowerNonneg : 0 ≤ carrier2) (hLaurentLe : carrier2 ≤ Θ) (hD0 : 0 ≤ D) (hD : D ≤ h * Θ)
    (hCNonneg : 0 ≤ C) (hC : C ≤ Θ ^ K) (hWNonneg7 : 0 ≤ W) (hW : W ≤ Θ ^ 2) (hRhoSign : 0 ≤ ρ) (hρ : ρ ≤ 2 * Θ)
    (hENonneg : 0 ≤ E) (hE : E ≤ Θ) (hΘ : 100 ≤ Θ) (hTK : Θ ^ (K + 20) ≤ T) (hh : T ^ 8 ≤ h)
    (hLogBound28 : Real.log (h * T ^ 2) ≤ 2 * Θ) :
    carrier2 * D + C * h * W * ρ * (E + 1) + T ^ 6 * Real.log (h * T ^ 2) ≤ h * T ^ 2 / 10 ^ 9 := by
  have hOneLeTheta9 : (1 : ℝ) ≤ Θ := by linarith
  have hP1 : (1 : ℝ) ≤ Θ ^ K := one_le_pow₀ hOneLeTheta9
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ hOneLeTheta9) hTK
  have hhNonneg2 : (0 : ℝ) ≤ h := le_trans (by positivity) hh
  set H := h * Θ ^ 4 * Θ ^ K with hH
  have a1 : carrier2 * D ≤ H := by
    calc carrier2 * D ≤ Θ * (h * Θ) := mul_le_mul hLaurentLe hD hD0 (by linarith)
      _ = h * Θ ^ 2 * 1 := by ring
      _ ≤ h * Θ ^ 4 * Θ ^ K := by
        apply mul_le_mul _ hP1 (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeTheta9 (by norm_num)) hhNonneg2
  have a2 : C * h * W * ρ * (E + 1) ≤ 4 * H := by
    have e1 : C * h * W ≤ Θ ^ K * h * Θ ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hC hhNonneg2) hW hWNonneg7 (by positivity)
    have e2 : C * h * W * ρ ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) := mul_le_mul e1 hρ hRhoSign (by positivity)
    have hExpEqPow2 : C * h * W * ρ * (E + 1) ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) * (2 * Θ) :=
      mul_le_mul e2 (by linarith) (by linarith) (by positivity)
    calc _ ≤ Θ ^ K * h * Θ ^ 2 * (2 * Θ) * (2 * Θ) := hExpEqPow2
      _ = 4 * H := by rw [hH]; ring
  have hThetaPowKMulPowTwentyLeT : Θ ^ K * Θ ^ 20 ≤ T := by rw [← pow_add]; exact hTK
  have hTenPowThirtyTwoLeThetaPow : (10 : ℝ) ^ 32 ≤ Θ ^ 16 := by
    calc (10 : ℝ) ^ 32 = 100 ^ 16 := by norm_num
      _ ≤ Θ ^ 16 := pow_le_pow_left₀ (by norm_num) hΘ 16
  have hHT : 10 ^ 32 * H ≤ h * T ^ 2 := by
    have b1 : H * Θ ^ 16 ≤ h * T := by
      calc H * Θ ^ 16 = h * (Θ ^ K * Θ ^ 20) := by rw [hH]; ring
        _ ≤ h * T := mul_le_mul_of_nonneg_left hThetaPowKMulPowTwentyLeT hhNonneg2
    have b2 : h * T ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hhNonneg2
    have hHNonneg : 0 ≤ H := by positivity
    nlinarith
  have hTSixthMulLogLe : T ^ 6 * Real.log (h * T ^ 2) ≤ T ^ 6 * (2 * Θ) := mul_le_mul_of_nonneg_left hLogBound28 (by positivity)
  have hScaledTwoThetaLeTFourth : 2 * Θ * 10 ^ 10 ≤ T ^ 4 := by
    have c1 : Θ ^ 20 ≤ T := le_trans (le_mul_of_one_le_left (by positivity) hP1) hThetaPowKMulPowTwentyLeT
    have c2 : 2 * Θ * 10 ^ 10 ≤ Θ ^ 20 := by
      have : (10 : ℝ) ^ 10 * 2 ≤ Θ ^ 19 := by
        calc (10 : ℝ) ^ 10 * 2 ≤ 100 ^ 19 := by norm_num
          _ ≤ Θ ^ 19 := pow_le_pow_left₀ (by norm_num) hΘ 19
      have e : Θ ^ 20 = Θ * Θ ^ 19 := by ring
      rw [e]; nlinarith
    have hTLeTFourth : T ≤ T ^ 4 := le_self_pow₀ hOneLeT5 (by norm_num)
    linarith
  have hScaledTSixthLeHTSq : T ^ 6 * (2 * Θ) * 10 ^ 10 ≤ h * T ^ 2 := by
    calc T ^ 6 * (2 * Θ) * 10 ^ 10 = T ^ 6 * (2 * Θ * 10 ^ 10) := by ring
      _ ≤ T ^ 6 * T ^ 4 := mul_le_mul_of_nonneg_left hScaledTwoThetaLeTFourth (by positivity)
      _ = T ^ 8 * T ^ 2 := by ring
      _ ≤ h * T ^ 2 := mul_le_mul_of_nonneg_right hh (by positivity)
  have hHNonneg : 0 ≤ H := by positivity
  have hx : 0 ≤ h * T ^ 2 := by positivity
  nlinarith

theorem absorb_log_term {carrier2 laurentUpper D C h W ρ E T Θ : ℝ} (hLaurentLe : carrier2 ≤ laurentUpper) (hD0 : 0 ≤ D) (hC : 0 ≤ C) (hW : 1 ≤ W)
    (hρ : 1 ≤ ρ) (hENonneg : 0 ≤ E) (hΘ : 100 ≤ Θ) (hThetaSqLeT : Θ ^ 2 ≤ T) (hh : T ^ 8 ≤ h)
    (hLogBound28 : Real.log (h * T ^ 2) ≤ 2 * Θ) :
    carrier2 * D + C * h * W * ρ * (E + 1) + 3 * T ^ 6 * Real.log (h * T ^ 2) ≤
      laurentUpper * D + (C + 1) * h * W * ρ * (E + 1) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (by nlinarith) hThetaSqLeT
  have hhNonneg2 : 0 ≤ h := le_trans (by positivity) hh
  have a1 : carrier2 * D ≤ laurentUpper * D := mul_le_mul_of_nonneg_right hLaurentLe hD0
  have a2 : h ≤ h * W * ρ * (E + 1) := by
    have : (1 : ℝ) ≤ W * ρ * (E + 1) := by
      have := mul_le_mul hW hρ (by norm_num) (by linarith)
      nlinarith
    nlinarith
  have a3 : 3 * T ^ 6 * Real.log (h * T ^ 2) ≤ h := by
    have b1 : 3 * T ^ 6 * Real.log (h * T ^ 2) ≤ 3 * T ^ 6 * (2 * Θ) :=
      mul_le_mul_of_nonneg_left hLogBound28 (by positivity)
    have b2 : 6 * Θ ≤ T ^ 2 := by nlinarith
    have hTripleTSixthMulLeTEighth : 3 * T ^ 6 * (2 * Θ) ≤ T ^ 8 := by
      calc 3 * T ^ 6 * (2 * Θ) = T ^ 6 * (6 * Θ) := by ring
        _ ≤ T ^ 6 * T ^ 2 := mul_le_mul_of_nonneg_left b2 (by positivity)
        _ = T ^ 8 := by ring
    linarith
  nlinarith

theorem ten_inv_le_rpow_neg {T : ℝ} (hT : 1 ≤ T) (ht : 10 ≤ T ^ (1 / 1000 : ℝ)) : 10 * T⁻¹ ≤ T ^ (-(9 / 10 : ℝ)) := by
  have hTPos4 : 0 < T := by linarith
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have e : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hTPos4]; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_right (ht.trans h1) (inv_nonneg.mpr hTPos4.le)

theorem theta_error_le_two_rpow {targetType o θ T : ℝ} (hθ : θ ≤ 1) (hT : 1 ≤ T) (ht : 10 ≤ T ^ (1 / 1000 : ℝ)) :
    targetType * o + T ^ (-(9 / 10 : ℝ)) + (2 * θ + 8) * T⁻¹ ≤ targetType * o + 2 * T ^ (-(9 / 10 : ℝ)) := by
  have h1 := ten_inv_le_rpow_neg hT ht
  have h0 : 0 ≤ T⁻¹ := inv_nonneg.mpr (by linarith)
  nlinarith

theorem budget_sub_pow_twenty_le {U Θ smallParam : ℝ} (hl : smallParam ≤ Θ) (hΘ : 100 ≤ Θ) : U - Θ ^ 20 ≤ U - 3 * Θ ^ 2 - 20 * smallParam := by
  have hOneLeTheta9 : (1 : ℝ) ≤ Θ := by linarith
  have h3 : Θ ^ 3 ≤ Θ ^ 20 := pow_le_pow_right₀ hOneLeTheta9 (by norm_num)
  have h2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have e : Θ ^ 3 = Θ * Θ ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hΘ (by positivity)
  nlinarith


theorem sq_expansion_le_mul {G M scaledRoot δ a c e b : ℝ} (hM : 1 ≤ M) (hGNonneg : 0 ≤ G) (hG : G ≤ M * scaledRoot ^ 2) (hOneLeLevel : 1 ≤ scaledRoot)
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hc : 0 ≤ c) (he : 0 ≤ e) (hb : 0 ≤ b) (ht : a + c + e + b ≤ 10) :
    (Real.sqrt G + ((a + c) * Real.sqrt M + e + b)) ^ 2 - G + 20 * (δ + c) * M * scaledRoot ≤
      M * (scaledRoot * (12 * (a + c + e + b) + 20 * (δ + c))) := by
  have hSizeNonneg3 : 0 ≤ M := by linarith
  have hOneLeSqrtM : 1 ≤ Real.sqrt M := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM
  have hSqSqrtM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hSizeNonneg3
  have hsG : Real.sqrt G ≤ Real.sqrt M * scaledRoot := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ scaledRoot), ← Real.sqrt_mul hSizeNonneg3]; exact Real.sqrt_le_sqrt hG
  have hSqSqrtG : Real.sqrt G ^ 2 = G := Real.sq_sqrt hGNonneg
  have hSqrtGNonneg : 0 ≤ Real.sqrt G := Real.sqrt_nonneg G
  set s := a + c + e + b with hs
  have hs0 : 0 ≤ s := by positivity
  have hx0 : 0 ≤ (a + c) * Real.sqrt M + e + b := by positivity
  have hx : (a + c) * Real.sqrt M + e + b ≤ s * Real.sqrt M := by rw [hs]; nlinarith
  have e1 : (Real.sqrt G + ((a + c) * Real.sqrt M + e + b)) ^ 2 - G =
      2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b) + ((a + c) * Real.sqrt M + e + b) ^ 2 := by
    linear_combination hSqSqrtG
  have e2 : 2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b) ≤ 2 * M * scaledRoot * s := by
    calc 2 * Real.sqrt G * ((a + c) * Real.sqrt M + e + b)
        ≤ 2 * (Real.sqrt M * scaledRoot) * (s * Real.sqrt M) := by gcongr
      _ = 2 * Real.sqrt M ^ 2 * scaledRoot * s := by ring
      _ = 2 * M * scaledRoot * s := by rw [hSqSqrtM]
  have hExpEqPow2 : ((a + c) * Real.sqrt M + e + b) ^ 2 ≤ 10 * M * scaledRoot * s := by
    calc ((a + c) * Real.sqrt M + e + b) ^ 2 ≤ (s * Real.sqrt M) ^ 2 := by gcongr
      _ = s * s * Real.sqrt M ^ 2 := by ring
      _ ≤ s * 10 * M := by rw [hSqSqrtM]; gcongr
      _ ≤ 10 * M * scaledRoot * s := by nlinarith [mul_nonneg (mul_nonneg hSizeNonneg3 hs0) (sub_nonneg.mpr hOneLeLevel)]
  rw [e1]
  nlinarith

theorem kernel_bound_of_rpow_bounds {M T S s0 : ℝ} (hT : 1 ≤ T) (hSizeNonneg3 : 0 ≤ M) (hM : M ≤ T) (hS0 : 0 ≤ S) (hS : S ≤ T)
    (hs0 : 0 ≤ s0) (h1 : 4 * T ^ (-(3 / 4 : ℝ)) ≤ s0 ^ 2) : hKBound6 (M * (T ^ 4)⁻¹) S ≤ s0 := by
  have hTPos4 : 0 < T := by linarith
  have hTi : T⁻¹ ≤ T ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hx0 : 0 ≤ M * (T ^ 4)⁻¹ := by positivity
  have hx1 : M * (T ^ 4)⁻¹ ≤ T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc M ≤ T := hM
      _ ≤ T⁻¹ * T ^ 4 := by
        rw [show T⁻¹ * T ^ 4 = T ^ 3 by field_simp]; exact le_self_pow₀ hT (by norm_num)
  have hx2 : M * (T ^ 4)⁻¹ * S ≤ T⁻¹ := by
    have : M * (T ^ 4)⁻¹ * S ≤ T * (T ^ 4)⁻¹ * T := by gcongr
    calc M * (T ^ 4)⁻¹ * S ≤ T * (T ^ 4)⁻¹ * T := this
      _ = (T ^ 2)⁻¹ := by field_simp
      _ ≤ T⁻¹ := inv_anti₀ hTPos4 (le_self_pow₀ hT (by norm_num))
  have hx3 : (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 4 : ℝ)) := by
    calc (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ T⁻¹ ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hx0 hx1 (by norm_num)
      _ = T ^ (-(3 / 4 : ℝ)) := by rw [Real.inv_rpow hTPos4.le, Real.rpow_neg hTPos4.le]
  unfold hKBound6
  rw [show s0 = Real.sqrt (s0 ^ 2) from (Real.sqrt_sq hs0).symm]
  apply Real.sqrt_le_sqrt
  linarith

theorem low_digit_sum_and_inv_scale_bounds {sc : InfiniteDepthScaling} {η P : ℝ} (hT : 1 ≤ sc.T) (hEtaPos12 : 0 < η) (hEtaLe : η ≤ 1) (hP : 160000 ≤ P)
    (hP' : P * PrimePowerApproximation.lowDigitSum sc 9 ≤ η) :
    PrimePowerApproximation.lowDigitSum sc 4 ≤ Real.sqrt η / 200 ∧ PrimePowerApproximation.thirdOrderTolerance sc ≤ Real.sqrt η / 200 ∧ sc.T⁻¹ ≤ Real.sqrt η / 200 ∧
      4 * sc.T ^ (-(3 / 4 : ℝ)) ≤ (Real.sqrt η / 200) ^ 2 := by
  have hTPos4 : 0 < sc.T := by linarith
  have he0 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hLowDigitSumLeEtaDiv : PrimePowerApproximation.lowDigitSum sc 9 ≤ η / 160000 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hEtaPos12.le
  have hEtaLeSqrtEta : η ≤ Real.sqrt η := by
    have h1 : Real.sqrt η ≤ 1 := by rw [Real.sqrt_le_one]; exact hEtaLe
    have h0 := Real.sqrt_nonneg η
    nlinarith
  have hTNegPowLeLowDigitSum : sc.T ^ (-(3 / 4 : ℝ)) ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hTi : sc.T⁻¹ ≤ sc.T ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h4 : PrimePowerApproximation.lowDigitSum sc 4 ≤ PrimePowerApproximation.lowDigitSum sc 9 := ScaleLemmas3.low_digit_sum_mono hT (by norm_num)
  have h3 : PrimePowerApproximation.thirdOrderTolerance sc ≤ PrimePowerApproximation.lowDigitSum sc 9 := ScaleLemmas3.low_digit_sum_mono hT (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rw [div_pow, hsq]
  linarith

theorem weighted_error_sum_le2 {scaledRoot n δ δ₁ η x₁ x₂ x₃ x₄ : ℝ} (hLevelNonneg : 0 ≤ scaledRoot) (hOneLeLevel : scaledRoot ≤ n) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁)
    (hη : 0 ≤ η) (h₁ : x₁ ≤ Real.sqrt η / 200) (h₂ : x₂ ≤ Real.sqrt η / 200) (h₃ : x₃ ≤ Real.sqrt η / 200)
    (h₄ : x₄ ≤ Real.sqrt η / 200) :
    scaledRoot * (12 * ((8 * δ₁ + Real.sqrt η + 4 * x₁) + x₂ + x₃ + 2 * x₄) + 20 * ((δ + Real.sqrt η + 3 * x₁) + x₂)) ≤
      400 * n * (δ + δ₁ + Real.sqrt η) := by
  have hs := Real.sqrt_nonneg η
  have hWeightedErrorLe : 12 * ((8 * δ₁ + Real.sqrt η + 4 * x₁) + x₂ + x₃ + 2 * x₄) + 20 * ((δ + Real.sqrt η + 3 * x₁) + x₂) ≤
      100 * (δ + δ₁ + Real.sqrt η) := by linarith
  have hScaledDeltaSumNonneg : 0 ≤ 100 * (δ + δ₁ + Real.sqrt η) := by positivity
  calc _ ≤ scaledRoot * (100 * (δ + δ₁ + Real.sqrt η)) := mul_le_mul_of_nonneg_left hWeightedErrorLe hLevelNonneg
    _ ≤ n * (100 * (δ + δ₁ + Real.sqrt η)) := mul_le_mul_of_nonneg_right hOneLeLevel hScaledDeltaSumNonneg
    _ ≤ 400 * n * (δ + δ₁ + Real.sqrt η) := by nlinarith

end ZetaTheory.SieveParams.towerOutputBound.ErrorAbsorption

end
