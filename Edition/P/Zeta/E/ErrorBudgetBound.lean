/- Reading edition
Shows a combined error expression involving √ε, low digit sums and the grouped index
cardinality, divided by √κ, is at most Θ^(−A). This uses Θ at least 100, ε = Θ^(−C) for
the stated C, Θ ^ c at most the scale T, m at most Θ, and c at least 3 ^ 8 * (A + C₀ + 10).
-/

module
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.F.FrameGramDefinitions

@[expose] public section

noncomputable section

namespace ZetaTheory.Full2.ConeApproximationAssembly.ErrorBudgetBound

open ZeroEstimates

theorem normalized_low_digit_error_le_neg_rpow {A C₀ baseCoeff C c m κ : ℕ} (hC : C = 2 * (A + C₀ + baseCoeff + 10)) (hc : 3 ^ 8 * (A + C₀ + 10) ≤ c)
    {sc : InfiniteDepthScaling} {Θ ε : ℝ} (hΘ : 100 ≤ Θ) (hThetaPowCLeT : Θ ^ c ≤ sc.T) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ)
    (hκ : 1 ≤ κ) :
    ((C₀ : ℝ) * ((baseCoeff : ℝ) * (m : ℝ) ^ 3 * √ε + PrimePowerApproximation.lowDigitSum sc 5 + PrimePowerApproximation.lowDigitSum sc 5 + PrimePowerApproximation.lowDigitSum sc 7) *
        √(Fintype.card (ZetaTheory.BlockIndex3.GroupedIndex Unit κ m) : ℝ) + 2 * PrimePowerApproximation.lowDigitSum sc 6) / √(κ : ℝ) ≤ Θ ^ (-(A : ℝ)) := by
  subst hC
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowAPos : (0 : ℝ) < Θ ^ A := pow_pos hThetaPos _
  have hOneLeThetaPowC : (1 : ℝ) ≤ Θ ^ C₀ := one_le_pow₀ hOneLeTheta
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le (pow_pos hThetaPos _) hThetaPowCLeT
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hOneLeTheta) hThetaPowCLeT
  have hNatLeThetaPow : ∀ x : ℕ, (x : ℝ) ≤ Θ ^ x := by
    intro x
    induction x with
    | zero => simp
    | succ k ih =>
      have h1 : (1 : ℝ) ≤ Θ ^ k := one_le_pow₀ hOneLeTheta
      have h2 : 100 * Θ ^ k ≤ Θ ^ k * Θ := by nlinarith
      push_cast
      rw [pow_succ]
      nlinarith
  have hA : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg hThetaPos.le, Real.rpow_natCast]
  have hs : √ε = (Θ ^ A * Θ ^ C₀ * Θ ^ baseCoeff * Θ ^ 10)⁻¹ := by
    rw [hε, Real.sqrt_eq_rpow, ← Real.rpow_mul hThetaPos.le]
    rw [show (-(((2 * (A + C₀ + baseCoeff + 10) : ℕ) : ℝ)) * (1 / 2 : ℝ)) = -(((A + C₀ + baseCoeff + 10 : ℕ)) : ℝ) by
      push_cast; ring]
    rw [Real.rpow_neg hThetaPos.le, Real.rpow_natCast]
    congr 1
    ring
  have hs0 : 0 ≤ √ε := Real.sqrt_nonneg _
  have hLowDigitSumLe : ∀ j ≤ 7, PrimePowerApproximation.lowDigitSum sc j ≤ (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ := by
    intro j hj
    unfold PrimePowerApproximation.lowDigitSum
    have hc' : (3 : ℝ) ^ 8 * ((A : ℝ) + C₀ + 10) ≤ c := by exact_mod_cast hc
    have hANonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have hCNonneg : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
    have hThirdPowSevenNonneg : (0 : ℝ) ≤ (1 / 3) ^ 7 := by positivity
    calc sc.T ^ (-((1 / 3 : ℝ) ^ j)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 7)) := by
          apply Real.rpow_le_rpow_of_exponent_le hOneLeT
          have : (1 / 3 : ℝ) ^ 7 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          linarith
      _ ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 7)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hThetaPos _) hThetaPowCLeT (by linarith)
      _ = Θ ^ ((c : ℝ) * (-((1 / 3 : ℝ) ^ 7))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaPos.le]
      _ ≤ Θ ^ (-(((A + C₀ + 10 : ℕ)) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le hOneLeTheta
          push_cast
          norm_num at hc' ⊢
          linarith
      _ = (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ := by
          rw [Real.rpow_neg hThetaPos.le, Real.rpow_natCast]
          congr 1
          ring
  have hLowDigitSumNonneg : ∀ j, 0 ≤ PrimePowerApproximation.lowDigitSum sc j := fun j => Real.rpow_nonneg hTPos.le _
  have hcard : (Fintype.card (ZetaTheory.BlockIndex3.GroupedIndex Unit κ m) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by
    simp [ZetaTheory.BlockIndex3.GroupedIndex, Fintype.card_prod]
  have hK1 : (1 : ℝ) ≤ √(κ : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hκ
  have hK0 : (0 : ℝ) < √(κ : ℝ) := by linarith
  have hSqrtMAddOneNonneg : (0 : ℝ) ≤ √((m : ℝ) + 1) := Real.sqrt_nonneg _
  have hR : √((m : ℝ) + 1) ≤ Θ := by
    rw [Real.sqrt_le_left hThetaPos.le]
    nlinarith
  rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), hA]
  set K := √(κ : ℝ) with hKEq
  set R := √((m : ℝ) + 1) with hRDef
  set lowDigitFive := PrimePowerApproximation.lowDigitSum sc 5
  set lowDigitSix := PrimePowerApproximation.lowDigitSum sc 6
  set lowDigitSeven := PrimePowerApproximation.lowDigitSum sc 7
  set E := (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ with hEEq
  have hFiveLeE : lowDigitFive ≤ E := hLowDigitSumLe 5 (by norm_num)
  have hSixLeE : lowDigitSix ≤ E := hLowDigitSumLe 6 (by norm_num)
  have hSevenLeE : lowDigitSeven ≤ E := hLowDigitSumLe 7 (by norm_num)
  have he : lowDigitFive + lowDigitFive + lowDigitSeven ≤ 3 * E := by linarith
  have hSixNonneg : 0 ≤ lowDigitSix := hLowDigitSumNonneg 6
  have hENonneg2 : 0 ≤ E := by positivity
  have hSqrtEpsTermLe : (C₀ : ℝ) * baseCoeff * (m : ℝ) ^ 3 * √ε * R ≤ Θ ^ C₀ * Θ ^ baseCoeff * Θ ^ 3 * √ε * Θ := by
    have h3 : (m : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 3
    have := hNatLeThetaPow C₀
    have := hNatLeThetaPow baseCoeff
    gcongr
  have hThetaProd : Θ ^ C₀ * Θ ^ baseCoeff * Θ ^ 3 * √ε * Θ = (Θ ^ A * Θ ^ 6)⁻¹ := by
    rw [hs]
    field_simp
  have hDigitSumTermLe : (C₀ : ℝ) * (lowDigitFive + lowDigitFive + lowDigitSeven) * R ≤ Θ ^ C₀ * (3 * E) * Θ := by
    have hC := hNatLeThetaPow C₀
    have h5 : 0 ≤ lowDigitFive := hLowDigitSumNonneg 5
    have h7 : 0 ≤ lowDigitSeven := hLowDigitSumNonneg 7
    have hb : 0 ≤ Θ ^ C₀ * (3 * E) := mul_nonneg (by positivity) (by linarith)
    exact mul_le_mul (mul_le_mul hC he (by linarith) (by positivity)) hR hSqrtMAddOneNonneg hb
  have hsum : (C₀ : ℝ) * (baseCoeff * (m : ℝ) ^ 3 * √ε + lowDigitFive + lowDigitFive + lowDigitSeven) * R + 2 * lowDigitSix ≤ (Θ ^ A)⁻¹ := by
    have hsplit : (C₀ : ℝ) * (baseCoeff * (m : ℝ) ^ 3 * √ε + lowDigitFive + lowDigitFive + lowDigitSeven) * R =
        (C₀ : ℝ) * baseCoeff * (m : ℝ) ^ 3 * √ε * R + (C₀ : ℝ) * (lowDigitFive + lowDigitFive + lowDigitSeven) * R := by ring
    have hThetaPolyLePowTen : Θ ^ 4 + 3 * Θ + 2 ≤ Θ ^ 10 := by
      have h4 : Θ ≤ Θ ^ 4 := by
        calc Θ = Θ ^ 1 := (pow_one Θ).symm
          _ ≤ Θ ^ 4 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
      have hHundredLeThetaPowSix : 100 ≤ Θ ^ 6 := by
        calc (100 : ℝ) ≤ Θ := hΘ
          _ = Θ ^ 1 := (pow_one Θ).symm
          _ ≤ Θ ^ 6 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
      have hHundredThetaPowFourLe : 100 * Θ ^ 4 ≤ Θ ^ 6 * Θ ^ 4 :=
        mul_le_mul_of_nonneg_right hHundredLeThetaPowSix (by positivity)
      have : Θ ^ 10 = Θ ^ 6 * Θ ^ 4 := by ring
      nlinarith
    have hfin : (Θ ^ A * Θ ^ 6)⁻¹ + Θ ^ C₀ * (3 * E) * Θ + 2 * E ≤ (Θ ^ A)⁻¹ := by
      have hThetaPowCPos : (0 : ℝ) < Θ ^ C₀ := by positivity
      calc (Θ ^ A * Θ ^ 6)⁻¹ + Θ ^ C₀ * (3 * E) * Θ + 2 * E
          = (Θ ^ 4 * Θ ^ C₀ + 3 * Θ * Θ ^ C₀ + 2) / (Θ ^ A * Θ ^ C₀ * Θ ^ 10) := by
            rw [hEEq]
            field_simp
        _ ≤ (Θ ^ C₀ * Θ ^ 10) / (Θ ^ A * Θ ^ C₀ * Θ ^ 10) := by
            gcongr
            nlinarith [mul_le_mul_of_nonneg_left hThetaPolyLePowTen hThetaPowCPos.le]
        _ = (Θ ^ A)⁻¹ := by
            field_simp
    rw [hsplit]
    linarith
  rw [div_le_iff₀ hK0]
  have hCombinedErrorLe : (C₀ : ℝ) * (baseCoeff * (m : ℝ) ^ 3 * √ε + lowDigitFive + lowDigitFive + lowDigitSeven) * (K * R) + 2 * lowDigitSix ≤
      ((C₀ : ℝ) * (baseCoeff * (m : ℝ) ^ 3 * √ε + lowDigitFive + lowDigitFive + lowDigitSeven) * R + 2 * lowDigitSix) * K := by
    nlinarith [mul_nonneg hSixNonneg (sub_nonneg.2 hK1)]
  calc _ ≤ _ := hCombinedErrorLe
    _ ≤ (Θ ^ A)⁻¹ * K := mul_le_mul_of_nonneg_right hsum hK0.le

end ZetaTheory.Full2.ConeApproximationAssembly.ErrorBudgetBound

end
