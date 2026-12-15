/- Reading edition
Bounds the sum of a square-root M term and a Λ-weighted error evaluated at M·T⁻⁴ by the
level-nine scaling tail under large-T bounds on M and Λ.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.B.BandBlockWeightBasicProperties
public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.U.UnselectedFactorWittBound
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.R.RestrictionDomination
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.S.StackedModulusChange
public import P.Zeta.N.NormBoundsForRestrictedFamilies


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.AuxiliaryWitnesses.QuarticTailAbsorption

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter

theorem sqrt_error_add_remainder_le_low_digit_sum {sc : InfiniteDepthScaling} (hT : isAdmissible2 sc) {M Λ : ℝ} (hSizeNonneg3 : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (hLambdaLower3 : 0 ≤ Λ) (hΛ : Λ ≤ sc.T ^ (1 / 100 : ℝ)) :
    thirdOrderTolerance sc / 2 * Real.sqrt M + Λ * hKBound6 (M * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ lowDigitSum sc 9 := by
  obtain ⟨hTLower, -, -⟩ := hT
  generalize hTEq4 : sc.T = T at hM hΛ hTLower ⊢
  have hSixteenLeT : (16 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hTLower
  have hOneLeT : (1 : ℝ) ≤ T := le_trans (by norm_num) hSixteenLeT
  have hTPos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) hSixteenLeT
  have hsq : Real.sqrt M ≤ T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos.le]; norm_num
  have hc : thirdOrderTolerance sc = T ^ (-(1 / 27 : ℝ)) := by
    rw [thirdOrderTolerance, lowDigitSum, hTEq4]; norm_num
  have hParamEq : lowDigitSum sc 9 = (T ^ ((1 / 3 : ℝ) ^ 9))⁻¹ := by
    rw [lowDigitSum, hTEq4, Real.rpow_neg hTPos.le]
  rw [hParamEq]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = T ^ ((1 / 3 : ℝ) ^ 9) := ⟨_, rfl⟩
  rw [← hb]
  have hBPos : 0 < b := hb ▸ Real.rpow_pos_of_pos hTPos _
  have hScaleLe : thirdOrderTolerance sc / 2 * Real.sqrt M ≤ b⁻¹ / 2 := by
    rw [hc]
    have hRpowProdLe : T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 2000 : ℝ) ≤ b⁻¹ := by
      rw [← Real.rpow_add hTPos, hb, ← Real.rpow_neg hTPos.le]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    calc T ^ (-(1 / 27 : ℝ)) / 2 * Real.sqrt M ≤ T ^ (-(1 / 27 : ℝ)) / 2 * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 2000 : ℝ)) / 2 := by ring
      _ ≤ b⁻¹ / 2 := by linarith
  have hRatioNonneg : 0 ≤ M * (T ^ 4)⁻¹ := by positivity
  have hRootLeT : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = T := Real.rpow_one T
  have hτ : M * (T ^ 4)⁻¹ ≤ (T ^ 3)⁻¹ := by
    calc M * (T ^ 4)⁻¹ ≤ T * (T ^ 4)⁻¹ := mul_le_mul_of_nonneg_right (hM.trans hRootLeT) (by positivity)
      _ = (T ^ 3)⁻¹ := by
        rw [show T ^ 4 = T * T ^ 3 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hTPos.ne', one_mul]
  have hRatioPowLe : (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ (T ^ 2)⁻¹ := by
    calc (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 3)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hRatioNonneg hτ (by norm_num)
      _ = T ^ ((-3 : ℝ) * (3 / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg hTPos.le, ← Real.rpow_mul hTPos.le]; norm_num
      _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = (T ^ 2)⁻¹ := by rw [Real.rpow_neg hTPos.le]; norm_cast
  have hκ : hKBound6 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 / T := by
    have hSumLeSq : 3 * (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + M * (T ^ 4)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (2 / T) ^ 2 := by
      have h2 : M * (T ^ 4)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (T ^ 3)⁻¹ * T :=
        mul_le_mul hτ hRootLeT (Real.rpow_nonneg hTPos.le _) (by positivity)
      have e1 : (T ^ 3)⁻¹ * T = (T ^ 2)⁻¹ := by
        rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ hTPos.ne', mul_one]
      have e2 : (2 / T) ^ 2 = 4 * (T ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
      rw [e2]; linarith
    rw [ZeroEstimates.hKBound6, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / T)]
    exact Real.sqrt_le_sqrt hSumLeSq
  have hLamTermLe : Λ * hKBound6 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ b⁻¹ / 2 := by
    have hab : T ^ (1 / 100 : ℝ) * b ≤ T ^ (1 / 2 : ℝ) := by
      rw [hb, ← Real.rpow_add hTPos]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have hcc : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by rw [← Real.rpow_add hTPos]; norm_num
    have hFourLeSqrt : 4 ≤ T ^ (1 / 2 : ℝ) := by
      have hFourEq : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hFourEq]; exact Real.rpow_le_rpow (by norm_num) hSixteenLeT (by norm_num)
    have key : 4 * (T ^ (1 / 100 : ℝ) * b) ≤ T := by
      calc 4 * (T ^ (1 / 100 : ℝ) * b) ≤ 4 * T ^ (1 / 2 : ℝ) := by linarith
        _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hFourLeSqrt (Real.rpow_nonneg hTPos.le _)
        _ = T := hcc
    have hKNonneg : 0 ≤ hKBound6 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) := by rw [ZeroEstimates.hKBound6]; exact Real.sqrt_nonneg _
    have hb' : b ≠ 0 := hBPos.ne'
    have hT' : T ≠ 0 := hTPos.ne'
    calc Λ * hKBound6 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ T ^ (1 / 100 : ℝ) * (2 / T) :=
          mul_le_mul hΛ hκ hKNonneg (Real.rpow_nonneg hTPos.le _)
      _ = (4 * (T ^ (1 / 100 : ℝ) * b) / T) * (b⁻¹ / 2) := by field_simp; ring
      _ ≤ 1 * (b⁻¹ / 2) := mul_le_mul_of_nonneg_right ((div_le_one hTPos).2 key) (by positivity)
      _ = b⁻¹ / 2 := one_mul _
  linarith

end ZetaTheory.Base.AuxiliaryWitnesses.QuarticTailAbsorption
