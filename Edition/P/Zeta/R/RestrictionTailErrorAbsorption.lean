/- Reading edition
Bounds a sum of a Λ-weighted error term, a level-three tail, and a square-root M term by
the level-nine scaling tail under large-T assumptions.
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

namespace ZetaTheory.Base.AuxiliaryWitnesses.RestrictionTailBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter

theorem combined_err_le_tail_nine {sc : InfiniteDepthScaling} (hT : isAdmissible2 sc) {M Λ : ℝ} (hSizeNonneg3 : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (hLambdaLower3 : 0 ≤ Λ) (hΛ : Λ ≤ sc.T ^ (1 / 100 : ℝ)) :
    Λ * hKBound6 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) + lowDigitSum sc 3 + 2 * (lowDigitSum sc 2 * Real.sqrt M) ≤ lowDigitSum sc 9 := by
  obtain ⟨hTLower, -, -⟩ := hT
  have e2 : lowDigitSum sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by rw [ZetaTheory.PrimePowerApproximation.lowDigitSum]; norm_num
  have hDigitThree : lowDigitSum sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by rw [ZetaTheory.PrimePowerApproximation.lowDigitSum]; norm_num
  have hDigitNine : lowDigitSum sc 9 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := rfl
  rw [e2, hDigitThree, hDigitNine]
  generalize hTEq4 : sc.T = T at hM hΛ hTLower ⊢
  have hSixteenLeT : (16 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hTLower
  have hOneLeT : (1 : ℝ) ≤ T := le_trans (by norm_num) hSixteenLeT
  have hTPos : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) hSixteenLeT
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (-(1 / 27 : ℝ)) := ⟨_, rfl⟩
  rw [← hu]
  have h5 : (5 : ℝ) ≤ T ^ (1 / 54 : ℝ) := by
    have hp : (5 : ℝ) ^ 54 ≤ T :=
      calc (5 : ℝ) ^ 54 ≤ 10 ^ 54 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ T := hTLower
    have hFiveRoot : (5 : ℝ) = ((5 : ℝ) ^ 54) ^ (1 / 54 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (5 : ℝ) = ((5 : ℝ) ^ 54) ^ (1 / 54 : ℝ) := hFiveRoot
      _ ≤ T ^ (1 / 54 : ℝ) := Real.rpow_le_rpow (by positivity) hp (by norm_num)
  have h4 : 5 * u ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
    have hs : u = T ^ (-(1 / 54 : ℝ)) * T ^ (-(1 / 54 : ℝ)) := by
      rw [hu, ← Real.rpow_add hTPos]; norm_num
    have hpos : 0 < T ^ (1 / 54 : ℝ) := Real.rpow_pos_of_pos hTPos _
    have hs1 : 5 * T ^ (-(1 / 54 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hTPos.le, ← div_eq_mul_inv, div_le_one hpos]; exact h5
    have hPowMono : T ^ (-(1 / 54 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have hnn : 0 ≤ T ^ (-(1 / 54 : ℝ)) := Real.rpow_nonneg hTPos.le _
    calc 5 * u = (5 * T ^ (-(1 / 54 : ℝ))) * T ^ (-(1 / 54 : ℝ)) := by rw [hs]; ring
      _ ≤ 1 * T ^ (-(1 / 54 : ℝ)) := mul_le_mul_of_nonneg_right hs1 hnn
      _ ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by rw [one_mul]; exact hPowMono
  have hsq : Real.sqrt M ≤ T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos.le]; norm_num
  have hTwoMulLe : 2 * (T ^ (-(1 / 9 : ℝ)) * Real.sqrt M) ≤ 2 * u := by
    have hProductLeU : T ^ (-(1 / 9 : ℝ)) * T ^ (1 / 2000 : ℝ) ≤ u := by
      rw [hu, ← Real.rpow_add hTPos]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hTPos.le (-(1 / 9 : ℝ)))
    linarith
  have hRootLeT : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = T := Real.rpow_one T
  have hInvNonneg : 0 ≤ (T ^ 9)⁻¹ := by positivity
  have hτ : (T ^ 9)⁻¹ ≤ (T ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by norm_num))
  have hInvPowLe : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ (T ^ 2)⁻¹ := by
    calc ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 3)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow hInvNonneg hτ (by norm_num)
      _ = T ^ ((-3 : ℝ) * (3 / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg hTPos.le, ← Real.rpow_mul hTPos.le]; norm_num
      _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = (T ^ 2)⁻¹ := by rw [Real.rpow_neg hTPos.le]; norm_cast
  have hκ : hKBound6 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 / T := by
    have hSumLe : 3 * ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) + (T ^ 9)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (2 / T) ^ 2 := by
      have h2 : (T ^ 9)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (T ^ 3)⁻¹ * T :=
        mul_le_mul hτ hRootLeT (Real.rpow_nonneg hTPos.le _) (by positivity)
      have e1 : (T ^ 3)⁻¹ * T = (T ^ 2)⁻¹ := by
        rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ hTPos.ne', mul_one]
      have hTwoDivSq : (2 / T) ^ 2 = 4 * (T ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
      rw [hTwoDivSq]; linarith
    rw [ZeroEstimates.hKBound6, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / T)]
    exact Real.sqrt_le_sqrt hSumLe
  have hLambdaKLeTwoU : Λ * hKBound6 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 * u := by
    have hKNonneg : 0 ≤ hKBound6 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) := by
      rw [ZeroEstimates.hKBound6]; exact Real.sqrt_nonneg _
    have hProductLeU : T ^ (1 / 100 : ℝ) * T⁻¹ ≤ u := by
      rw [hu, ← Real.rpow_neg_one, ← Real.rpow_add hTPos]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    calc Λ * hKBound6 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ T ^ (1 / 100 : ℝ) * (2 / T) :=
          mul_le_mul hΛ hκ hKNonneg (Real.rpow_nonneg hTPos.le _)
      _ = 2 * (T ^ (1 / 100 : ℝ) * T⁻¹) := by ring
      _ ≤ 2 * u := by linarith
  linarith

end ZetaTheory.Base.AuxiliaryWitnesses.RestrictionTailBound
