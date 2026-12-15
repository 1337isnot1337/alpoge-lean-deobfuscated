/- Reading edition
Combines elementary real inequalities in Θ, T, h and η to show the truncation error budget
is nonnegative and that the accumulated error terms stay below Θ^(−c1)/100.
-/

module
public import P.Zeta.I.IterationNumericParameterFacts

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound.IterationAssembly
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.ProfileFamilyConstruction ZetaTheory.MatrixExpBound


theorem truncation_budget_real_inequalities (supportedSet : ℕ) (c c₁ Θ T h η M N len ϖ o k t : ℝ)
    (hc₁ : (4 * supportedSet + 20 : ℝ) ≤ c₁) (hc : (1000000 : ℝ) * supportedSet + 1000000 * c₁ + 1000000 ≤ c)
    (hΘ : 10 ^ 9 ≤ Θ) (hT : 10 ^ 5000 ≤ T) (hThetaPowLe4 : Θ ^ c ≤ T) (hThetaLeT : Θ ≤ T) (hTLeH : T ≤ h)
    (hTPowLeH2 : T ^ 30 ≤ h) (hEtaLower5 : 0 < η) (hη : η ≤ Θ ^ (-c)) (hErrorNonneg18 : 0 ≤ o) (ho : o ≤ Θ ^ (-(c / 243)))
    (hM : 2 ≤ M) (hNPos7 : 0 ≤ N) (hN : N ≤ 2 * Θ) (hLengthNonneg : 0 ≤ len) (hl : len ≤ N)
    (hCardNe2 : 0 ≤ k) (hk : k ≤ 2 * ((Θ ^ 4) ^ supportedSet * Θ ^ 20)) (hVarpiNonneg2 : 0 ≤ ϖ) (hϖ : ϖ ≤ Θ ^ (-(c / 10)))
    (hScalarCondition : 0 ≤ t) (ht : t ≤ 2 * h / Θ ^ (4 * supportedSet + 10))
    (B : ℝ) (hB : B = 2 * h * Θ ^ 10 * (Θ ^ (-c₁) / 4 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + t +
      Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) + (2 * h * Θ ^ 10 + h) * T ^ (-(1 / 300 : ℝ)))
    (X : ℝ) (hXDef6 : X = (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) :
    0 ≤ M * (Θ ^ 4) ^ supportedSet * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) ∧
    N * (M * (Θ ^ 4) ^ supportedSet * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) + (len + 2) * X ≤
      h * M / (100 * Θ) ∧
    N * ((Θ ^ 4) ^ supportedSet * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o) + len * o ≤ Θ ^ (-c₁) / 100 ∧
    o ≤ Θ ^ (-c₁) / 100 := by
  have hThetaPos : 0 < Θ := lt_of_lt_of_le (by norm_num) hΘ
  have hThetaNeZero : Θ ≠ 0 := hThetaPos.ne'
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have hTenThousandLeTheta : (10000 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have hTPos4 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hOneLeT : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTLarge3 : (360000 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (360000 : ℝ) ≤ 10 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have hHPos : 0 < h := lt_of_lt_of_le hTPos4 hTLeH
  have hOneLeH : (1 : ℝ) ≤ h := le_trans hOneLeT hTLeH
  have hExponentCastNonneg : (0 : ℝ) ≤ supportedSet := Nat.cast_nonneg _
  have hMNonneg : 0 ≤ M := by linarith
  have hPowEqRpow : ∀ n : ℕ, Θ ^ n = Θ ^ (n : ℝ) := fun n => (Real.rpow_natCast Θ n).symm
  have mono : ∀ a b : ℝ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b hab => Real.rpow_le_rpow_of_exponent_le hOneLeTheta hab
  have hA : (Θ ^ 4) ^ supportedSet = Θ ^ (4 * (supportedSet : ℝ)) := by
    rw [← pow_mul, hPowEqRpow, Nat.cast_mul, Nat.cast_ofNat]
  have hThetaFourthPowNonneg : 0 ≤ (Θ ^ 4) ^ supportedSet := by positivity
  have hP : (Θ ^ 4) ^ supportedSet * Θ ^ 10 = Θ ^ (4 * (supportedSet : ℝ) + 10) := by
    rw [hA, hPowEqRpow 10, ← Real.rpow_add hThetaPos]; norm_num
  have hu : Θ ^ (-10 : ℝ) = (Θ ^ 10)⁻¹ := by
    rw [Real.rpow_neg hThetaPos.le, hPowEqRpow 10]; norm_num
  have hu0 : 0 ≤ Θ ^ (-10 : ℝ) := Real.rpow_nonneg hThetaPos.le _
  have height_root_le_of_coeff_bound : ∀ s y r : ℝ, 0 ≤ s → s ≤ Θ ^ y → 0 ≤ r → s ^ r ≤ Θ ^ (y * r) := by
    intro s y r hs hsy hr
    rw [Real.rpow_mul hThetaPos.le]
    exact Real.rpow_le_rpow hs hsy hr
  have hSqrtLeThetaPow : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → Real.sqrt s ≤ Θ ^ (y * (1 / 2)) := by
    intro s y hs hsy
    rw [Real.sqrt_eq_rpow]
    exact height_root_le_of_coeff_bound s y _ hs hsy (by norm_num)
  have small : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → y ≤ -(4 * supportedSet + 20) →
      Θ ^ (4 * (supportedSet : ℝ) + 10) * s ≤ Θ ^ (-10 : ℝ) := by
    intro s y hs hsy hy
    calc Θ ^ (4 * (supportedSet : ℝ) + 10) * s ≤ Θ ^ (4 * (supportedSet : ℝ) + 10) * Θ ^ y :=
          mul_le_mul_of_nonneg_left hsy (Real.rpow_nonneg hThetaPos.le _)
      _ = Θ ^ (4 * (supportedSet : ℝ) + 10 + y) := (Real.rpow_add hThetaPos _ _).symm
      _ ≤ Θ ^ (-10 : ℝ) := mono _ _ (by linarith)
  have hSmallPowerBound : ∀ s y : ℝ, 0 ≤ s → s ≤ Θ ^ y → y ≤ -(4 * supportedSet + c₁ + 10) →
      (Θ ^ 4) ^ supportedSet * s ≤ Θ ^ (-c₁ - 10) := by
    intro s y hs hsy hy
    rw [hA]
    calc Θ ^ (4 * (supportedSet : ℝ)) * s ≤ Θ ^ (4 * (supportedSet : ℝ)) * Θ ^ y :=
          mul_le_mul_of_nonneg_left hsy (Real.rpow_nonneg hThetaPos.le _)
      _ = Θ ^ (4 * (supportedSet : ℝ) + y) := (Real.rpow_add hThetaPos _ _).symm
      _ ≤ Θ ^ (-c₁ - 10) := mono _ _ (by linarith)
  have hVarpiBound := hSqrtLeThetaPow ϖ _ hVarpiNonneg2 hϖ
  have hEtaFourthRootBound := height_root_le_of_coeff_bound η (-c) (1 / 4) hEtaLower5.le hη (by norm_num)
  have hso := hSqrtLeThetaPow o _ hErrorNonneg18 ho
  have hTs : T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-(c / 300)) := by
    have h1 : Θ ^ (c / 300) ≤ T ^ (1 / 300 : ℝ) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hThetaPos.le c) hThetaPowLe4 (by norm_num : (0 : ℝ) ≤ 1 / 300)
      rwa [← Real.rpow_mul hThetaPos.le, mul_one_div] at this
    rw [Real.rpow_neg hTPos4.le, Real.rpow_neg hThetaPos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hThetaPos _) h1
  have hTNegPowNonneg : 0 ≤ T ^ (-(1 / 300 : ℝ)) := Real.rpow_nonneg hTPos4.le _
  have hScaledThetaNegCOneLe : (Θ ^ 4) ^ supportedSet * Θ ^ 10 * Θ ^ (-c₁) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.rpow_nonneg hThetaPos.le _) le_rfl (by linarith)
  have hScaledSqrtVarpiLe : (Θ ^ 4) ^ supportedSet * Θ ^ 10 * Real.sqrt ϖ ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.sqrt_nonneg _) hVarpiBound (by linarith only [hc, hc₁, hExponentCastNonneg])
  have hScaledEtaFourthRootLe : (Θ ^ 4) ^ supportedSet * Θ ^ 10 * η ^ (1 / 4 : ℝ) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.rpow_nonneg hEtaLower5.le _) hEtaFourthRootBound (by linarith only [hc, hc₁, hExponentCastNonneg])
  have hScaledSqrtOLe : (Θ ^ 4) ^ supportedSet * Θ ^ 10 * Real.sqrt o ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ (Real.sqrt_nonneg _) hso (by linarith)
  have hScaledTNegPowLe : (Θ ^ 4) ^ supportedSet * Θ ^ 10 * T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-10 : ℝ) := by
    rw [hP]; exact small _ _ hTNegPowNonneg hTs (by linarith)
  have hThetaPowDecay : (Θ ^ 4) ^ supportedSet * T ^ (-(1 / 300 : ℝ)) ≤ Θ ^ (-10 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hTNegPowNonneg) hScaledTNegPowLe
    exact le_mul_of_one_le_right hThetaFourthPowNonneg (one_le_pow₀ hOneLeTheta)
  have hScaledSmallTLe : (Θ ^ 4) ^ supportedSet * t ≤ 2 * h * Θ ^ (-10 : ℝ) := by
    have e : Θ ^ (4 * supportedSet + 10) = (Θ ^ 4) ^ supportedSet * Θ ^ 10 := by ring
    have hThetaFourthPowNeZero : (Θ ^ 4) ^ supportedSet ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hThetaNeZero)
    calc (Θ ^ 4) ^ supportedSet * t ≤ (Θ ^ 4) ^ supportedSet * (2 * h / Θ ^ (4 * supportedSet + 10)) :=
          mul_le_mul_of_nonneg_left ht hThetaFourthPowNonneg
      _ = 2 * h * Θ ^ (-10 : ℝ) := by
          rw [e, hu]; field_simp
  have hQ : ((Θ ^ 4) ^ supportedSet) ^ 3 * Θ ^ 30 = Θ ^ (12 * (supportedSet : ℝ) + 30) := by
    rw [show ((Θ ^ 4) ^ supportedSet) ^ 3 * Θ ^ 30 = Θ ^ (12 * supportedSet + 30) by ring, hPowEqRpow]; norm_num
  have hThetaPowMulVarpiLe : Θ ^ (12 * (supportedSet : ℝ) + 30) * ϖ ≤ Θ ^ (-10 : ℝ) * Θ ^ (-10 : ℝ) := by
    rw [← Real.rpow_add hThetaPos]
    calc Θ ^ (12 * (supportedSet : ℝ) + 30) * ϖ ≤ Θ ^ (12 * (supportedSet : ℝ) + 30) * Θ ^ (-(c / 10)) :=
          mul_le_mul_of_nonneg_left hϖ (Real.rpow_nonneg hThetaPos.le _)
      _ = Θ ^ (12 * (supportedSet : ℝ) + 30 + -(c / 10)) := (Real.rpow_add hThetaPos _ _).symm
      _ ≤ Θ ^ (-10 + -10 : ℝ) := mono _ _ (by linarith)
  have hScaledSqrtProductLe : (Θ ^ 4) ^ supportedSet * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) ≤ 2 * h * Θ ^ (-10 : ℝ) := by
    have h2u : 0 ≤ 2 * h * Θ ^ (-10 : ℝ) := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hHPos.le) hu0
    have key : ((Θ ^ 4) ^ supportedSet) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ) ≤ (2 * h * Θ ^ (-10 : ℝ)) ^ 2 := by
      have e1 : ((Θ ^ 4) ^ supportedSet) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ) =
          2 * h ^ 2 * (((Θ ^ 4) ^ supportedSet) ^ 2 * Θ ^ 10 * k) * ϖ := by ring
      have e2 : ((Θ ^ 4) ^ supportedSet) ^ 2 * Θ ^ 10 * k ≤ 2 * Θ ^ (12 * (supportedSet : ℝ) + 30) := by
        rw [← hQ]
        calc ((Θ ^ 4) ^ supportedSet) ^ 2 * Θ ^ 10 * k
            ≤ ((Θ ^ 4) ^ supportedSet) ^ 2 * Θ ^ 10 * (2 * ((Θ ^ 4) ^ supportedSet * Θ ^ 20)) :=
              mul_le_mul_of_nonneg_left hk (by positivity)
          _ = 2 * (((Θ ^ 4) ^ supportedSet) ^ 3 * Θ ^ 30) := by ring
      rw [e1]
      calc 2 * h ^ 2 * (((Θ ^ 4) ^ supportedSet) ^ 2 * Θ ^ 10 * k) * ϖ
          ≤ 2 * h ^ 2 * (2 * Θ ^ (12 * (supportedSet : ℝ) + 30)) * ϖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by positivity)) hVarpiNonneg2
        _ = 4 * h ^ 2 * (Θ ^ (12 * (supportedSet : ℝ) + 30) * ϖ) := by ring
        _ ≤ 4 * h ^ 2 * (Θ ^ (-10 : ℝ) * Θ ^ (-10 : ℝ)) := mul_le_mul_of_nonneg_left hThetaPowMulVarpiLe (by positivity)
        _ = (2 * h * Θ ^ (-10 : ℝ)) ^ 2 := by ring
    calc (Θ ^ 4) ^ supportedSet * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ)
        = Real.sqrt (((Θ ^ 4) ^ supportedSet) ^ 2 * (k * (2 * h * Θ ^ 10) * h * ϖ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hThetaFourthPowNonneg]
      _ ≤ Real.sqrt ((2 * h * Θ ^ (-10 : ℝ)) ^ 2) := Real.sqrt_le_sqrt key
      _ = 2 * h * Θ ^ (-10 : ℝ) := Real.sqrt_sq h2u
  have hAB : (Θ ^ 4) ^ supportedSet * B ≤ 14 * (h * Θ ^ (-10 : ℝ)) := by
    have e : (Θ ^ 4) ^ supportedSet * B = h / 2 * ((Θ ^ 4) ^ supportedSet * Θ ^ 10 * Θ ^ (-c₁)) +
        2 * h * ((Θ ^ 4) ^ supportedSet * Θ ^ 10 * Real.sqrt ϖ) + 2 * h * ((Θ ^ 4) ^ supportedSet * Θ ^ 10 * η ^ (1 / 4 : ℝ)) +
        2 * h * ((Θ ^ 4) ^ supportedSet * Θ ^ 10 * Real.sqrt o) + (Θ ^ 4) ^ supportedSet * t +
        (Θ ^ 4) ^ supportedSet * Real.sqrt (k * (2 * h * Θ ^ 10) * h * ϖ) +
        2 * h * ((Θ ^ 4) ^ supportedSet * Θ ^ 10 * T ^ (-(1 / 300 : ℝ))) + h * ((Θ ^ 4) ^ supportedSet * T ^ (-(1 / 300 : ℝ))) := by
      rw [hB]; ring
    rw [e]
    have t1 := mul_le_mul_of_nonneg_left hScaledThetaNegCOneLe hHPos.le
    have t2 := mul_le_mul_of_nonneg_left hScaledSqrtVarpiLe hHPos.le
    have hEstimate13 := mul_le_mul_of_nonneg_left hScaledEtaFourthRootLe hHPos.le
    have hMulNonneg6 := mul_le_mul_of_nonneg_left hScaledSqrtOLe hHPos.le
    have hHMulBound := mul_le_mul_of_nonneg_left hScaledTNegPowLe hHPos.le
    have t8 := mul_le_mul_of_nonneg_left hThetaPowDecay hHPos.le
    have t9 : 0 ≤ h * Θ ^ (-10 : ℝ) := mul_nonneg hHPos.le hu0
    linear_combination (1 / 2 : ℝ) * t1 + 2 * t2 + 2 * hEstimate13 + 2 * hMulNonneg6 + hScaledSmallTLe + hScaledSqrtProductLe + 2 * hHMulBound + t8 + (1 / 2 : ℝ) * t9
  have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hHPos.le
  have hSqrtHPos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hHPos
  have hLogHLeTwoSqrtH : Real.log h ≤ 2 * Real.sqrt h := by
    have e := Real.log_sqrt hHPos.le
    have := Real.log_le_sub_one_of_pos hSqrtHPos
    linarith
  have hLogHTCubeUpper : Real.log ((h * T) ^ 3) ≤ 12 * Real.sqrt h := by
    rw [Real.log_pow]
    have h1 : Real.log (h * T) ≤ Real.log (h * h) :=
      Real.log_le_log (mul_pos hHPos hTPos4) (mul_le_mul_of_nonneg_left hTLeH hHPos.le)
    rw [Real.log_mul hHPos.ne' hHPos.ne'] at h1
    push_cast
    linarith
  have hLogHTCubeNonneg : 0 ≤ Real.log ((h * T) ^ 3) :=
    Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT))
  have hTFifteenthLeSqrtH : T ^ 15 ≤ Real.sqrt h := by
    calc T ^ 15 = Real.sqrt ((T ^ 15) ^ 2) := (Real.sqrt_sq (pow_nonneg hTPos4.le 15)).symm
      _ ≤ Real.sqrt h := Real.sqrt_le_sqrt (by
          have e : (T ^ 15) ^ 2 = T ^ 30 := by ring
          rw [e]; exact hTPowLeH2)
  have hX : X ≤ h / (10000 * Θ ^ 2) / 3 := by
    rw [hXDef6, div_div, le_div_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos hThetaPos 2)) (by norm_num))]
    have hThetaSqLeTSq : Θ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hThetaPos.le hThetaLeT 2
    have hTSqSixthNonneg : 0 ≤ (T ^ 2) ^ 6 := by positivity
    calc (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) * (10000 * Θ ^ 2 * 3)
        ≤ (T ^ 2) ^ 6 * (12 * Real.sqrt h) * (10000 * T ^ 2 * 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLogHTCubeUpper hTSqSixthNonneg) (by linarith only [hThetaSqLeTSq]) (by positivity) (by positivity)
      _ = 360000 * T ^ 14 * Real.sqrt h := by ring
      _ ≤ T * T ^ 14 * Real.sqrt h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTLarge3 (pow_nonneg hTPos4.le _)) hSqrtHPos.le
      _ = T ^ 15 * Real.sqrt h := by ring
      _ ≤ Real.sqrt h * Real.sqrt h := mul_le_mul_of_nonneg_right hTFifteenthLeSqrtH hSqrtHPos.le
      _ = h := hsq
  have hXNonneg : 0 ≤ X := by rw [hXDef6]; exact mul_nonneg (by positivity) hLogHTCubeNonneg
  have hThetaNegTenLeInv : Θ ^ (-10 : ℝ) ≤ 1 / (10000 * Θ ^ 2) := by
    rw [hu, one_div]
    apply inv_anti₀ (mul_pos (by norm_num) (pow_pos hThetaPos 2))
    have hThetaLeEighthPow : Θ ≤ Θ ^ 8 := le_self_pow₀ hOneLeTheta (by norm_num)
    calc 10000 * Θ ^ 2 ≤ Θ ^ 8 * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hTenThousandLeTheta, hThetaLeEighthPow]) (by positivity)
      _ = Θ ^ 10 := by ring
  have hHDivThetaSqNonneg : 0 ≤ h / (10000 * Θ ^ 2) := by positivity
  have hThetaPowMulB : (Θ ^ 4) ^ supportedSet * B ≤ 14 * (h / (10000 * Θ ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hThetaNegTenLeInv hHPos.le
    rw [mul_one_div] at this
    linarith only [this, hAB]
  have hB0 : 0 ≤ B := by
    rw [hB]
    have h2 : 0 ≤ 2 * h * Θ ^ 10 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hHPos.le) (by positivity)
    have s1 : 0 ≤ Θ ^ (-c₁) / 4 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o :=
      add_nonneg (add_nonneg (add_nonneg (div_nonneg (Real.rpow_nonneg hThetaPos.le _) (by norm_num))
        (Real.sqrt_nonneg _)) (Real.rpow_nonneg hEtaLower5.le _)) (Real.sqrt_nonneg _)
    have s2 := Real.sqrt_nonneg (k * (2 * h * Θ ^ 10) * h * ϖ)
    have hTwoHThetaPowAddHNonneg : 0 ≤ 2 * h * Θ ^ 10 + h := add_nonneg h2 hHPos.le
    have hScaledTNegPowNonneg : 0 ≤ (2 * h * Θ ^ 10 + h) * T ^ (-(1 / 300 : ℝ)) := mul_nonneg hTwoHThetaPowAddHNonneg hTNegPowNonneg
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg h2 s1) hScalarCondition) s2) hScaledTNegPowNonneg
  have hD0 : 0 ≤ M * (Θ ^ 4) ^ supportedSet * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3) :=
    add_nonneg (mul_nonneg (mul_nonneg hMNonneg hThetaFourthPowNonneg) hB0) (mul_nonneg (by positivity) hLogHTCubeNonneg)
  have hw0 : 0 ≤ Θ ^ (-c₁ - 10) := Real.rpow_nonneg hThetaPos.le _
  have g1 := hSmallPowerBound _ _ (Real.sqrt_nonneg _) hVarpiBound (by linarith)
  have g2 := hSmallPowerBound _ _ (Real.rpow_nonneg hEtaLower5.le _) hEtaFourthRootBound (by linarith)
  have hScaledSqrtOBound := hSmallPowerBound _ _ (Real.sqrt_nonneg _) hso (by linarith only [hc, hc₁, hExponentCastNonneg])
  have hOLeThetaNegCOneSubTen : o ≤ Θ ^ (-c₁ - 10) := le_trans ho (mono _ _ (by linarith only [hc, hc₁, hExponentCastNonneg]))
  have hThetaNegCOneSplit : Θ ^ (-c₁) = Θ ^ (-c₁ - 10) * Θ ^ 10 := by
    rw [hPowEqRpow 10, ← Real.rpow_add hThetaPos]; congr 1; push_cast; ring
  have hScaledThetaLeTenthPow : 1600 * Θ ≤ Θ ^ 10 := by
    calc 1600 * Θ ≤ Θ ^ 9 * Θ :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith only [hTenThousandLeTheta]) (le_self_pow₀ hOneLeTheta (by norm_num))) hThetaPos.le
      _ = Θ ^ 10 := by ring
  have hScaleAux6 : 1600 * (Θ * Θ ^ (-c₁ - 10)) ≤ Θ ^ 10 * Θ ^ (-c₁ - 10) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hScaledThetaLeTenthPow hw0
  have hw1 : Θ ^ (-c₁ - 10) ≤ Θ * Θ ^ (-c₁ - 10) := le_mul_of_one_le_left hw0 hOneLeTheta
  refine ⟨hD0, ?_, ?_, ?_⟩
  · have hR : h * M / (100 * Θ) = 100 * (Θ * M * (h / (10000 * Θ ^ 2))) := by
      field_simp <;> ring
    rw [hR]
    have t1 : N * (M * ((Θ ^ 4) ^ supportedSet * B)) ≤ 2 * Θ * (M * (14 * (h / (10000 * Θ ^ 2)))) :=
      mul_le_mul hN (mul_le_mul_of_nonneg_left hThetaPowMulB hMNonneg) (mul_nonneg hMNonneg (mul_nonneg hThetaFourthPowNonneg hB0)) (mul_nonneg (by norm_num) hThetaPos.le)
    have t2 : (200 * N + len + 2) * X ≤ 403 * Θ * (h / (10000 * Θ ^ 2) / 3) :=
      mul_le_mul (by linarith only [hN, hl, hTenThousandLeTheta]) hX hXNonneg (mul_nonneg (by norm_num) hThetaPos.le)
    have hEstimate13 : 2 * (Θ * (h / (10000 * Θ ^ 2))) ≤ Θ * M * (h / (10000 * Θ ^ 2)) := by
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg hThetaPos.le hHDivThetaSqNonneg)
      linarith only [this]
    have e : N * (M * (Θ ^ 4) ^ supportedSet * B + 200 * (T ^ 2) ^ 6 * Real.log ((h * T) ^ 3)) + (len + 2) * X =
        N * (M * ((Θ ^ 4) ^ supportedSet * B)) + (200 * N + len + 2) * X := by
      rw [hXDef6]; ring
    rw [e]
    have hMulNonneg6 := mul_nonneg hThetaPos.le hHDivThetaSqNonneg
    linarith only [t1, t2, hEstimate13, hMulNonneg6]
  · rw [hThetaNegCOneSplit]
    have hI0 : 0 ≤ (Θ ^ 4) ^ supportedSet * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o :=
      add_nonneg (mul_nonneg hThetaFourthPowNonneg (by positivity)) (by linarith only [hErrorNonneg18])
    have hI : (Θ ^ 4) ^ supportedSet * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) + 4 * o ≤ 7 * Θ ^ (-c₁ - 10) := by
      have e : (Θ ^ 4) ^ supportedSet * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt o) =
          (Θ ^ 4) ^ supportedSet * Real.sqrt ϖ + (Θ ^ 4) ^ supportedSet * η ^ (1 / 4 : ℝ) + (Θ ^ 4) ^ supportedSet * Real.sqrt o := by ring
      rw [e]; linarith only [g1, g2, hScaledSqrtOBound, hOLeThetaNegCOneSubTen]
    have t1 := mul_le_mul hN hI hI0 (by linarith : (0 : ℝ) ≤ 2 * Θ)
    have t2 := mul_le_mul (le_trans hl hN) hOLeThetaNegCOneSubTen hErrorNonneg18 (by linarith : (0 : ℝ) ≤ 2 * Θ)
    linarith only [t1, t2, hScaleAux6]
  · rw [hThetaNegCOneSplit]; linarith only [hOLeThetaNegCOneSubTen, hw1, hScaleAux6, hw0]

theorem truncationErrorBudget_nonneg_and_small (supportedSet : ℕ) (c₁ : ℝ) (hc₁ : (4 * supportedSet + 20 : ℝ) ≤ c₁) (c : ℕ) (hc : 10 ^ 6 * (supportedSet + ⌈c₁⌉₊ + 1) ≤ c)
    {Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] {e e' : ℕ → ℕ} {G : ℕ} {L : List ℕ}
    (F : IterationNumericFacts supportedSet c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    0 ≤ truncationErrorBudget supportedSet sc h η (Fintype.card (Λ × Fin (m + 1))) (thetaPowerCeil supportedSet Θ) (Θ ^ 4) (scaledHeight3 h Θ) (Θ ^ (-c₁) / 4)
      (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) (jointJetMatrix supportedSet h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    (L.sum : ℝ) * truncationErrorBudget supportedSet sc h η (Fintype.card (Λ × Fin (m + 1))) (thetaPowerCeil supportedSet Θ) (Θ ^ 4) (scaledHeight3 h Θ) (Θ ^ (-c₁) / 4)
      (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) (jointJetMatrix supportedSet h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      ((L.length : ℝ) + 2) * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤
      h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / (100 * Θ) ∧
    (L.sum : ℝ) * ((Θ ^ 4) ^ supportedSet * (Real.sqrt (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) +
      4 * o₁ sc) + L.length * o₁ sc ≤ Θ ^ (-c₁) / 100 ∧
    o₁ sc ≤ Θ ^ (-c₁) / 100 := by
  have hcR : (1000000 : ℝ) * supportedSet + 1000000 * c₁ + 1000000 ≤ c := by
    have h1 : ((10 ^ 6 * (supportedSet + ⌈c₁⌉₊ + 1) : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    push_cast at h1
    have h2 := Nat.le_ceil c₁
    norm_num at h1
    linarith
  have hThirtyLeC : 30 ≤ c := by
    have h := hc
    norm_num at h
    omega
  have hTPos4 : 0 ≤ sc.T := le_trans (by positivity) F.hundred_le_T
  have hErrorNonneg18 : 0 ≤ o₁ sc := by
    unfold o₁ PrimePowerApproximation.lowDigitSum
    exact Real.rpow_nonneg hTPos4 _
  have hThetaPowLe4 : Θ ^ (c : ℝ) ≤ sc.T := by
    rw [Real.rpow_natCast]; exact F.hThetaPowLeT7 c le_rfl
  have hThetaLeT : Θ ≤ sc.T := by simpa using F.hThetaPowLeT7 1 (by omega)
  have hTLeH : sc.T ≤ h := by simpa using F.T_pow 1 (by omega)
  unfold truncationErrorBudget scaledHeight3
  exact truncation_budget_real_inequalities supportedSet (c : ℝ) c₁ Θ sc.T h η (Fintype.card (Λ × Fin (m + 1)) : ℝ) (L.sum : ℝ)
    (L.length : ℝ) (sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))) (o₁ sc) (thetaPowerCeil supportedSet Θ : ℝ) (jointJetMatrix supportedSet h Θ : ℝ) hc₁ hcR F.hThetaLarge4 F.hundred_le_T
    hThetaPowLe4 hThetaLeT hTLeH (F.T_pow 30 hThirtyLeC) F.etaPos F.etaLe hErrorNonneg18 F.hoLeOne2 F.hCardLower (Nat.cast_nonneg _) F.hNLeTwoTheta
    (Nat.cast_nonneg _) F.hLenLeN (Nat.cast_nonneg _) F.hKLe11 F.hVarpiNonneg F.hVarpi (NNReal.coe_nonneg _)
    F.heightBound7 _ rfl _ rfl

end ZetaTheory.MatrixExpBound.IterationAssembly
