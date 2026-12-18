/- Reading edition
Shows constants exist so that, under wide scale bounds, a bounded injective encoding set,
and R at most two fifths of h times a power of Θ, the truncated simplex family has a
uniform path approximation. The name integratedScore states no score. The plain names
hWitnessSpec5, hParamBound6, hSquareSiteLeTheta, hDzDef and hCoreSidesDef state a witness
specification, a parameter bound, a square site, and two definition tags. They hold a
lower bound on the second constant, its ceiling bound, a bound on the first constant, and
the definitions of powerLogTerm and invTTerm. The field name hNLeTwoTheta states a
bound on N. Its type bounds Real.log N by Θ.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.D.DyadicFiberDegreeBound
public import P.Zeta.S.SaturatedFamilyApproximation
public import P.Zeta.R.RepeatedSumConcentration
public import P.Zeta.F.FilterRefinementByPrefixClasses
public import P.Zeta.W.WeightedSimplexLogCardinality
public import P.Zeta.T.ThreeNodeGradedFamilyTransfer
public import P.Zeta.P.PolynomialBudgetInequalities

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.Filter ZetaTheory.BlockIndex3

set_option maxHeartbeats 800000 in
theorem integratedScore (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∀ cSize cs : ℕ, ∃ C : ℕ, ∀ rankConstant : ℕ, ∃ c : ℕ, ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling)
    (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N], ∀ hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R,
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), isBoundedInjectiveSet cSize 𝓔 N → (R : ℝ) ≤ twoFifths h * Θ ^ rankConstant →
      HasUniformPathApproximation (truncatedSimplexFamily (w := w) 𝓔 N (twoFifths h) R) (Θ ^ (rankConstant + C))
        (C * twoFifths h * m ^ 2 * (κ * (m + 1) * (Real.log N + C * m + C * Real.log (κ * m))) + sc.T ^ c)
        (sc.T ^ (-(49 / 50 : ℝ))) := by
  obtain ⟨firstConstant, hFirstConstantSpec, hf⟩ := FilterRefinement.exists_const_filter_inputs
  obtain ⟨secondConstant, hWitnessSpec5, hu⟩ := DefectVanishesOn.ThreeNodeTransfer.exists_three_node_transfer_bounds
  refine ⟨0, fun ce _ cSize _ => ⟨⌈firstConstant⌉₊ + 18 * ⌈secondConstant⌉₊ + cSize + 20, fun rankConstant => ⟨rankConstant + 1300, ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS 𝓔 hBoundedInjective hR
  have hExponentCast : ((⌈firstConstant⌉₊ + 18 * ⌈secondConstant⌉₊ + cSize + 20 : ℕ) : ℝ) = (⌈firstConstant⌉₊ : ℝ) + 18 * (⌈secondConstant⌉₊ : ℝ) + cSize + 20 := by
    push_cast; ring
  have hFirstConstantLeCeil : firstConstant ≤ (⌈firstConstant⌉₊ : ℝ) := Nat.le_ceil firstConstant
  have hParamBound6 : secondConstant ≤ (⌈secondConstant⌉₊ : ℝ) := Nat.le_ceil secondConstant
  have hn1 : (0 : ℝ) ≤ (⌈firstConstant⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ (⌈secondConstant⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ (cSize : ℝ) := Nat.cast_nonneg _
  have hThetaLower := hS.hThetaLower3
  rw [hExponentCast] at hThetaLower
  have hSquareSiteLeTheta : firstConstant ≤ Θ := by linarith
  have hEighteenMulLeTheta : 18 * secondConstant ≤ Θ := by linarith
  have hAddTwoLeTheta : (cSize : ℝ) + 2 ≤ Θ := by linarith
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hThetaPowLeT : ∀ k : ℕ, k ≤ rankConstant + 1300 → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ hOneLeTheta hk).trans hS.hThetaPowBound
  have hTPowLeMaxPow : ∀ k : ℕ, k ≤ rankConstant + 1300 → sc.T ^ k ≤ sc.T ^ (rankConstant + 1300) := fun k hk =>
    pow_le_pow_right₀ hOneLeT hk
  have hTLeH : sc.T ≤ h := (show sc.T ≤ sc.T ^ (rankConstant + 1300) by simpa using hTPowLeMaxPow 1 (by omega)).trans hS.scale9.hPowLeH
  have hOneLeH : (1 : ℝ) ≤ h := by linarith
  have hhPos : (0 : ℝ) < h := by linarith
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hLogHTLeThetaBound : Real.log (h * sc.T) ≤ Θ := hS.hLogHTLeTheta
  have hLogHTNonneg : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg hOneLeHT
  have hLogTLeTheta : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log hTPos (le_mul_of_one_le_left hTPos.le hOneLeH)) hLogHTLeThetaBound
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hThetaLeT : Θ ≤ sc.T := by simpa using hThetaPowLeT 1 (by omega)
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := hThetaPowLeT 2 (by omega)
  have hThetaCubeLeT : Θ ^ 3 ≤ sc.T := hThetaPowLeT 3 (by omega)
  have hFiveAddThetaLeT : 5 + Θ ≤ sc.T := by
    have a : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ hThetaPos.le
    linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
  have hThetaFifthLeT : Θ ^ 5 ≤ sc.T := hThetaPowLeT 5 (by omega)
  have hTenPowTenLeT : (10 : ℝ) ^ 10 ≤ sc.T := by
    have : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    norm_num at this ⊢; linarith
  have hϖ : (twoFifths h : ℝ) = 2 / 5 * h := by
    rw [twoFifths, Real.coe_toNNReal _ (by positivity)]
  have hOneLeVarpi : (1 : ℝ≥0) ≤ twoFifths h := by
    rw [← NNReal.coe_le_coe, hϖ]; push_cast; linarith
  have hOneLeVarpiReal : (1 : ℝ) ≤ twoFifths h := by exact_mod_cast hOneLeVarpi
  have hVarpiPos : (0 : ℝ) < twoFifths h := by linarith
  have hVarpiLeH : (twoFifths h : ℝ) ≤ h := by rw [hϖ]; linarith
  have hInvVarpiLeThreeInvT : 1 / (twoFifths h : ℝ) ≤ 3 * sc.T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hVarpiPos hTPos, hϖ]; linarith
  have hInvVarpiLeOne : 1 / (twoFifths h : ℝ) ≤ 1 := by rw [div_le_one hVarpiPos]; exact hOneLeVarpiReal
  have hTLeThreeVarpi : sc.T ≤ 3 * (twoFifths h : ℝ) := by rw [hϖ]; linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have hMLeTheta : (m : ℝ) ≤ Θ := hS.hmLeTheta2
  have hKappaCastLeTheta : (κ : ℝ) ≤ Θ := hS.hKappaLeTheta
  have hOneLeKappa : 1 ≤ κ := by
    have hε := hS.ε_pos
    have hOneLeInvEpsilon : 1 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith [hS.epsBound]
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ hOneLeInvEpsilon
    have h2 : (1 : ℝ) ≤ κ := by rw [hS.hKeyEq]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hOneLeKappaReal : (1 : ℝ) ≤ κ := by exact_mod_cast hOneLeKappa
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hLogNLeTheta : Real.log N ≤ Θ := hS.hNLeTwoTheta
  have hLogNNonneg : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hOneLeKappaMulM : (1 : ℝ) ≤ κ * m := one_le_mul_of_one_le_of_one_le hOneLeKappaReal hm1
  have hLogKappaMulMNonneg : 0 ≤ Real.log (κ * m) := Real.log_nonneg hOneLeKappaMulM
  have hLogKappaMulMLeThetaSq : Real.log (κ * m) ≤ Θ ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < κ * m)
    have h2 : (κ : ℝ) * m ≤ Θ * Θ := mul_le_mul hKappaCastLeTheta hMLeTheta (by linarith) (by linarith)
    have e : Θ ^ 2 = Θ * Θ := sq Θ
    linarith
  have hLevelEstimate2 := BudgetInequalities.count_log_le_theta_cube_sq hΘ hn3 hAddTwoLeTheta hm1 hMLeTheta hOneLeKappaReal hKappaCastLeTheta hLogNNonneg hLogNLeTheta hLogKappaMulMNonneg hLogKappaMulMLeThetaSq
  have hSigmaRadicandTermNonneg : 0 ≤ (κ : ℝ) * (m + 1) * (Real.log N + (cSize + 2) * m + (cSize + 2) * Real.log (κ * m)) := by
    have a1 := mul_nonneg (by positivity : (0 : ℝ) ≤ (cSize : ℝ) + 2) hLogKappaMulMNonneg
    have a2 := mul_nonneg (by positivity : (0 : ℝ) ≤ (cSize : ℝ) + 2) (by positivity : (0 : ℝ) ≤ (m : ℝ))
    exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨σ, hSigmaDef⟩ : ∃ σ : ℝ, σ = Real.sqrt
      ((κ : ℝ) * (m + 1) * (Real.log N + (cSize + 2) * m + (cSize + 2) * Real.log (κ * m)) + 1) := ⟨_, rfl⟩
  have hSigmaSq : σ ^ 2 =
      (κ : ℝ) * (m + 1) * (Real.log N + (cSize + 2) * m + (cSize + 2) * Real.log (κ * m)) + 1 := by
    rw [hSigmaDef]; exact Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by
    rw [hSigmaDef]; simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤
      (κ : ℝ) * (m + 1) * (Real.log N + (cSize + 2) * m + (cSize + 2) * Real.log (κ * m)) + 1)
  have hSigmaLeThetaCube : σ ≤ Θ ^ 3 := by
    rw [hSigmaDef]
    calc _ ≤ Real.sqrt ((Θ ^ 3) ^ 2) := Real.sqrt_le_sqrt hLevelEstimate2
      _ = Θ ^ 3 := Real.sqrt_sq (by positivity)
  have hSigmaLeT : σ ≤ sc.T := hSigmaLeThetaCube.trans hThetaCubeLeT
  have hSigmaLeTSq : σ ≤ sc.T ^ 2 := hSigmaLeT.trans (le_self_pow₀ hOneLeT (by norm_num))
  have hcard : Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ σ ^ 2 := by
    rw [hSigmaSq]
    have := CardinalityLog.log_card_weighted_simplex_le cSize 𝓔 N hS.m_pos hOneLeKappa hBoundedInjective
    linarith
  have hLogSigmaDivInvTNonneg : 0 ≤ Real.log (σ / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 hOneLeT)
  have hLogSigmaDivInvTLe : Real.log (σ / sc.T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have h1 : Real.log (σ * sc.T) ≤ Real.log (sc.T * sc.T) :=
      Real.log_le_log (mul_pos (by linarith) hTPos) (mul_le_mul_of_nonneg_right hSigmaLeT hTPos.le)
    have h2 : Real.log (sc.T * sc.T) = Real.log sc.T + Real.log sc.T := Real.log_mul hTPos.ne' hTPos.ne'
    linarith
  have hApproxRegime : ApproxRegime ((h * sc.T) ^ 9) (sc.T ^ 2) sc.T⁻¹ :=
    BudgetInequalities.width_params_exist hTenPowTenLeT hTLeH ⟨sc.ω, (pow_le_pow_right₀ hOneLeHT (by omega)).trans hS.scale9.lambdaLe⟩
  have hCoeffLeThetaMulTwoTheta : firstConstant * ((m : ℝ) + 1) ≤ Θ * (2 * Θ) := mul_le_mul hSquareSiteLeTheta (by linarith) (by positivity) (by linarith)
  have hCoeffNonneg : 0 ≤ firstConstant * ((m : ℝ) + 1) := mul_nonneg (by linarith) (by positivity)
  have hCoeffLeTwoThetaSq : firstConstant * ((m : ℝ) + 1) ≤ 2 * Θ ^ 2 := by linarith [show Θ * (2 * Θ) = 2 * Θ ^ 2 by ring]
  obtain ⟨sigmaLogTerm, hSigmaLogTermDef⟩ : ∃ sigmaLogTerm : ℝ, sigmaLogTerm = firstConstant * (m + 1) * σ * (1 + Real.log (σ / sc.T⁻¹)) := ⟨_, rfl⟩
  obtain ⟨powerLogTerm, hDzDef⟩ : ∃ powerLogTerm : ℝ, powerLogTerm = firstConstant * (m + 1) * (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) := ⟨_, rfl⟩
  obtain ⟨invTTerm, hCoreSidesDef⟩ : ∃ invTTerm : ℝ, invTTerm = firstConstant * (m + 1) * sc.T⁻¹ := ⟨_, rfl⟩
  have hSigmaLogTermNonneg : 0 ≤ sigmaLogTerm := by
    rw [hSigmaLogTermDef]; exact mul_nonneg (mul_nonneg hCoeffNonneg (by linarith)) (by linarith)
  have hSigmaLogTermLeThetaPow : sigmaLogTerm ≤ Θ ^ 7 := by
    rw [hSigmaLogTermDef]; exact BudgetInequalities.product_le_theta_seven hΘ hCoeffNonneg hCoeffLeTwoThetaSq (by linarith) hSigmaLeThetaCube hLogSigmaDivInvTNonneg hLogSigmaDivInvTLe
  have hLogHTPowNine : Real.log ((h * sc.T) ^ 9) = 9 * Real.log (h * sc.T) := by
    rw [Real.log_pow]; push_cast; ring
  have hLogHTPowNineNonneg : 0 ≤ Real.log ((h * sc.T) ^ 9) := by rw [hLogHTPowNine]; linarith
  have hNineLogHTLeT : 9 * Real.log (h * sc.T) ≤ sc.T := by
    have : 9 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
  have hPowMulLogLeTPow : (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) ≤ sc.T ^ 13 := by
    rw [hLogHTPowNine]
    have e : (sc.T ^ 2) ^ 6 = sc.T ^ 12 := by ring
    rw [e]
    calc sc.T ^ 12 * (9 * Real.log (h * sc.T)) ≤ sc.T ^ 12 * sc.T :=
          mul_le_mul_of_nonneg_left hNineLogHTLeT (by positivity)
      _ = sc.T ^ 13 := by ring
  have hPowMulLogNonneg : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) := mul_nonneg (by positivity) hLogHTPowNineNonneg
  have hSiteMulSuccLeT : firstConstant * ((m : ℝ) + 1) ≤ sc.T := by
    have : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
      have a : 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show Θ * Θ ^ 2 = Θ ^ 3 by ring]
    linarith
  have hPowerLogTermNonneg : 0 ≤ powerLogTerm := by
    rw [hDzDef, mul_assoc]; exact mul_nonneg hCoeffNonneg hPowMulLogNonneg
  have hDz : powerLogTerm ≤ sc.T ^ 14 := by
    rw [hDzDef]
    calc firstConstant * (m + 1) * (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)
        = (firstConstant * (m + 1)) * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) := by ring
      _ ≤ sc.T * sc.T ^ 13 := mul_le_mul hSiteMulSuccLeT hPowMulLogLeTPow hPowMulLogNonneg (by positivity)
      _ = sc.T ^ 14 := by ring
  have hInvTPos : 0 < sc.T⁻¹ := inv_pos.mpr hTPos
  have hTInvLeOne : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeT
  have hInvTTermNonneg : 0 ≤ invTTerm := by rw [hCoreSidesDef]; exact mul_nonneg hCoeffNonneg hInvTPos.le
  have hCoreSidesLeOne : invTTerm ≤ 1 := by
    rw [hCoreSidesDef]
    calc firstConstant * (m + 1) * sc.T⁻¹ ≤ sc.T * sc.T⁻¹ := mul_le_mul_of_nonneg_right hSiteMulSuccLeT hInvTPos.le
      _ = 1 := mul_inv_cancel₀ hTPos.ne'
  have hTenHTPowLeDiv : 10 * (h * sc.T ^ 16) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := BudgetInequalities.ten_h_T16_le hTenPowTenLeT hTLeH
  have hTPowLeTenHTPow : sc.T ^ 14 ≤ 10 * (h * sc.T ^ 16) :=
    (pow_le_pow_right₀ hOneLeT (by norm_num : 14 ≤ 16)).trans
      ((le_mul_of_one_le_left (by positivity) hOneLeH).trans
        (le_mul_of_one_le_left (mul_nonneg hhPos.le (by positivity)) (by norm_num)))
  have hfl : ∀ v : ProjectiveLineShells.IntegralProjectivePoint, HasUniformPathApproximation (filterFamily (w := w) m v (gridLiftInt 𝓔 N)) sigmaLogTerm powerLogTerm invTTerm ∧
      familyNorm (filterFamily (w := w) m v (gridLiftInt 𝓔 N)) ≤ m * σ := by
    intro v
    rw [hSigmaLogTermDef, hDzDef, hCoreSidesDef]
    refine hf w hApproxRegime v (gridLiftInt 𝓔 N) σ hσ1 hSigmaLeTSq hcard ?_ ?_
    · rw [← hSigmaLogTermDef]; exact hSigmaLogTermLeThetaPow.trans ((hThetaPowLeT 7 (by omega)).trans (le_self_pow₀ hOneLeT (by norm_num)))
    · rw [← hDzDef]; exact hDz.trans (hTPowLeTenHTPow.trans hTenHTPowLeDiv)
  have hVarpiMulThetaPowLeR : (twoFifths h : ℝ) * Θ ^ (⌈firstConstant⌉₊ + 18 * ⌈secondConstant⌉₊ + cSize + 20) ≤ R := hS.radiusLower
  have hThetaEightLePow : Θ ^ 8 ≤ Θ ^ (⌈firstConstant⌉₊ + 18 * ⌈secondConstant⌉₊ + cSize + 20) := pow_le_pow_right₀ hOneLeTheta (by omega)
  have hThetaEighthLeT : Θ ^ 8 ≤ sc.T := hThetaPowLeT 8 (by omega)
  have hR1 : (1 : ℝ) ≤ R := by
    have a : (1 : ℝ) ≤ Θ ^ (⌈firstConstant⌉₊ + 18 * ⌈secondConstant⌉₊ + cSize + 20) := one_le_pow₀ hOneLeTheta
    exact (one_le_mul_of_one_le_of_one_le hOneLeVarpiReal a).trans hVarpiMulThetaPowLeR
  have hThetaKeyPowLeT : Θ ^ rankConstant ≤ sc.T := hThetaPowLeT rankConstant (by omega)
  have hRDivVarpiLeThetaPow : (R : ℝ) / twoFifths h ≤ Θ ^ rankConstant := by
    rw [div_le_iff₀ hVarpiPos]; linarith
  have hRLeHT : (R : ℝ) ≤ h * sc.T :=
    hR.trans (mul_le_mul hVarpiLeH hThetaKeyPowLeT (by positivity) (by linarith))
  have hLogSixRNonneg : 0 ≤ Real.log (6 * R) := Real.log_nonneg (by linarith)
  have hLogSixRLe : Real.log (6 * R) ≤ 5 + Θ := by
    have h1 : Real.log (6 * R) ≤ Real.log (6 * (h * sc.T)) := Real.log_le_log (by linarith) (by linarith)
    have e : Real.log (6 * (h * sc.T)) = Real.log 6 + Real.log (h * sc.T) :=
      Real.log_mul (by norm_num) (mul_pos hhPos hTPos).ne'
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have hRLogDivVarpiLeTSq : (R : ℝ) * Real.log (6 * R) / twoFifths h ≤ sc.T ^ 2 := by
    have e : (R : ℝ) * Real.log (6 * R) / twoFifths h = (R / twoFifths h) * Real.log (6 * R) := by ring
    rw [e, sq]
    exact mul_le_mul (hRDivVarpiLeThetaPow.trans hThetaKeyPowLeT) (by linarith) hLogSixRNonneg (by linarith)
  have hMSigmaNonneg : (0 : ℝ) ≤ m * σ := by positivity
  have hOneLeMSigma : (1 : ℝ) ≤ m * σ := one_le_mul_of_one_le_of_one_le hm1 hσ1
  have hMSigmaSumSqLe : ((m : ℝ) * σ + invTTerm + 1) ^ 2 ≤ 9 * ((m : ℝ) * σ) ^ 2 := BudgetInequalities.sq_add_le_nine_sq hOneLeMSigma hInvTTermNonneg hCoreSidesLeOne
  have hMSigmaSqLe : ((m : ℝ) * σ) ^ 2 ≤ sc.T ^ 14 := by
    have a : (m : ℝ) * σ ≤ Θ * Θ ^ 3 := mul_le_mul hMLeTheta hSigmaLeThetaCube (by linarith) (by linarith)
    have b : ((m : ℝ) * σ) ^ 2 ≤ (Θ * Θ ^ 3) ^ 2 := pow_le_pow_left₀ hMSigmaNonneg a 2
    have e : (Θ * Θ ^ 3) ^ 2 = Θ ^ 8 := by ring
    have c : sc.T ≤ sc.T ^ 14 := le_self_pow₀ hOneLeT (by norm_num)
    linarith
  have hsum : ∑ i : Fin 3, (nodeWeight (nodeChoices i) : ℝ) * (fun _ : ProjectiveLineShells.IntegralProjectivePoint => powerLogTerm) (nodeChoices i) = 10 * powerLogTerm := by
    simp [Fin.sum_univ_three, nodeChoices, nodeWeight]; ring
  have hParamLeT : secondConstant ≤ sc.T := by linarith
  have hc1 : (twoFifths h : ℝ) * (4 * sigmaLogTerm + 4 * invTTerm + 2) + 4 ≤ R :=
    BudgetInequalities.scaled_budget_le_radius hOneLeVarpiReal hSigmaLogTermNonneg hSigmaLogTermLeThetaPow hInvTTermNonneg hCoreSidesLeOne hΘ hThetaEightLePow hVarpiMulThetaPowLeR
  have hRDivVarpiSumLeTSq : (R : ℝ) / twoFifths h + 4 * sigmaLogTerm + 4 * invTTerm + 10 ≤ sc.T ^ 2 :=
    BudgetInequalities.sum_le_T_sq hT (hRDivVarpiLeThetaPow.trans hThetaKeyPowLeT) hSigmaLogTermLeThetaPow hCoreSidesLeOne hThetaEighthLeT hΘ
  have hV : (twoFifths h : ℝ) * ((m : ℝ) * σ + invTTerm + 1) ^ 2 ≤ 9 * (h * sc.T ^ 14) := by
    have a : ((m : ℝ) * σ + invTTerm + 1) ^ 2 ≤ 9 * sc.T ^ 14 := by linarith
    have b := mul_le_mul hVarpiLeH a (by positivity) hhPos.le
    linarith [show h * (9 * sc.T ^ 14) = 9 * (h * sc.T ^ 14) by ring]
  have hc3 : secondConstant * (∑ i : Fin 3, (nodeWeight (nodeChoices i) : ℝ) * (fun _ : ProjectiveLineShells.IntegralProjectivePoint => powerLogTerm) (nodeChoices i) +
      twoFifths h * ((m : ℝ) * σ + invTTerm + 1) ^ 2 + R * Real.log (6 * R) / twoFifths h +
      (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := by
    rw [hsum]
    refine BudgetInequalities.weighted_sum_le_S (by linarith) hParamLeT hDz hV hRLogDivVarpiLeTSq hPowMulLogLeTPow hT hOneLeH ?_ hTenHTPowLeDiv
    have a : 0 ≤ (twoFifths h : ℝ) * ((m : ℝ) * σ + invTTerm + 1) ^ 2 := by positivity
    have b : 0 ≤ (R : ℝ) * Real.log (6 * R) / twoFifths h :=
      div_nonneg (mul_nonneg (by positivity) hLogSixRNonneg) hVarpiPos.le
    linarith
  have hAppliedEstimate := (hu w hApproxRegime (twoFifths h) hOneLeVarpi R (fun v => filterFamily (w := w) m v (gridLiftInt 𝓔 N)) (fun _ => powerLogTerm)
    hSigmaLogTermNonneg hInvTTermNonneg hMSigmaNonneg (fun _ => hPowerLogTermNonneg) (fun i => (hfl _).1) (fun i => (hfl _).2) hc1 hRDivVarpiSumLeTSq hc3).1
  have hInvSumLeThree : invTTerm + sc.T⁻¹ + 1 / (twoFifths h : ℝ) ≤ 3 := by linarith
  have hInvSumNonneg : 0 ≤ invTTerm + sc.T⁻¹ + 1 / (twoFifths h : ℝ) := by
    have : 0 ≤ 1 / (twoFifths h : ℝ) := by positivity
    linarith
  have hFiveMulMCast : (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) = 5 * m := by push_cast; ring
  have hSigmaLogBound : 20 * (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) * σ * (1 + Real.log (σ / sc.T⁻¹)) ≤ Θ ^ 7 := by
    rw [hFiveMulMCast]
    have a : 20 * (5 * (m : ℝ)) ≤ 2 * Θ ^ 2 := by
      have b : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ (by linarith)
      nlinarith only [b, hMLeTheta, show Θ ^ 2 = Θ * Θ from sq Θ, hΘ]
    exact BudgetInequalities.product_le_theta_seven hΘ (by positivity) a (by linarith) hSigmaLeThetaCube hLogSigmaDivInvTNonneg hLogSigmaDivInvTLe
  have hWeightedErrorLeTheta : secondConstant * (invTTerm + sc.T⁻¹ + 1 / (twoFifths h : ℝ)) ≤ 3 * Θ := by
    have a := mul_le_mul_of_nonneg_left hInvSumLeThree (by linarith : (0 : ℝ) ≤ secondConstant)
    linarith
  have hFiveMulMLeTSq : (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ sc.T ^ 2 := by
    rw [hFiveMulMCast]
    have a : (5 : ℝ) * m ≤ sc.T := by
      have b : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ hThetaPos.le
      linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
    exact a.trans (le_self_pow₀ hOneLeT (by norm_num))
  have hTenMulTLeTSq : 10 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hTPos.le
  have hWeightedInvSumLeTSq : 3 * ((R : ℝ) / twoFifths h) + secondConstant * (invTTerm + sc.T⁻¹ + 1 / (twoFifths h : ℝ)) ≤ sc.T ^ 2 := by
    linarith
  have hWeightedInvSumBound : 3 * ((R : ℝ) / twoFifths h) + secondConstant * (invTTerm + sc.T⁻¹ + 1 / (twoFifths h : ℝ)) +
      20 * (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) * σ * (1 + Real.log (σ / sc.T⁻¹)) + 1 ≤ sc.T ^ 2 := by
    have a : Θ ^ 7 ≤ sc.T := hThetaPowLeT 7 (by omega)
    linarith
  have hWeightedNodeSumNonneg : 0 ≤ ∑ i : Fin 3, (nodeWeight (nodeChoices i) : ℝ) * (fun _ : ProjectiveLineShells.IntegralProjectivePoint => powerLogTerm) (nodeChoices i) := by
    rw [hsum]; linarith
  have hWeightedNodeSumBound : ∑ i : Fin 3, (nodeWeight (nodeChoices i) : ℝ) * (fun _ : ProjectiveLineShells.IntegralProjectivePoint => powerLogTerm) (nodeChoices i) +
      secondConstant * (twoFifths h * ((m : ℝ) * σ + invTTerm + 1) ^ 2 + R * Real.log (6 * R) / twoFifths h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := by
    have a : ∑ i : Fin 3, (nodeWeight (nodeChoices i) : ℝ) * (fun _ : ProjectiveLineShells.IntegralProjectivePoint => powerLogTerm) (nodeChoices i) ≤
        secondConstant * ∑ i : Fin 3, (nodeWeight (nodeChoices i) : ℝ) * (fun _ : ProjectiveLineShells.IntegralProjectivePoint => powerLogTerm) (nodeChoices i) :=
      le_mul_of_one_le_left hWeightedNodeSumNonneg hWitnessSpec5
    have e : secondConstant * (∑ i : Fin 3, (nodeWeight (nodeChoices i) : ℝ) * (fun _ : ProjectiveLineShells.IntegralProjectivePoint => powerLogTerm) (nodeChoices i) +
        twoFifths h * ((m : ℝ) * σ + invTTerm + 1) ^ 2 + R * Real.log (6 * R) / twoFifths h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) =
        secondConstant * ∑ i : Fin 3, (nodeWeight (nodeChoices i) : ℝ) * (fun _ : ProjectiveLineShells.IntegralProjectivePoint => powerLogTerm) (nodeChoices i) +
        secondConstant * (twoFifths h * ((m : ℝ) * σ + invTTerm + 1) ^ 2 + R * Real.log (6 * R) / twoFifths h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) := by ring
    linarith
  have hNodeEstimate := TransferCertificate.pathApprox_smoothing hApproxRegime ((5 : ℝ≥0) * (m : ℝ≥0)) hFiveMulMLeTSq hσ1 hSigmaLeTSq hcard hWeightedInvSumLeTSq hWeightedInvSumBound hWeightedNodeSumBound hAppliedEstimate
  unfold truncatedSimplexFamily simplexFamily
  refine TransferCertificate.pathApprox_mono hNodeEstimate ?_ ?_ ?_
  ·
    have hThetaPowMulEighthLe : Θ ^ rankConstant * Θ ^ 8 ≤ Θ ^ (rankConstant + (⌈firstConstant⌉₊ + 18 * ⌈secondConstant⌉₊ + cSize + 20)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hOneLeTheta (by omega)
    exact (BudgetInequalities.sum_le_mul_theta_pow_eight hΘ (one_le_pow₀ hOneLeTheta) hRDivVarpiLeThetaPow hWeightedErrorLeTheta hSigmaLogBound).trans hThetaPowMulEighthLe
  ·
    obtain ⟨K, hKDef⟩ : ∃ K : ℝ, K = (⌈firstConstant⌉₊ : ℝ) + 18 * (⌈secondConstant⌉₊ : ℝ) + cSize + 20 := ⟨_, rfl⟩
    rw [hExponentCast, ← hKDef]
    have hEighteenMulLeK : 18 * secondConstant ≤ K := by rw [hKDef]; linarith only [hParamBound6, hn1, hn3]
    have hIndexAddTwoLeK : (cSize : ℝ) + 2 ≤ K := by rw [hKDef]; linarith only [hn1, hn2]
    have hTwentyLeK : (20 : ℝ) ≤ K := by rw [hKDef]; linarith only [hn1, hn2, hn3]
    have hLogSumEstimate2 : Real.log N + (cSize + 2) * m + (cSize + 2) * Real.log (κ * m) ≤
        Real.log N + K * m + K * Real.log (κ * m) := by
      have h1 : ((cSize : ℝ) + 2) * m ≤ K * m := mul_le_mul_of_nonneg_right hIndexAddTwoLeK (by positivity)
      have h2 : ((cSize : ℝ) + 2) * Real.log (κ * m) ≤ K * Real.log (κ * m) :=
        mul_le_mul_of_nonneg_right hIndexAddTwoLeK hLogKappaMulMNonneg
      linarith
    have hOneLeLogSum : (1 : ℝ) ≤ Real.log N + K * m + K * Real.log (κ * m) := by
      have h1 : (20 : ℝ) * 1 ≤ K * m := mul_le_mul hTwentyLeK hm1 (by norm_num) (by linarith)
      have h2 : 0 ≤ K * Real.log (κ * m) := mul_nonneg (by linarith) hLogKappaMulMNonneg
      linarith
    have hOneLeScaledLogSum : (1 : ℝ) ≤ κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeKappaReal (by linarith)) hOneLeLogSum
    have hSigmaRadicandLe : (κ : ℝ) * (m + 1) * (Real.log N + (cSize + 2) * m + (cSize + 2) * Real.log (κ * m)) + 1 ≤
        2 * (κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m))) := by
      have := mul_le_mul_of_nonneg_left hLogSumEstimate2 (by positivity : (0 : ℝ) ≤ κ * (m + 1))
      linarith
    obtain ⟨scaledLogSum, hScaledLogSumDef⟩ : ∃ scaledLogSum : ℝ, scaledLogSum = κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m)) := ⟨_, rfl⟩
    rw [← hScaledLogSumDef] at hSigmaRadicandLe hOneLeScaledLogSum ⊢
    have hScaledLogSumNonneg : 0 ≤ scaledLogSum := by linarith
    have hsq : ((m : ℝ) * σ + invTTerm + 1) ^ 2 ≤ 18 * ((m : ℝ) ^ 2 * scaledLogSum) := by
      have a : ((m : ℝ) * σ) ^ 2 = (m : ℝ) ^ 2 * σ ^ 2 := by ring
      have b := mul_le_mul_of_nonneg_left hSigmaRadicandLe (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
      rw [← hSigmaSq] at b
      linarith
    have hP : secondConstant * ((twoFifths h : ℝ) * ((m : ℝ) * σ + invTTerm + 1) ^ 2) ≤ K * twoFifths h * m ^ 2 * scaledLogSum := by
      have h0 : (0 : ℝ) ≤ twoFifths h * ((m : ℝ) ^ 2 * scaledLogSum) := by positivity
      have h1 : secondConstant * ((twoFifths h : ℝ) * ((m : ℝ) * σ + invTTerm + 1) ^ 2) ≤
          secondConstant * ((twoFifths h : ℝ) * (18 * ((m : ℝ) ^ 2 * scaledLogSum))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hVarpiPos.le) (by linarith)
      have h2 : 18 * secondConstant * ((twoFifths h : ℝ) * ((m : ℝ) ^ 2 * scaledLogSum)) ≤ K * ((twoFifths h : ℝ) * ((m : ℝ) ^ 2 * scaledLogSum)) :=
        mul_le_mul_of_nonneg_right hEighteenMulLeK h0
      have e1 : secondConstant * ((twoFifths h : ℝ) * (18 * ((m : ℝ) ^ 2 * scaledLogSum))) = 18 * secondConstant * ((twoFifths h : ℝ) * ((m : ℝ) ^ 2 * scaledLogSum)) := by
        ring
      have e2 : K * ((twoFifths h : ℝ) * ((m : ℝ) ^ 2 * scaledLogSum)) = K * twoFifths h * m ^ 2 * scaledLogSum := by ring
      linarith
    have hParamLeTheta : secondConstant ≤ Θ := by linarith
    have hX1 : secondConstant * ((R : ℝ) * Real.log (6 * R) / twoFifths h) ≤ Θ * sc.T ^ 2 :=
      mul_le_mul hParamLeTheta hRLogDivVarpiLeTSq (div_nonneg (mul_nonneg (by positivity) hLogSixRNonneg) hVarpiPos.le) (by linarith)
    have hX2 : secondConstant * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ Θ * sc.T ^ 13 :=
      mul_le_mul hParamLeTheta hPowMulLogLeTPow hPowMulLogNonneg (by linarith)
    rw [hsum]
    exact BudgetInequalities.sum_of_errors_le_add_of_pow_bounds hDz hP hX1 hX2 hPowMulLogLeTPow hThetaLeT hT (hTPowLeMaxPow 15 (by omega))
  ·
    rw [hCoreSidesDef, hFiveMulMCast]
    exact BudgetInequalities.weighted_inv_error_le_neg_rpow hΘ hTPos (by rw [← pow_mul]; exact hThetaPowLeT 200 (by omega)) (by linarith)
      (by linarith) hMLeTheta hCoeffNonneg hCoeffLeThetaMulTwoTheta hVarpiPos hTLeThreeVarpi

end ZetaTheory.Base
