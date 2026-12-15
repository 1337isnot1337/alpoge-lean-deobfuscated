/- Reading edition
Uses an assumed gap between height and logarithmic radical to establish nonvanishing and
explicit norm height bounds for selected variables in the integral assignment.
-/

import P.ExplicitBounds.I.IntegralRelationsFromFactorizations
import P.ExplicitBounds.L.LogHouseAndAbsoluteNormArithmetic
import P.ExplicitBounds.A.ArithmeticEncodingAndHeightEstimates

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open _root_.NumberField Module
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

private theorem integerLogHeight_le_of_log_abs_le {n : ℤ} (hn : n ≠ 0) {B : ℝ} (h : Real.log |(n : ℝ)| ≤ B) :
    ArithmeticCore.integerLogHeight n ≤ B :=
  (integerLogHeight_eq_log_abs n hn).trans_le h

private theorem integerLogHeight_five_mul_le (a b c e f : ℤ) :
    ArithmeticCore.integerLogHeight (a * b * c * e * f) ≤ ArithmeticCore.integerLogHeight a + ArithmeticCore.integerLogHeight b + ArithmeticCore.integerLogHeight c + ArithmeticCore.integerLogHeight e + ArithmeticCore.integerLogHeight f := by
  linarith [integerLogHeight_mul_le (a * b * c * e) f, integerLogHeight_mul_le (a * b * c) e, integerLogHeight_mul_le (a * b)
      c,
    integerLogHeight_mul_le a b]

private theorem reduced_factor_product_ne_zero {F : Type} [Field F] [NumberField F] {r : ℕ}
    {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) : ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  simp only [ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff',
    not_exists, not_and_or, not_not] at h ⊢
  exact fun j => (h j).imp id fun hj => by omega

theorem assignment_norm_bounds_of_height_gap {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (δ : ℝ)
    (X : F) (R : IntegralRelationData F r) (hR : R.AdmissibleBounds X)
    (hGapLe : δ * StatementData.ht X - (7 * finrank ℚ F + 5) ≤ StatementData.ht X - StatementData.logarithmicRadical2 X)
    (hPowLe : (heightThreshold3 (finrank ℚ F) r : ℝ) * ArithmeticCore.HeightElimination.lD2 F ≤ StatementData.ht X) :
    relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.c ≠ 0 ∧ relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.m ≠ 0 ∧
      finrank ℚ F * (StatementData.ht X - heightThreshold3 (finrank ℚ F) r * ArithmeticCore.HeightElimination.lD2 F) ≤
        ArithmeticCore.integerLogHeight (Algebra.norm ℤ (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.c)) ∧
      finrank ℚ F * (ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.prodA) + ArithmeticCore.HeightElimination.logHouse (relationAssignment R
          ArithmeticCore.HeightElimination.AuxVar2.prodB) + StatementData.ht X * (δ - 6 / r) -
          heightThreshold3 (finrank ℚ F) r * ArithmeticCore.HeightElimination.lD2 F) ≤ ArithmeticCore.integerLogHeight (Algebra.norm ℤ (relationAssignment R
              ArithmeticCore.HeightElimination.AuxVar2.energy)) ∧
      ArithmeticCore.integerLogHeight (Algebra.norm ℤ (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.energy)) ≤ 10 * finrank ℚ F * StatementData.ht
          X := by
  obtain ⟨hna, hnb, hnc, hsa, hsb, hsc⟩ := R.hn
  have hL : 1 ≤ ArithmeticCore.HeightElimination.lD2 F := one_le_lD F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hTwoMulInvLeOne : 2 * (r : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hr'
  have hInvRNonneg : 0 ≤ (r : ℝ)⁻¹ := by positivity
  have hRLeFourth : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have hRankSuccLeCube : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hE : (bezoutConstant (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp [bezoutConstant]
  have hC : (heightThreshold3 (finrank ℚ F) r : ℝ) =
      100 * ((bezoutConstant (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp [heightThreshold3]
  have hRankLDProductLe : (r : ℝ) * (finrank ℚ F * ArithmeticCore.HeightElimination.lD2 F) ≤ (r : ℝ) ^ 4 * (finrank ℚ F *
      ArithmeticCore.HeightElimination.lD2 F) :=
    mul_le_mul_of_nonneg_right hRLeFourth (by positivity)
  have hPowLeMulLD : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * ArithmeticCore.HeightElimination.lD2 F := le_mul_of_one_le_right
      (by positivity) hL
  have hRankLeRankMulLD : (finrank ℚ F : ℝ) ≤ finrank ℚ F * ArithmeticCore.HeightElimination.lD2 F := le_mul_of_one_le_right
      (by positivity) hL
  have hRankMulNonneg : 0 ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * ArithmeticCore.HeightElimination.lD2 F) := by positivity
  have hRMulLDLe : (r : ℝ) * ArithmeticCore.HeightElimination.lD2 F ≤ (r : ℝ) ^ 4 * ArithmeticCore.HeightElimination.lD2 F :=
      mul_le_mul_of_nonneg_right hRLeFourth (by positivity)
  have hHeightParamBound : 100 * ((finrank ℚ F : ℝ) + 1) * ArithmeticCore.HeightElimination.lD2 F ≤ bezoutConstant (finrank ℚ F) *
      ArithmeticCore.HeightElimination.lD2 F :=
    mul_le_mul_of_nonneg_right (by rw [hE]; linarith) (by linarith)
  have hThresholdMulLDEq : (heightThreshold3 (finrank ℚ F) r : ℝ) * ArithmeticCore.HeightElimination.lD2 F = 100 * (bezoutConstant (finrank ℚ
      F) * ArithmeticCore.HeightElimination.lD2 F) +
      100 * (finrank ℚ F * ((r : ℝ) ^ 4 * ArithmeticCore.HeightElimination.lD2 F)) + 100 * ((r : ℝ) ^ 4 *
          ArithmeticCore.HeightElimination.lD2 F) := by
    rw [hC]; ring
  have hM₁ : R.commonMultiplier ≠ 0 := by
    simp only [IntegralRelationData.commonMultiplier]; positivity
  have hμ : (R.scale_transfer_props : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero hsc hM₁)
  have hMuMulMNeZero : (R.scale_transfer_props : 𝓞 F) * R.commonMultiplier ≠ 0 := mul_ne_zero hμ (Int.cast_ne_zero.mpr hM₁)
  have zc : relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.c = (R.scale_transfer_props : 𝓞 F) * R.commonMultiplier * R.c := rfl
  have hAssignmentZeta : relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.prodA =
      ((R.scale_transfer_props * R.hbStep ^ r * R.hAtom * R.nb * R.hNormHeight2 : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have hFactorEq2 : (R.hAtom : 𝓞 F) * R.a = R.factorProductA * R.a₂ := R.hFactorEq2
    change (R.scale_transfer_props : 𝓞 F) * R.factorProductA * R.scaledCofactorA = _
    simp only [IntegralRelationData.scaledCofactorA]; push_cast
    linear_combination (-((R.scale_transfer_props : 𝓞 F) * R.ζ ^ r * (R.hbStep : 𝓞 F) ^ r * R.nb * R.hNormHeight2)) * hFactorEq2
  have hAssignmentXi : relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.prodB =
      ((R.scale_transfer_props * R.haStep ^ r * R.hAtom * R.nb * R.hNormHeight2 : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have hIdentity5 : (R.nb : 𝓞 F) * (R.c - R.a) = R.factorProductB * R.b₂ := R.hIdentity5
    change (R.scale_transfer_props : 𝓞 F) * R.factorProductB * R.scaledCofactorB = _
    simp only [IntegralRelationData.scaledCofactorB]; push_cast
    linear_combination (-((R.scale_transfer_props : 𝓞 F) * R.ξ ^ r * (R.haStep : 𝓞 F) ^ r * R.hAtom * R.hNormHeight2)) * hIdentity5
  have hMZeroHeight : ArithmeticCore.integerLogHeight R.M₀ ≤ ((finrank ℚ F : ℝ) + bezoutConstant (finrank ℚ F)) * ArithmeticCore.HeightElimination.lD2
      F :=
    integerLogHeight_le_of_log_abs_le hsc (by linarith [hR.logMZeroLe, hR.gcd])
  have hHeightSa := integerLogHeight_le_of_log_abs_le hsa hR.approxA.1
  have lsb := integerLogHeight_le_of_log_abs_le hsb hR.hApprox5.1
  have hHeightNa := integerLogHeight_le_of_log_abs_le hna hR.haStep.1
  have hHeightNb := integerLogHeight_le_of_log_abs_le hnb hR.hbStep.1
  have hHeightNc := integerLogHeight_le_of_log_abs_le hnc hR.sc.1
  have hRMulHeightSa := mul_le_mul_of_nonneg_left hHeightSa (Nat.cast_nonneg r)
  have hRMulHeightSb := mul_le_mul_of_nonneg_left lsb (Nat.cast_nonneg r)
  have hMuHeightLe : ArithmeticCore.integerLogHeight R.scale_transfer_props ≤
      ArithmeticCore.integerLogHeight R.M₀ + ArithmeticCore.integerLogHeight (R.haStep ^ r * R.hbStep ^ r * R.hAtom * R.nb * R.hNormHeight2) :=
    integerLogHeight_mul_le _ _
  have hPowPair := integerLogHeight_five_mul_le (R.haStep ^ r) (R.hbStep ^ r) R.hAtom R.nb R.hNormHeight2
  have hHeightSaPow := integerLogHeight_pow_le R.haStep r
  have hHeightSbPow := integerLogHeight_pow_le R.hbStep r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + bezoutConstant (finrank ℚ F)) * ArithmeticCore.HeightElimination.lD2
      F +
      3 * r * finrank ℚ F * ArithmeticCore.HeightElimination.lD2 F + 6 * (r : ℝ) ^ 4 * finrank ℚ F *
          ArithmeticCore.HeightElimination.lD2 F := ⟨_, rfl⟩
  have hZetaCoeffHeightLe : ArithmeticCore.integerLogHeight (R.scale_transfer_props * R.hbStep ^ r * R.hAtom * R.nb * R.hNormHeight2) ≤ K := by
    have := integerLogHeight_five_mul_le R.scale_transfer_props (R.hbStep ^ r) R.hAtom R.nb R.hNormHeight2
    linarith
  have hXiCoeffHeightLe : ArithmeticCore.integerLogHeight (R.scale_transfer_props * R.haStep ^ r * R.hAtom * R.nb * R.hNormHeight2) ≤ K := by
    have := integerLogHeight_five_mul_le R.scale_transfer_props (R.haStep ^ r) R.hAtom R.nb R.hNormHeight2
    linarith
  have ha₀ : ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.prodA) ≤ K + ArithmeticCore.HeightElimination.logHouse (R.a * R.ζ ^ r) := by
    rw [hAssignmentZeta]; linarith [logHouse_mul_le ((R.scale_transfer_props * R.hbStep ^ r * R.hAtom * R.nb * R.hNormHeight2 : ℤ) : 𝓞 F)
      (R.a * R.ζ ^ r), logHouse_intCast (F := F) (R.scale_transfer_props * R.hbStep ^ r * R.hAtom * R.nb * R.hNormHeight2)]
  have hb₀ : ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.prodB) ≤ K + ArithmeticCore.HeightElimination.logHouse ((R.c - R.a) * R.ξ ^ r) :=
      by
    rw [hAssignmentXi]; linarith [logHouse_mul_le ((R.scale_transfer_props * R.haStep ^ r * R.hAtom * R.nb * R.hNormHeight2 : ℤ) : 𝓞 F)
      ((R.c - R.a) * R.ξ ^ r), logHouse_intCast (F := F) (R.scale_transfer_props * R.haStep ^ r * R.hAtom * R.nb * R.hNormHeight2)]
  have hRankNeZero : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have n746359 : (finrank ℚ F : ℝ) * ArithmeticCore.HeightElimination.logHouse (R.a * R.ζ ^ r) ≤ logNorm2 R.a + finrank ℚ F * (r *
      ArithmeticCore.HeightElimination.lD2 F) := by
    have := mul_le_mul_of_nonneg_left hR.approxA.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ hRankNeZero] at this
  have hXiLogHouseBound : (finrank ℚ F : ℝ) * ArithmeticCore.HeightElimination.logHouse ((R.c - R.a) * R.ξ ^ r) ≤
      logNorm2 (R.c - R.a) + finrank ℚ F * (r * ArithmeticCore.HeightElimination.lD2 F) := by
    have := mul_le_mul_of_nonneg_left hR.hApprox5.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ hRankNeZero] at this
  have ua : logNorm2 R.a ≤ finrank ℚ F * (StatementData.ht X + ArithmeticCore.HeightElimination.lD2 F + (3 * finrank ℚ F +
      1)) :=
    (logAbsNorm_bounds _ hR.ha).2.trans (by gcongr; exact hR.hDistLe6)
  have ub : logNorm2 (R.c - R.a) ≤
      finrank ℚ F * (StatementData.ht X + ArithmeticCore.HeightElimination.lD2 F + (3 * finrank ℚ F + 1) + 1) :=
    (logAbsNorm_bounds _ hR.hb).2.trans (by gcongr; exact hR.scaleK)
  have hHeight5 : logNorm2 R.c ≤ finrank ℚ F * (StatementData.ht X + ArithmeticCore.HeightElimination.lD2 F) :=
    (logAbsNorm_bounds _ R.hc).2.trans (by gcongr; exact hR.quarterMin)
  have hU : R.factorProductA ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.a₂) ?_
    rw [IntegralRelationData.factorProductA, ← R.hFactorEq2]; exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha
  have hV : R.factorProductB ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.b₂) ?_
    rw [IntegralRelationData.factorProductB, ← R.hIdentity5]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb
  have hW : R.factorProductC ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.c₂) ?_
    rw [IntegralRelationData.factorProductC, ← R.hCoeffEq7]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc
  have hga := reduced_factor_product_ne_zero hU
  have hgb := reduced_factor_product_ne_zero hV
  have hWSpec := reduced_factor_product_ne_zero hW
  have hφ : logNorm2 R.reducedFactorProduct = logNorm2 (∏ j, R.ua j ^ (ex r j - 1)) +
      logNorm2 (∏ j, R.ub j ^ (ex r j - 1)) + logNorm2 (∏ j, R.hHeight5 j ^ (ex r j - 1)) := by
    rw [IntegralRelationData.reducedFactorProduct, logAbsNorm_mul _ _ (mul_ne_zero hga hgb) hWSpec,
      logAbsNorm_mul _ _ hga hgb]
  have hψ : relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.energy = R.reducedFactorProduct := rfl
  refine ⟨by rw [zc]; exact mul_ne_zero hMuMulMNeZero R.hc, pow_ne_zero _ hμ, ?_, ?_, ?_⟩
  ·
    have h1 := log_abs_le_integerLogHeight (Algebra.norm ℤ (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.c))
    change logNorm2 _ ≤ _ at h1
    rw [zc, logAbsNorm_mul _ _ hMuMulMNeZero R.hc] at h1
    rw [zc]
    have h2 : 3 * (finrank ℚ F : ℝ) + 1 ≤ heightThreshold3 (finrank ℚ F) r * ArithmeticCore.HeightElimination.lD2 F :=
        by linarith
    linarith [(logAbsNorm_bounds _ hMuMulMNeZero).1, hR.hNormHeight2, mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 := log_abs_le_integerLogHeight (Algebra.norm ℤ (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.energy))
    change logNorm2 _ ≤ _ at h1
    rw [hψ] at h1 ⊢
    have hAEstimate := hR.haStep.2.2
    have hBEstimate := hR.hbStep.2.2
    have hCEstimate := hR.sc.2.2
    rw [div_eq_mul_inv] at hAEstimate hBEstimate hCEstimate ⊢
    generalize (r : ℝ)⁻¹ = t at hAEstimate hBEstimate hCEstimate hTwoMulInvLeOne hInvRNonneg ⊢
    have hRelationSpec := hR.radius2
    have hRCond := hR.hNormHeight2
    have hRankMulParam := mul_le_mul_of_nonneg_left hGapLe (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have hRankMulABound := mul_le_mul_of_nonneg_left ha₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have hRankMulBBound := mul_le_mul_of_nonneg_left hb₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have ta := mul_le_mul_of_nonneg_left ua hInvRNonneg
    have tb := mul_le_mul_of_nonneg_left ub hInvRNonneg
    have hScaledBound := mul_le_mul_of_nonneg_left hHeight5 hInvRNonneg
    obtain ⟨errBound, hErrBoundEq⟩ : ∃ errBound : ℝ, errBound = 2 * K + 2 * r * ArithmeticCore.HeightElimination.lD2 F + 10 * finrank ℚ F +
        6 +
        t * (6 * ArithmeticCore.HeightElimination.lD2 F + 12 * finrank ℚ F + 6) + 3 * ArithmeticCore.HeightElimination.lD2 F := ⟨_, rfl⟩
    have main : (finrank ℚ F : ℝ) * (ArithmeticCore.HeightElimination.logHouse (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.prodA) + ArithmeticCore.HeightElimination.logHouse
        (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.prodB)) +
        finrank ℚ F * (δ * StatementData.ht X) - 6 * t * (finrank ℚ F * StatementData.ht X) -
        finrank ℚ F * errBound ≤ logNorm2 R.reducedFactorProduct := by
      rw [hErrBoundEq]; linarith
    have tX : 0 ≤ (1 - 2 * t) * (6 * ArithmeticCore.HeightElimination.lD2 F + 12 * finrank ℚ F + 6) :=
      mul_nonneg (sub_nonneg.2 hTwoMulInvLeOne) (by positivity)
    have hRankTermLeMulLD : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * ArithmeticCore.HeightElimination.lD2 F :=
      le_mul_of_one_le_right (by positivity) hL
    have hErrLeThresholdMulLD : errBound ≤ heightThreshold3 (finrank ℚ F) r * ArithmeticCore.HeightElimination.lD2 F := by
      rw [hErrBoundEq, hK]; linarith
    linarith [mul_le_mul_of_nonneg_left hErrLeThresholdMulLD (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 : ArithmeticCore.integerLogHeight (Algebra.norm ℤ (relationAssignment R ArithmeticCore.HeightElimination.AuxVar2.energy)) ≤ finrank ℚ F * ArithmeticCore.HeightElimination.logHouse
        R.reducedFactorProduct :=
      integerLogHeight_norm_le _
    have h2 : ArithmeticCore.HeightElimination.logHouse R.reducedFactorProduct ≤ ArithmeticCore.HeightElimination.logHouse (∏ j, R.ua j ^ (ex r j - 1)) +
        ArithmeticCore.HeightElimination.logHouse (∏ j, R.ub j ^ (ex r j - 1)) + ArithmeticCore.HeightElimination.logHouse (∏ j, R.hHeight5 j ^ (ex r j - 1)) := by
      rw [IntegralRelationData.reducedFactorProduct]
      linarith [logHouse_mul_le ((∏ j, R.ua j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.hHeight5 j ^ (ex r j - 1)), logHouse_mul_le (∏ j, R.ua j ^ (ex r j - 1))
        (∏ j, R.ub j ^ (ex r j - 1))]
    have hAReducedExponents := hR.haStep.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have hBReducedExponents := hR.hbStep.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have hCReducedExponents := hR.sc.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have Q : ArithmeticCore.HeightElimination.logHouse R.reducedFactorProduct ≤ 10 * StatementData.ht X := by
      linarith [hR.hDistLe6, hR.scaleK, hR.quarterMin]
    calc _ ≤ finrank ℚ F * ArithmeticCore.HeightElimination.logHouse R.reducedFactorProduct := h1
      _ ≤ finrank ℚ F * (10 * StatementData.ht X) := by gcongr
      _ = _ := by ring

end ArithBounds.NumberFieldReduction2
