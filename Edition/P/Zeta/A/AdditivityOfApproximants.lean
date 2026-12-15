/- Reading edition
Combines approximants and midpoint lifts for the weights a, b, a+b and their averages.
This shows that adding the families for a and b approximates the family for a+b to
level-two accuracy.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.R.RegularGramCrossEnergy
public import P.Zeta.C.CrossEnergyAlgebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem add_approx_sum_of_approximants (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : isAdmissible2 sc) (hAVanish : w.VanishingWeights sc Q a)
    (hVanishingB2 : w.VanishingWeights sc Q b) (sumStepData : w.VanishingWeights sc Q (a + b))
    (hABAux : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • (a + b))) {stepAB : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • (a + b))}
    (hStepAB : CellApproximationBounds stepAB)
    (hSumAAux : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • ((a + b) + a))) {stepAAB : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • ((a + b) + a))}
    (hStepAAB : CellApproximationBounds stepAAB)
    (hSumBAux : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • ((a + b) + b))) {stepABB : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • ((a + b) + b))}
    (hStepABB : CellApproximationBounds stepABB) {baseFamily : CellStableFamily w sc q a} {auxFamily : CellStableFamily w sc q b}
    {sumModel : CellStableFamily w sc q (a + b)} (ha : CellApproximationBounds baseFamily) (hb : CellApproximationBounds auxFamily) (hab : CellApproximationBounds sumModel) :
    ControlledApprox (add baseFamily.toStructuralData auxFamily.toStructuralData) sumModel.toStructuralData (lowDigitSum sc 2) := by
  unfold ZetaTheory.TransferCertificate.ControlledApprox
  intro X hX
  show dist (baseFamily.Y X ⊞₂ auxFamily.Y X) (sumModel.Y X) ≤ lowDigitSum sc 2
  have hTenNineLe : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTPos2 : 0 < sc.T := lt_of_lt_of_le (by positivity) hTenNineLe
  have hPairAA := CrossEnergyAlgebra.integrable_weight_product_div hAVanish.toBoundedStep.1 hAVanish.toBoundedStep.1 hAVanish.le_one hAVanish.le_one hAVanish.supp
  have hPairAB := CrossEnergyAlgebra.integrable_weight_product_div hAVanish.toBoundedStep.1 hVanishingB2.toBoundedStep.1 hAVanish.le_one hVanishingB2.le_one hAVanish.supp
  have hPairBA := CrossEnergyAlgebra.integrable_weight_product_div hVanishingB2.toBoundedStep.1 hAVanish.toBoundedStep.1 hVanishingB2.le_one hAVanish.le_one hVanishingB2.supp
  have hPairBB := CrossEnergyAlgebra.integrable_weight_product_div hVanishingB2.toBoundedStep.1 hVanishingB2.toBoundedStep.1 hVanishingB2.le_one hVanishingB2.le_one hVanishingB2.supp
  have hPairSumA := CrossEnergyAlgebra.integrable_weight_product_div sumStepData.toBoundedStep.1 hAVanish.toBoundedStep.1 sumStepData.le_one hAVanish.le_one sumStepData.supp
  have portEncoding := CrossEnergyAlgebra.integrable_weight_product_div sumStepData.toBoundedStep.1 hVanishingB2.toBoundedStep.1 sumStepData.le_one hVanishingB2.le_one sumStepData.supp
  have hBilinA : crossEnergy sc.n (a + b) a = crossEnergy sc.n a a + crossEnergy sc.n a b := by
    rw [CrossEnergyAlgebra.crossEnergy_comm, CrossEnergyAlgebra.crossEnergy_add_right _ _ _ _ hPairAA hPairAB]
  have hBilinB : crossEnergy sc.n (a + b) b = crossEnergy sc.n a b + crossEnergy sc.n b b := by
    rw [CrossEnergyAlgebra.crossEnergy_comm, CrossEnergyAlgebra.crossEnergy_add_right _ _ _ _ hPairBA hPairBB, CrossEnergyAlgebra.crossEnergy_comm sc.n b a]
  have hBilinSum : crossEnergy sc.n (a + b) (a + b) =
      crossEnergy sc.n a a + 2 * crossEnergy sc.n a b + crossEnergy sc.n b b := by
    rw [CrossEnergyAlgebra.crossEnergy_add_right _ _ _ _ hPairSumA portEncoding, hBilinA, hBilinB]
    ring
  have h1 := gram_regular_near_crossEnergy hQ hLogQBound4 hT hAVanish hVanishingB2 hABAux hStepAB ha hb hX
  have h2 := gram_regular_near_crossEnergy hQ hLogQBound4 hT sumStepData hAVanish hSumAAux hStepAAB hab ha hX
  have h3 := gram_regular_near_crossEnergy hQ hLogQBound4 hT sumStepData hVanishingB2 hSumBAux hStepABB hab hb hX
  rw [hBilinA] at h2
  rw [hBilinB] at h3
  have n1 := ha.norm_sq_eq_weighted_step_sum X hX
  have hbX := hb.norm_sq_eq_weighted_step_sum X hX
  have habX := hab.norm_sq_eq_weighted_step_sum X hX
  rw [hBilinSum] at habX
  have key := CrossEnergyAlgebra.dist_box_sq_le_of_gram_bounds (u := baseFamily.Y X) (v := auxFamily.Y X) (z := sumModel.Y X) (η := 1 / sc.T)
    (δ := lowDigitSum sc 2 ^ 2 / 100) (A := crossEnergy sc.n a a) (B := crossEnergy sc.n b b) (C := crossEnergy sc.n a b)
    (by linarith [(abs_le.mp n1).2]) (by linarith [(abs_le.mp hbX).2]) (by linarith [(abs_le.mp habX).2])
    (by linarith [(abs_le.mp h1).2]) (by linarith [(abs_le.mp h2).1]) (by linarith [(abs_le.mp h3).1])
  have hTenEighteenLe : (10 : ℝ) ^ 18 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTPos : 0 < sc.T := by linarith [show (0 : ℝ) < 10 ^ 18 by positivity]
  have hu0 : 0 < sc.T ^ (-(1 / 9 : ℝ)) := Real.rpow_pos_of_pos hTPos _
  have hRpowNine : (sc.T ^ (-(1 / 9 : ℝ))) ^ 9 = 1 / sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num [Real.rpow_neg_one]
  have hScaleTwo : lowDigitSum sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by
    unfold lowDigitSum
    norm_num
  have hu1 : sc.T ^ (-(1 / 9 : ℝ)) ≤ 1 / 100 := by
    refine (pow_le_pow_iff_left₀ hu0.le (by norm_num) (by norm_num : (9 : ℕ) ≠ 0)).1 ?_
    rw [hRpowNine, div_le_iff₀ hTPos]
    nlinarith
  have hsq : dist (baseFamily.Y X ⊞₂ auxFamily.Y X) (sumModel.Y X) ^ 2 ≤ lowDigitSum sc 2 ^ 2 := by
    refine key.trans ?_
    rw [← hRpowNine, hScaleTwo]
    set u := sc.T ^ (-(1 / 9 : ℝ))
    have h7 : u ^ 7 ≤ 1 / 100 :=
      le_trans (pow_le_of_le_one hu0.le (by linarith) (by norm_num)) hu1
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith [mul_le_mul_of_nonneg_left h7 hu2]
  exact (pow_le_pow_iff_left₀ dist_nonneg (by rw [hScaleTwo]; positivity) two_ne_zero).1 hsq

end ZetaTheory.PrimePowerApproximation
