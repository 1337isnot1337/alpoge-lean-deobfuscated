/- Reading edition
Proves cross energy is linear in scalar multiples of either argument and uses this to show
scaling a regular family approximates the regular family of the scaled weights.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.R.RegularGramCrossEnergy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

private theorem crossEnergy_smul_left (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    crossEnergy n (c • a) b = c * crossEnergy n a b := by
  unfold crossEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem log_inner_smul_right (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    crossEnergy n a (c • b) = c * crossEnergy n a b := by
  unfold crossEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem smul_regular_approx (c : ℝ≥0) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : isAdmissible2 sc)
    (hAVanish : w.VanishingWeights sc Q a) (hRootAux2 : w.VanishingWeights sc Q (c • a))
    (hMinVanish : w.VanishingWeights sc Q ((1 / 2 : ℝ≥0) • (a + c • a))) {hLower7 : CellStableFamily w sc q ((1 / 2 : ℝ≥0) • (a + c • a))}
    (hLowerApprox2 : CellApproximationBounds hLower7) {baseFamily : CellStableFamily w sc q a} {approxCoeffs : CellStableFamily w sc q (c • a)}
    (ha : CellApproximationBounds baseFamily) (hca : CellApproximationBounds approxCoeffs) : ControlledApprox (StructuralData.smul c baseFamily.toStructuralData) approxCoeffs.toStructuralData ((1 + c) * lowDigitSum sc 2) := by
  intro X hX
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : 0 < sc.T := by linarith
  have hc : (0 : ℝ) ≤ c := c.2
  obtain ⟨u, hUEq⟩ : ∃ u : ℝ, u = sc.T ^ (-(1 / 9 : ℝ)) := ⟨_, rfl⟩
  have hu0 : 0 < u := hUEq ▸ Real.rpow_pos_of_pos hTPos _
  have hu1 : u ≤ 1 := hUEq ▸ Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have hUPow : ∀ k : ℕ, u ^ k = sc.T ^ (-(1 / 9 : ℝ) * k) := fun k => by
    rw [hUEq, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
  have hInvTEqUPowNine : 1 / sc.T = u ^ 9 := by
    rw [hUPow]
    norm_num [Real.rpow_neg_one]
  have he1 : lowDigitSum sc 1 = u ^ 3 := by
    rw [hUPow, lowDigitSum]
    norm_num
  have hLowDigitSumTwoEqU : lowDigitSum sc 2 = u := by
    rw [hUEq, lowDigitSum]
    norm_num
  have hNinthLeSq : u ^ 9 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hCubeLeSq : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hna := abs_le.mp (ha.norm_sq_eq_weighted_step_sum X hX)
  have hnca := abs_le.mp (hca.norm_sq_eq_weighted_step_sum X hX)
  have hip := abs_le.mp (gram_regular_near_crossEnergy hQ hLogQBound4 hT hAVanish hRootAux2 hMinVanish hLowerApprox2 ha hca hX)
  rw [crossEnergy_smul_left, log_inner_smul_right] at hnca
  rw [log_inner_smul_right] at hip
  rw [hInvTEqUPowNine] at hna hnca
  rw [hLowDigitSumTwoEqU] at hip
  set g := crossEnergy sc.n a a
  set A := norm2 (baseFamily.Y X)
  set B := norm2 (approxCoeffs.Y X)
  set P := pairing2 (baseFamily.Y X) (approxCoeffs.Y X)
  have hd : dist ((StructuralData.smul c baseFamily.toStructuralData).Y X) (approxCoeffs.toStructuralData.Y X) ^ 2 = (c : ℝ) ^ 2 * A ^ 2 + B ^ 2 - 2 * c * P := by
    show dist (c • baseFamily.Y X) (approxCoeffs.Y X) ^ 2 = _
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_left2]
    ring
  have h1 : (c : ℝ) ^ 2 * A ^ 2 ≤ (c : ℝ) ^ 2 * (g + u ^ 9) :=
    mul_le_mul_of_nonneg_left (by linarith [hna.2]) (sq_nonneg _)
  have h3 : 2 * c * ((c : ℝ) * g - u ^ 2 / 100) ≤ 2 * c * P :=
    mul_le_mul_of_nonneg_left (by linarith [hip.1]) (by positivity)
  have hsq : dist ((StructuralData.smul c baseFamily.toStructuralData).Y X) (approxCoeffs.toStructuralData.Y X) ^ 2 ≤ ((1 + c) * lowDigitSum sc 2) ^ 2 := by
    rw [hd, hLowDigitSumTwoEqU]
    have hScaledUNinthLeSq : ((c : ℝ) ^ 2 + 1) * u ^ 9 ≤ ((c : ℝ) ^ 2 + 1) * u ^ 2 :=
      mul_le_mul_of_nonneg_left hNinthLeSq (by positivity)
    have hScaledUSqDivLe : (c : ℝ) * (u ^ 2 / 100) ≤ (c : ℝ) * u ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u]) hc
    nlinarith [hnca.2]
  have hK : 0 ≤ (1 + (c : ℝ)) * lowDigitSum sc 2 := by rw [hLowDigitSumTwoEqU]; positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hK two_ne_zero).mp hsq

end ZetaTheory.PrimePowerApproximation
