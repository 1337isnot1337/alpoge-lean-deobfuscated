/- Reading edition
Shows that Gram pairings of vanishing-weight lifts with partition elements stay within an
error of the total weight, and gives lower bounds against local and signed digit data.
-/

module
public import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.AuxiliaryBounds.V.VanishingWeightsGramEstimates
public import P.AuxiliaryBounds.M.ModularDigitSplittingAndOrthogonality
public import P.AuxiliaryBounds.C.ConeMassDigitDecomposition
public import P.AuxiliaryBounds.A.ApproximantSelfGramNearWeight
public import P.AuxiliaryBounds.C.ConeStabilityUnderRareDisagreement
import P.AuxiliaryBounds.C.ConeMassLowerBoundAndReducedDistance
import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
import P.Auxiliary.O.OrthogonalOppositePairsInConeMetrics
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2) {sc : InfiniteDepthScaling}

theorem Setup2.VanishingWeights.gram_partition_near_totalWeight {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a)
    {X : SampleDomain → ZMod q} (hX : Uniform2 X) :
    |pairing2 (J.Y X) (partitionValue w.A.toEquivariantModel X) - totalWeight5 sc.n a| ≤ 100 * sc.e * sc.T :=
  J.gram_self_near_totalWeight w hX

theorem Setup2.VanishingWeights.gram_partition_lower_bound {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a) {X : SampleDomain → ZMod q}
    (hX : Uniform2 X) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z) (hH : H Z ≤ sc.T) :
    -(100 * sc.e * sc.T) ≤ pairing2 (J.Y X) (partitionValue w.A.toEquivariantModel Z) := by
  have hT := sc.hundred_le_T
  have hTCubedLeG := sc.threshold_le_half
  have he := sc.tPowInvPos
  have he1 := sc.power_bound
  have hTPos4 : 0 < sc.T := by linarith
  have hETLeOne2 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hTPos4] at he1
  have hELeHundredth : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hTPos4 (by norm_num)]; linarith)
  have hExpNegEtaLeOne : sc.e ≤ 1 := by linarith
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt hTPos4.le
  have hTenLeSqrtT : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have hOneLeSqrtT : 1 ≤ √sc.T := by linarith
  have hSqrtTLeTDivTen : √sc.T ≤ sc.T / 10 := by nlinarith
  have hN2 : H Z ≤ √sc.T ^ 2 := by rw [hsq]; exact hH
  have hFa := pathApprox_partitionElement w hDataZ hOneLeSqrtT he hExpNegEtaLeOne hN2
  rw [hsq] at hFa
  have hApproxX := J.approx X hX
  have hM := J.forMostGoodPrimes_dist_reduce_le w hX hDataZ
  have hQuotientNonneg : 0 ≤ 10 * sc.T / sc.e := by positivity
  have hTenTDivELeSq : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have hSqrtTSuccLe : 2000 * (√sc.T + 1) ≤ 2000 * (sc.T + 1) := by linarith
  have hScaleEstimate12 := ratio_bound_lt_one (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT hTCubedLeG he he1 sc.card_le2 hQuotientNonneg hTenTDivELeSq
    (by positivity) hSqrtTSuccLe rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hDenomFactorPos : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have hTotalErrorBound4 := (by linarith : sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) / (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.gram_lower_of_close_reductions hApproxX hFa he hS1 hS2 hK0 sc.ω hM hTotalErrorBound4
  have hTPowBound4 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have hDenomNeZero4 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hDenomNeZero4]]
    exact Real.sqrt_sq he.le
  have hPartitionNormSqEqHZ : norm2 (partitionValue w.A.toEquivariantModel Z) ^ 2 = H Z := normFromZero_partitionElement_sq hDataZ
  rw [hTPowBound4, hPartitionNormSqEqHZ] at key
  have hNormNonneg5 : 0 ≤ norm2 (J.Y X) := normOf_nonneg _
  have hA : norm2 (J.Y X) ≤ 2 * √sc.T := J.norm_le_of_boundedBy w hX
  have hHZNonneg : 0 ≤ H Z := by rw [← hPartitionNormSqEqHZ]; positivity
  have hSqrtSq4 : √((norm2 (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 = (norm2 (J.Y X) + sc.e) ^ 2 + H Z :=
    Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ √((norm2 (J.Y X) + sc.e) ^ 2 + H Z) := Real.sqrt_nonneg _
  have hNormAddErrorSqLe : (norm2 (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, hExpNegEtaLeOne]) 2
  have hTwoSqrtTAddOneSq : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have hScaleBound31 : √((norm2 (J.Y X) + sc.e) ^ 2 + H Z) ≤ 3 * √sc.T := by
    have hTenPowNineLe : (norm2 (J.Y X) + sc.e) ^ 2 + H Z ≤ (3 * √sc.T) ^ 2 := by
      have hThreeSqrtTSq : (3 * √sc.T) ^ 2 = 9 * sc.T := by
        have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
        rw [this, hsq]
      rw [hThreeSqrtTSq]
      linarith only [hNormAddErrorSqLe, hTwoSqrtTAddOneSq, hH, hSqrtTLeTDivTen, hT]
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hTenPowNineLe
  have hSqExpand4 : (sc.e + √((norm2 (J.Y X) + sc.e) ^ 2 + H Z) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((norm2 (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 + 28 * (√((norm2 (J.Y X) + sc.e) ^ 2 + H Z) * sc.e) +
        196 * (sc.e * sc.e) := by ring
  have hSqExpansion : √((norm2 (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 =
      norm2 (J.Y X) ^ 2 + 2 * (norm2 (J.Y X) * sc.e) + sc.e * sc.e + H Z := by rw [hSqrtSq4]; ring
  have h1 : norm2 (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : √((norm2 (J.Y X) + sc.e) ^ 2 + H Z) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hScaleBound31 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hELeHundredth he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right hSqrtTLeTDivTen he.le
  have h5 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have heTNonneg : 0 ≤ sc.e * sc.T := by positivity
  linarith only [key, hSqExpand4, hSqExpansion, h1, h2, h3, h4, h5, heTNonneg]

set_option maxHeartbeats 800000 in
theorem Setup2.VanishingWeights.gram_signedDigit_lower_bound {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a) {X : SampleDomain → ZMod q}
    (hX : Uniform2 X) (B : SignedDigitExpansion) (hB : norm2 (B.top w.A.toEquivariantModel) ^ 2 ≤ sc.T ^ 2) :
    -totalWeight5 sc.n a - 100 * sc.e * sc.T ^ 2 ≤ pairing2 (J.Y X) (B.neg2 w.A.toEquivariantModel) := by
  have hT := sc.hundred_le_T
  have hTCubedLeG := sc.threshold_le_half
  have he := sc.tPowInvPos
  have he1 := sc.power_bound
  have hTPos4 : 0 < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hETLeOne2 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hTPos4] at he1
  have hELeHundredth : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hTPos4 (by norm_num)]; linarith)
  have hExpNegEtaLeOne : sc.e ≤ 1 := by linarith
  have hnn : norm2 (B.neg2 w.A.toEquivariantModel) = norm2 (B.top w.A.toEquivariantModel) :=
    (norm_inner_dist_of_box_eq_zero (SignedDigitExpansion.of_equiv2 (W := w.A.toEquivariantModel) B)).1
  have hN : norm2 (B.neg2 w.A.toEquivariantModel) ≤ sc.T := by
    rw [hnn]
    have h0 := normOf_nonneg (B.top w.A.toEquivariantModel)
    nlinarith
  have hBNormNonneg : 0 ≤ norm2 (B.neg2 w.A.toEquivariantModel) := normOf_nonneg _
  have hFa := pathApprox_signedDigit_neg w B hOneLeT he hExpNegEtaLeOne hN
  have hApproxX := J.approx X hX
  have hM := J.dist_restrict_le_forMostGoodPrimes w hX B
  have hQuotientNonneg : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have hScaleEstimate12 := ratio_bound_lt_one (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT hTCubedLeG he he1 sc.card_le2 hQuotientNonneg le_rfl
    (by positivity) (le_refl (2000 * (sc.T + 1))) rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hDenomFactorPos : 0 < sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have hTotalErrorBound4 := (by linarith : sc.e + (sc.G + 2000 * (sc.T + 1) + 2000 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.gram_lower_of_close_reductions hApproxX hFa he hS1 hS2 hK0 sc.ω hM hTotalErrorBound4
  have hTPowBound4 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have hDenomNeZero4 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hDenomNeZero4]]
    exact Real.sqrt_sq he.le
  rw [hTPowBound4] at key
  have hTermNonneg : 0 ≤ totalWeight5 sc.n a := by
    unfold totalWeight5
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hNormNonneg5 : 0 ≤ norm2 (J.Y X) := normOf_nonneg _
  have hA : norm2 (J.Y X) ≤ 2 * √sc.T := J.norm_le_of_boundedBy w hX
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt hTPos4.le
  have hTenLeSqrtT : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have hSqrtTLeTDivTen : √sc.T ≤ sc.T / 10 := by nlinarith
  have hValueLeTwiceTAddHundred : totalWeight5 sc.n a ≤ 2 * sc.T + 100 := by
    have habs := J.gram_partition_near_totalWeight w hX
    have hHXLeT : H X ≤ sc.T := by
      have h1 : H X ≤ Real.log (Fintype.card (ZMod q)) := entropy_le_log_card hX.1
      rw [ZMod.card] at h1
      exact h1.trans J.q_le
    have hPartitionNormSqEqHX : norm2 (partitionValue w.A.toEquivariantModel X) ^ 2 = H X := normFromZero_partitionElement_sq hX.1
    have hPartitionNormLeSqrtT : norm2 (partitionValue w.A.toEquivariantModel X) ≤ √sc.T := by
      apply Real.le_sqrt_of_sq_le; linarith
    have hip : pairing2 (J.Y X) (partitionValue w.A.toEquivariantModel X) ≤ 2 * sc.T := by
      have hcs := le_abs_self (pairing2 (J.Y X) (partitionValue w.A.toEquivariantModel X))
      have hcs' := abs_inner_le_norm_mul_norm (J.Y X) (partitionValue w.A.toEquivariantModel X)
      have hNormProductBound : norm2 (J.Y X) * norm2 (partitionValue w.A.toEquivariantModel X) ≤ 2 * √sc.T * √sc.T :=
        mul_le_mul hA hPartitionNormLeSqrtT (normOf_nonneg _) (by positivity)
      have : 2 * √sc.T * √sc.T = 2 * sc.T := by rw [mul_assoc, ← sq, hsq]
      linarith
    have hHundredETLeHundred : 100 * sc.e * sc.T ≤ 100 := by linarith
    have := (abs_le.mp habs).1
    linarith
  set s := √((norm2 (J.Y X) + sc.e) ^ 2 + norm2 (B.neg2 w.A.toEquivariantModel) ^ 2 + 2 * totalWeight5 sc.n a) with hsDef2
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hSqrtSq4 : s ^ 2 = (norm2 (J.Y X) + sc.e) ^ 2 + norm2 (B.neg2 w.A.toEquivariantModel) ^ 2 + 2 * totalWeight5 sc.n a :=
    Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [hTermNonneg]))
  have hScaleBound31 : s ≤ 2 * sc.T := by
    have hNormAddErrorSqLe : (norm2 (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hA, hExpNegEtaLeOne]) 2
    have hTwoSqrtTAddOneSq : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
      have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
      rw [this, hsq]
    have hN2 : norm2 (B.neg2 w.A.toEquivariantModel) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ hBNormNonneg hN 2
    have hTenPowNineLe : (norm2 (J.Y X) + sc.e) ^ 2 + norm2 (B.neg2 w.A.toEquivariantModel) ^ 2 + 2 * totalWeight5 sc.n a ≤
        (2 * sc.T) ^ 2 := by
      have hHundredTLeTSq : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
      nlinarith [hNormAddErrorSqLe, hTwoSqrtTAddOneSq, hN2, hValueLeTwiceTAddHundred, hSqrtTLeTDivTen]
    rw [hsDef2, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hTenPowNineLe
  have hSqExpand4 : (sc.e + s + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by
    ring
  have hSqExpansion : s ^ 2 = norm2 (J.Y X) ^ 2 + 2 * (norm2 (J.Y X) * sc.e) + sc.e * sc.e +
      norm2 (B.neg2 w.A.toEquivariantModel) ^ 2 + 2 * totalWeight5 sc.n a := by rw [hSqrtSq4]; ring
  have h1 : norm2 (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right hScaleBound31 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right hELeHundredth he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right hSqrtTLeTDivTen he.le
  have h5 : sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show sc.T ≤ sc.T ^ 2 by
      have := mul_le_mul_of_nonneg_left hOneLeT hTPos4.le; linarith) he.le
    linarith
  have hELeET : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left hOneLeT he.le
    linarith
  have heTNonneg : 0 ≤ sc.e * sc.T := by positivity
  have e1 : 2 * sc.T * sc.e = 2 * (sc.e * sc.T) := by ring
  have e2 : sc.T / 10 * sc.e = (sc.e * sc.T) / 10 := by ring
  linarith only [key, hSqExpand4, hSqExpansion, h1, h2, h3, h4, h5, hELeET, heTNonneg, e1, e2]

end ZeroEstimates
