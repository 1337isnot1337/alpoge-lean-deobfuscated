/- Reading edition
For vanishing weights data and a signed digit expansion with bounded top norm, bounds
below the Gram pairing with the negated expansion by minus total weight minus 100eT².
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.G.GaloisIntegerLiftBasics
public import P.AuxiliaryBounds.W.WindowedLiftGramEstimates
public import P.AuxiliaryBounds.P.PathApproximationScalingBounds
public import P.AuxiliaryBounds.V.VanishingWeightsGaloisGramEstimates
public import P.AuxiliaryBounds.C.ConjugateApproximantSelfGram
public import P.AuxiliaryBounds.C.ConeGramAndRestrictionDistance
public import P.ZeroEstimates.V.VanishingGramParameterInequality
import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.VanishingGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.PrimeCoordinates.FiniteProbability

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem gram_neg_digit_lower (w : Setup2 L) {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc β q a) (hc : w.supportedSet ≤ sc.T) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) (B : SignedDigitExpansion)
    (hB : norm2 (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -totalWeight5 sc.n a - 100 * sc.e * sc.T ^ 2 ≤ pairing2 (J.Y X) (B.neg2 w.W) := by
  have hT := sc.hundred_le_T
  have hScaleProperty := sc.threshold_le_half
  have he := sc.tPowInvPos
  have he1 := sc.power_bound
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have heTMulLeOne : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hTPos] at he1
  have heLeInvHundred : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hTPos (by norm_num)]; linarith)
  have hELeOne : sc.e ≤ 1 := by linarith
  have hnn : norm2 (B.neg2 w.W) = norm2 (B.top w.W) :=
    (norm_inner_dist_of_box_eq_zero (SignedDigitExpansion.of_equiv2 (W := w.W) B)).1
  have hN : norm2 (B.neg2 w.W) ≤ sc.T := by
    rw [hnn]
    have h0 := normOf_nonneg (B.top w.W)
    nlinarith
  have hNormNegBNonneg : 0 ≤ norm2 (B.neg2 w.W) := normOf_nonneg _
  have hFa := pathApprox_signedDigit_neg w B hOneLeT he hELeOne hN
  have hApproxX := J.approx X hX
  have hM := J.dist_restrict_le_forMostGoodPrimes w hX B
  have hTenTSqDivENonneg : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have hConstLeT : w.supportedSet ≤ sc.T := hc
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_index_le_scale hConstLeT
  have hScaleEstimate := VanishingGram.parameter_ratio_lt_one (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT hScaleProperty he he1 sc.card_le2 hTenTSqDivENonneg le_rfl
    hTPos.le le_rfl (by linarith [w.card_slotIndex.le, w.card_index_le_scale]) hConstLeT (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hScalePos : 0 < sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have hCardDEstimate := (by linarith : sc.e + (Fintype.card w.D : ℝ) * (sc.G + w.supportedSet * (sc.T + 1) +
      w.supportedSet * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (2 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.gram_lower_of_close_reductions hApproxX hFa he hS1 hS2 hK0 sc.ω J.supported4 hM hCardDEstimate
  have hSqrtCancellation : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have hDenomNeZero : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hDenomNeZero]]
    exact Real.sqrt_sq he.le
  rw [hSqrtCancellation] at key
  have hTermNonneg : 0 ≤ totalWeight5 sc.n a := by
    unfold totalWeight5
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hNormYNonneg : 0 ≤ norm2 (J.Y X) := normOf_nonneg _
  have hA : norm2 (J.Y X) ≤ 2 * √sc.T := J.norm_le_of_boundedBy w hX
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt hTPos.le
  have hTenLeSqrtT : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have hSqrtTLeTDivTen : √sc.T ≤ sc.T / 10 := by nlinarith
  have hValueLeTwoTAddHundred : totalWeight5 sc.n a ≤ 2 * sc.T + 100 := by
    have habs := J.gram_self_near_totalWeight w hc hX
    have hEntropyLeT : H X ≤ sc.T := by
      have h1 : H X ≤ Real.log (Fintype.card (ResidueVector w.D q)) := ZeroEstimates.entropy_le_log_card hX.1
      rw [w.card_copy_sum, Nat.cast_pow, Real.log_pow] at h1
      exact h1.trans J.q_le
    have hPartitionNormSqEqEntropy : norm2 (partitionValue w.W X) ^ 2 = H X := normFromZero_partitionElement_sq hX.1
    have hPartitionNormLeSqrtT : norm2 (partitionValue w.W X) ≤ √sc.T := by
      apply Real.le_sqrt_of_sq_le; linarith
    have hip : pairing2 (J.Y X) (partitionValue w.W X) ≤ 2 * sc.T := by
      have hcs := le_abs_self (pairing2 (J.Y X) (partitionValue w.W X))
      have hcs' := abs_inner_le_norm_mul_norm (J.Y X) (partitionValue w.W X)
      have hNormProductLe : norm2 (J.Y X) * norm2 (partitionValue w.W X) ≤ 2 * √sc.T * √sc.T :=
        mul_le_mul hA hPartitionNormLeSqrtT (normOf_nonneg _) (by positivity)
      have : 2 * √sc.T * √sc.T = 2 * sc.T := by rw [mul_assoc, ← sq, hsq]
      linarith
    have hHundredETLeHundred : 100 * sc.e * sc.T ≤ 100 := by linarith
    have := (abs_le.mp habs).1
    linarith
  set s := √((norm2 (J.Y X) + sc.e) ^ 2 + norm2 (B.neg2 w.W) ^ 2 + 2 * totalWeight5 sc.n a) with hsDef2
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hSSqEq : s ^ 2 = (norm2 (J.Y X) + sc.e) ^ 2 + norm2 (B.neg2 w.W) ^ 2 + 2 * totalWeight5 sc.n a :=
    Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [hTermNonneg]))
  have hSLeTwoT : s ≤ 2 * sc.T := by
    have hNormPlusESqLe : (norm2 (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hA, hELeOne]) 2
    have hSqExpand : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
      have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
      rw [this, hsq]
    have hN2 : norm2 (B.neg2 w.W) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ hNormNegBNonneg hN 2
    have hSumSqLe : (norm2 (J.Y X) + sc.e) ^ 2 + norm2 (B.neg2 w.W) ^ 2 + 2 * totalWeight5 sc.n a ≤
        (2 * sc.T) ^ 2 := by
      have hHundredTLeTSq : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
      nlinarith [hNormPlusESqLe, hSqExpand, hN2, hValueLeTwoTAddHundred, hSqrtTLeTDivTen]
    rw [hsDef2, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hSumSqLe
  have hExpandSq : (sc.e + s + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by
    ring
  have hSSqExpand : s ^ 2 = norm2 (J.Y X) ^ 2 + 2 * (norm2 (J.Y X) * sc.e) + sc.e * sc.e +
      norm2 (B.neg2 w.W) ^ 2 + 2 * totalWeight5 sc.n a := by rw [hSSqEq]; ring
  have h1 : norm2 (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right hSLeTwoT he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right heLeInvHundred he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right hSqrtTLeTDivTen he.le
  have h5 : sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show sc.T ≤ sc.T ^ 2 by
      have := mul_le_mul_of_nonneg_left hOneLeT hTPos.le; linarith) he.le
    linarith
  have hELeET : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left hOneLeT he.le
    linarith
  have hETNonneg : 0 ≤ sc.e * sc.T := by positivity
  have e1 : 2 * sc.T * sc.e = 2 * (sc.e * sc.T) := by ring
  have e2 : sc.T / 10 * sc.e = (sc.e * sc.T) / 10 := by ring
  linarith only [key, hExpandSq, hSSqExpand, h1, h2, h3, h4, h5, hELeET, hETNonneg, e1, e2]


end ZeroEstimates.Field.Quantitative2.VanishingGram
