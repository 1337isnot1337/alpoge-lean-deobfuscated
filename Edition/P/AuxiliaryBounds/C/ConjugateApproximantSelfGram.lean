/- Reading edition
Shows that for a fixed Galois conjugate, the Gram pairing of a vanishing-weights
approximant with its own partition element is within 100·e·T of the total weight, assuming
the canonical constant is at most T.
-/

module
public import P.AuxiliaryBounds.I.InjectiveDigitDecoding
public import P.AuxiliaryBounds.V.VanishingWeightsGaloisGramEstimates
public import P.ZeroEstimates.V.VanishingGramParameterInequality
public import P.AuxiliaryBounds.W.WindowedLiftGramEstimates
public import P.AuxiliaryBounds.P.PathApproximationScalingBounds
public import P.AuxiliaryBounds.A.ApproximantSelfGramNearWeight

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) {sc : InfiniteDepthScaling}

set_option maxHeartbeats 800000 in
theorem VanishingWeights.gram_self_near_totalWeight {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc β q a) (hc : w.supportedSet ≤ sc.T) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    |pairing2 (J.Y X) (partitionValue w.W X) - totalWeight5 sc.n a| ≤ 100 * sc.e * sc.T := by
  have hT := sc.hundred_le_T
  have hScaleProperty := sc.threshold_le_half
  have he := sc.tPowInvPos
  have he1 := sc.power_bound
  have hTPos : 0 < sc.T := by linarith
  have heTMulLeOne : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hTPos] at he1
  have heLeInvHundred : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ hTPos (by norm_num)]; linarith)
  have heLeOne : sc.e ≤ 1 := by linarith
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt hTPos.le
  have hTenLeSqrtT : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have hOneLeSqrtT : 1 ≤ √sc.T := by linarith
  have hSqrtLe2 : √sc.T ≤ sc.T / 10 := by nlinarith
  have hCardLogLeT : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := J.q_le
  have hH : H X = (Fintype.card w.D : ℝ) * Real.log q := by
    rw [Uniform2.H hX, w.card_copy_sum, Nat.cast_pow, Real.log_pow]
  have hNormSqEq2 : norm2 (partitionValue w.W X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [normFromZero_partitionElement_sq hX.1, hH]
  have hCardLogQNonneg : 0 ≤ (Fintype.card w.D : ℝ) * Real.log q := by rw [← hNormSqEq2]; positivity
  have hNormYNonneg : 0 ≤ norm2 (J.Y X) := normOf_nonneg _
  have hA : norm2 (J.Y X) ≤ 2 * √sc.T := J.norm_le_of_boundedBy w hX
  have hTermNonneg : 0 ≤ totalWeight5 sc.n a := by
    unfold totalWeight5
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have hFourEDivTLe : 4 * sc.e / sc.T ≤ sc.e / 25 := by
    rw [div_le_div_iff₀ hTPos (by norm_num)]; nlinarith
  have hN : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
  obtain ⟨P, hP, hQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists _ hN (by linarith)
  have hSp : P ∈ w.SubFamily := J.supported4 hP
  obtain ⟨E, h1, hE⟩ := J.exists_digit_gram_close w hX hP hQ
  have hPartitionNormSq2 : norm2 (partitionValue (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [normFromZero_partitionElement_sq hX.1, hH]
  have hResPartNormLe : norm2 (partitionValue (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [hPartitionNormSq2]; exact hCardLogLeT))
  have hGramLeRes : pairing2 (J.Y X) (partitionValue w.W X) ≤ pairing2 (w.reduce2 P (J.Y X)) (w.reduce2 P (partitionValue w.W X)) := by
    rw [w.prime_reduction_eq_reduce_filtration hSp, w.prime_reduction_eq_reduce_filtration hSp]; exact ZeroEstimates.Field.ReductionData6.inner_le_inner_reduce _ _ _
  rw [w.reduceAt_partitionElement hSp hX.1, inner_comm (w.reduce2 P (J.Y X))] at hGramLeRes
  have hCauchy := inner_sub_le_norm_mul_dist (partitionValue (w.A.res P) X) (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n a E)
  have hProdLe2 : norm2 (partitionValue (w.A.res P) X) * dist (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n a E) ≤ √sc.T * sc.e :=
    mul_le_mul hResPartNormLe h1 dist_nonneg (by positivity)
  have hErrProdLe : (norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T) ≤ (2 * √sc.T + 1) * (sc.e / 25) :=
    mul_le_mul (by linarith) hFourEDivTLe (by positivity) (by positivity)
  have hEBounds := abs_le.mp hE
  have hSqrtTMulELe : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right hSqrtLe2 he.le
  have heLeEMulT : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have hETNonneg : 0 ≤ sc.e * sc.T := by positivity
  have hGramUpper : pairing2 (J.Y X) (partitionValue w.W X) ≤ totalWeight5 sc.n a + 100 * sc.e * sc.T := by
    linarith only [hGramLeRes, hCauchy, hProdLe2, hEBounds.2, hErrProdLe, hSqrtTMulELe, heLeEMulT, hETNonneg]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.nearResidues P sc.n sc.τ E (w.galoisIntegerLift β X) →
      dist (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n a E) ≤ sc.e) →
      dist (w.reduce2 P (J.Y X)) (w.reduce2 P (partitionValue w.W X)) ≤ sc.e +
        √((norm2 (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * totalWeight5 sc.n a +
          2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (norm2 (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * totalWeight5 sc.n a +
          2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    have hSp : P ∈ w.SubFamily := J.supported4 hP
    obtain ⟨E, h1, hE⟩ := J.exists_digit_gram_close w hX hP hQ
    rw [w.reduceAt_partitionElement hSp hX.1]
    have hPartitionNormSq : norm2 (partitionValue (w.A.res P) X) ^ 2 = (Fintype.card w.D : ℝ) * Real.log q := by rw [normFromZero_partitionElement_sq hX.1, hH]
    have hnc : norm2 (w.toBase5.cone2 P sc.n a E) ≤ norm2 (J.Y X) + sc.e := by
      have hTriangle := dist_triangle (w.toBase5.cone2 P sc.n a E) (w.reduce2 P (J.Y X)) 0
      have hr : norm2 (w.reduce2 P (J.Y X)) = norm2 (J.Y X) := (w.reduceAt_firstMoment_and_norm hSp _).2
      have h2 : dist (w.toBase5.cone2 P sc.n a E) (w.reduce2 P (J.Y X)) + dist (w.reduce2 P (J.Y X)) 0 ≤
          sc.e + norm2 (J.Y X) :=
        add_le_add ((dist_comm _ _).trans_le h1) hr.le
      have h3 : norm2 (w.toBase5.cone2 P sc.n a E) ≤ sc.e + norm2 (J.Y X) := hTriangle.trans h2
      linarith
    have hc0 := normOf_nonneg (w.toBase5.cone2 P sc.n a E)
    have hEBounds := abs_le.mp hE
    have hcomm : pairing2 (w.toBase5.cone2 P sc.n a E) (partitionValue (w.A.res P) X) =
        pairing2 (partitionValue (w.A.res P) X) (w.toBase5.cone2 P sc.n a E) := inner_comm _ _
    have hDistSqEq : dist (w.toBase5.cone2 P sc.n a E) (partitionValue (w.A.res P) X) ^ 2 = norm2 (w.toBase5.cone2 P sc.n a E) ^ 2 +
        norm2 (partitionValue (w.A.res P) X) ^ 2 - 2 * pairing2 (w.toBase5.cone2 P sc.n a E) (partitionValue (w.A.res P) X) := dist_sq_eq_norm_sq_sub_inner _ _
    have hDistSqLe : dist (w.toBase5.cone2 P sc.n a E) (partitionValue (w.A.res P) X) ^ 2 ≤
        (norm2 (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * totalWeight5 sc.n a +
          2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
      rw [hDistSqEq, hPartitionNormSq, hcomm]; nlinarith
    refine ⟨?_, le_trans (sq_nonneg _) hDistSqLe⟩
    calc dist (w.reduce2 P (J.Y X)) (partitionValue (w.A.res P) X)
        ≤ dist (w.reduce2 P (J.Y X)) (w.toBase5.cone2 P sc.n a E) + dist (w.toBase5.cone2 P sc.n a E) (partitionValue (w.A.res P) X) :=
          dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le hDistSqLe)
  have hM := PrimeWeights2.ForMostGoodPrimes.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have hConeSnd := (hcone P hP hQ).2
  have hHXLeSqrtTSq : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact hCardLogLeT
  have hFa := pathApprox_partitionElement w hX.1 hOneLeSqrtT he heLeOne hHXLeSqrtTSq
  rw [hsq] at hFa
  have hApprox := J.approx X hX
  have hTenTDivENonneg : 0 ≤ 10 * sc.T / sc.e := by positivity
  have hTenTDivELeSq : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have hCardLeT : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_index_le_scale hc
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ w.supportedSet := le_trans hCardDNonneg w.card_index_le_scale
  have hFieldAux := ZeroEstimates.Field.Quantitative2.VanishingGram.parameter_ratio_lt_one (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) (N := √sc.T) hT hScaleProperty he he1 sc.card_le2 hTenTDivENonneg hTenTDivELeSq
    (Real.sqrt_nonneg _) (by linarith only [hSqrtLe2, hT]) hc0 hc hCardDNonneg hCardLeT rfl rfl
  have hSumBound := (by linarith only [hFieldAux, heLeInvHundred] : sc.e + (Fintype.card w.D : ℝ) * (sc.G + w.supportedSet * (√sc.T + 1) +
      w.supportedSet * (sc.G + 10 * sc.T / sc.e + 2) * (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) /
      (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hTenTDivENonneg, heLeOne]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [heLeOne, hScaleProperty, hT]
  have hSumPos : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hTenTDivENonneg, hScaleProperty, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.gram_lower_of_close_reductions hApprox hFa he hS1 hS2 hK0 sc.ω J.supported4 hM hSumBound
  have hSqrtEqE : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have hDenomNeZero : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hDenomNeZero]]
    exact Real.sqrt_sq he.le
  rw [hSqrtEqE, hNormSqEq2] at key
  have hSqSqrt := Real.sq_sqrt hConeSnd
  have hs0 := Real.sqrt_nonneg ((norm2 (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * totalWeight5 sc.n a +
    2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T)))
  have hNormPlusESqLe : (norm2 (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, heLeOne]) 2
  have hSqExpand : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have hProdLeOne : (2 * √sc.T + 1) * (sc.e / 25) ≤ 1 := by
    have hSqrtTLe2 : 2 * √sc.T + 1 ≤ sc.T := by linarith only [hSqrtLe2, hT]
    have h2' : sc.e / 25 ≤ 1 / sc.T := by linarith only [he1, he]
    calc (2 * √sc.T + 1) * (sc.e / 25) ≤ sc.T * (1 / sc.T) :=
          mul_le_mul hSqrtTLe2 h2' (by positivity) hTPos.le
      _ = 1 := by field_simp
  have hRadicandLe : (norm2 (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * totalWeight5 sc.n a +
      2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) ≤ (3 * √sc.T) ^ 2 := by
    have hThreeSqrtTSq : (3 * √sc.T) ^ 2 = 9 * sc.T := by
      have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
      rw [this, hsq]
    rw [hThreeSqrtTSq]
    linarith only [hNormPlusESqLe, hSqExpand, hErrProdLe, hProdLeOne, hCardLogLeT, hTermNonneg, hSqrtLe2, hT]
  have hSqrtLe3 : √((norm2 (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * totalWeight5 sc.n a +
      2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ≤ 3 * √sc.T := by
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hRadicandLe
  have hSumSqLe : (sc.e + √((norm2 (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * totalWeight5 sc.n a +
      2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((norm2 (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * totalWeight5 sc.n a +
      2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 + 28 * (√((norm2 (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * totalWeight5 sc.n a +
      2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e) + 196 * (sc.e * sc.e) := by ring
  have hSqrtLe : √((norm2 (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * totalWeight5 sc.n a +
      2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 = norm2 (J.Y X) ^ 2 + 2 * (norm2 (J.Y X) * sc.e) + sc.e * sc.e + (Fintype.card w.D : ℝ) * Real.log q -
      2 * totalWeight5 sc.n a + 2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by rw [hSqSqrt]; ring
  have hb1 : norm2 (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √((norm2 (J.Y X) + sc.e) ^ 2 + (Fintype.card w.D : ℝ) * Real.log q - 2 * totalWeight5 sc.n a +
      2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hSqrtLe3 he.le
  have heSqLe : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right heLeInvHundred he.le
  have hGramLower : totalWeight5 sc.n a - 100 * sc.e * sc.T ≤ pairing2 (J.Y X) (partitionValue w.W X) := by
    linarith only [key, hSumSqLe, hSqrtLe, hb1, hb2, heSqLe, hSqrtTMulELe, heLeEMulT, hErrProdLe, hETNonneg]
  rw [abs_le]
  constructor
  · linarith only [hGramLower]
  · linarith only [hGramUpper]

end Setup2

end ZeroEstimates.Field.Quantitative2
