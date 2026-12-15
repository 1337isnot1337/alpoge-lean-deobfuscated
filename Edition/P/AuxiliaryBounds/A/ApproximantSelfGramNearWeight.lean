/- Reading edition
Shows that the Gram pairing of a vanishing-weights approximant with the partition element
of its own input differs from the total weight by at most 100·e·T.
-/

module
public import P.AuxiliaryBounds.C.ConeMassDigitDecomposition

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

set_option maxHeartbeats 800000 in
theorem Setup2.VanishingWeights.gram_self_near_totalWeight {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a)
    {X : SampleDomain → ZMod q} (hX : Uniform2 X) :
    |pairing2 (J.Y X) (partitionValue w.A.toEquivariantModel X) - totalWeight5 sc.n a| ≤ 100 * sc.e * sc.T := by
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
  have hSqrtTLe : √sc.T ≤ sc.T / 10 := by nlinarith
  have hLogQLeT : Real.log q ≤ sc.T := J.q_le
  have hH : H X = Real.log q := by rw [Uniform2.H hX, ZMod.card]
  have hPartNormSqEq : norm2 (partitionValue w.A.toEquivariantModel X) ^ 2 = Real.log q := by rw [normFromZero_partitionElement_sq hX.1, hH]
  have hLogQNonneg : 0 ≤ Real.log q := by rw [← hPartNormSqEq]; positivity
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
  obtain ⟨E, h1, hE⟩ := J.exists_digit_gram_close w hX hP hQ
  have hResPartNormSqEq2 : norm2 (partitionValue (w.A.res P) X) ^ 2 = Real.log q := by rw [normFromZero_partitionElement_sq hX.1, hH]
  have hResPartNormLe : norm2 (partitionValue (w.A.res P) X) ≤ √sc.T :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [hResPartNormSqEq2]; exact hLogQLeT))
  have hResRel := ArithmeticModel.inner_le_inner_reduce P (J.Y X) (partitionValue w.A.toEquivariantModel X)
  rw [reduce_partitionElement P hX.1, inner_comm (w.A.restrictValue P (J.Y X))] at hResRel
  have hConeDiff := inner_sub_le_norm_mul_dist (partitionValue (w.A.res P) X) (w.A.restrictValue P (J.Y X)) (w.cone2 P sc.n a E)
  have hNormDistLe : norm2 (partitionValue (w.A.res P) X) * dist (w.A.restrictValue P (J.Y X)) (w.cone2 P sc.n a E) ≤ √sc.T * sc.e :=
    mul_le_mul hResPartNormLe h1 dist_nonneg (by positivity)
  have hErrProdLe : (norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T) ≤ (2 * √sc.T + 1) * (sc.e / 25) :=
    mul_le_mul (by linarith) hFourEDivTLe (by positivity) (by positivity)
  have hEBounds := abs_le.mp hE
  have hSqrtTMulELe : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right hSqrtTLe he.le
  have heLeEMulT : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have heTMulNonneg : 0 ≤ sc.e * sc.T := by positivity
  have hGramUpper : pairing2 (J.Y X) (partitionValue w.A.toEquivariantModel X) ≤ totalWeight5 sc.n a + 100 * sc.e * sc.T := by
    linarith only [hResRel, hConeDiff, hNormDistLe, hEBounds.2, hErrProdLe, hSqrtTMulELe, heLeEMulT, heTMulNonneg]
  have hcone : ∀ P ∈ sc.ω.S, (∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 X) →
      dist (w.A.restrictValue P (J.Y X)) (w.cone2 P sc.n a E) ≤ sc.e) →
      dist (w.A.restrictValue P (J.Y X)) (w.A.restrictValue P (partitionValue w.A.toEquivariantModel X)) ≤ sc.e +
        √((norm2 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * totalWeight5 sc.n a +
          2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ∧
      0 ≤ (norm2 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * totalWeight5 sc.n a +
          2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
    intro P hP hQ
    obtain ⟨E, h1, hE⟩ := J.exists_digit_gram_close w hX hP hQ
    rw [reduce_partitionElement P hX.1]
    have hResPartNormSqEq : norm2 (partitionValue (w.A.res P) X) ^ 2 = Real.log q := by rw [normFromZero_partitionElement_sq hX.1, hH]
    have hnc : norm2 (w.cone2 P sc.n a E) ≤ norm2 (J.Y X) + sc.e := by
      have hConeDistTri := dist_triangle (w.cone2 P sc.n a E) (w.A.restrictValue P (J.Y X)) 0
      have hDistConeLe : dist (w.cone2 P sc.n a E) (w.A.restrictValue P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
      have hr : norm2 (w.A.restrictValue P (J.Y X)) = norm2 (J.Y X) := ArithmeticModel.norm_reduce P _
      have hc0 : norm2 (w.cone2 P sc.n a E) = dist (w.cone2 P sc.n a E) 0 := rfl
      have hr0 : norm2 (w.A.restrictValue P (J.Y X)) = dist (w.A.restrictValue P (J.Y X)) 0 := rfl
      linarith
    have hc0 := normOf_nonneg (w.cone2 P sc.n a E)
    have hEBounds := abs_le.mp hE
    rw [inner_comm] at hEBounds
    have hConeDistSqLe : dist (w.cone2 P sc.n a E) (partitionValue (w.A.res P) X) ^ 2 ≤
        (norm2 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * totalWeight5 sc.n a +
          2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by
      rw [dist_sq_eq_norm_sq_sub_inner, hResPartNormSqEq]; nlinarith
    refine ⟨?_, le_trans (sq_nonneg _) hConeDistSqLe⟩
    calc dist (w.A.restrictValue P (J.Y X)) (partitionValue (w.A.res P) X)
        ≤ dist (w.A.restrictValue P (J.Y X)) (w.cone2 P sc.n a E) + dist (w.cone2 P sc.n a E) (partitionValue (w.A.res P) X) :=
          dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 (Real.le_sqrt_of_sq_le hConeDistSqLe)
  have hM := PrimeWeights2.ForMostGoodPrimes.mono _ hN le_rfl fun P hP hQ => (hcone P hP hQ).1
  have hConeSnd := (hcone P hP hQ).2
  have hHXLeSqrtTSq : H X ≤ √sc.T ^ 2 := by rw [hsq, hH]; exact hLogQLeT
  have hFa := pathApprox_partitionElement w hX.1 hOneLeSqrtT he heLeOne hHXLeSqrtTSq
  rw [hsq] at hFa
  have hApprox := J.approx X hX
  have hTenTDivENonneg : 0 ≤ 10 * sc.T / sc.e := by positivity
  have hTenTDivELeSq : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have hSqrtTSuccLe : 2000 * (√sc.T + 1) ≤ 2000 * (sc.T + 1) := by linarith
  have hScaleBound := ratio_bound_lt_one (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT hScaleProperty he he1 sc.card_le2 hTenTDivENonneg hTenTDivELeSq
    (by positivity) hSqrtTSuccLe rfl rfl
  have hTotalBound := (by linarith only [hScaleBound, heLeInvHundred] : sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) / (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hTenTDivENonneg, heLeOne]
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith only [heLeOne, hScaleProperty, hT]
  have hSumPos : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith only [hTenTDivENonneg, hScaleProperty, hT]
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have key := w.gram_lower_of_close_reductions hApprox hFa he hS1 hS2 hK0 sc.ω hM hTotalBound
  have hSqrtEqE : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have hDenomNeZero : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hDenomNeZero]]
    exact Real.sqrt_sq he.le
  rw [hSqrtEqE, hPartNormSqEq] at key
  have hSqSqrt := Real.sq_sqrt hConeSnd
  have hs0 := Real.sqrt_nonneg ((norm2 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * totalWeight5 sc.n a +
    2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T)))
  have hNormPlusESqLe : (norm2 (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, heLeOne]) 2
  have hSqExpand : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have hProdLeOne : (2 * √sc.T + 1) * (sc.e / 25) ≤ 1 := by
    have hDistConeLe : 2 * √sc.T + 1 ≤ sc.T := by linarith only [hSqrtTLe, hT]
    have h2' : sc.e / 25 ≤ 1 / sc.T := by linarith only [he1, he]
    calc (2 * √sc.T + 1) * (sc.e / 25) ≤ sc.T * (1 / sc.T) :=
          mul_le_mul hDistConeLe h2' (by positivity) hTPos.le
      _ = 1 := by field_simp
  have hRadicandLe : (norm2 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * totalWeight5 sc.n a +
      2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) ≤ (3 * √sc.T) ^ 2 := by
    have hThreeSqrtTSq : (3 * √sc.T) ^ 2 = 9 * sc.T := by
      have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
      rw [this, hsq]
    rw [hThreeSqrtTSq]
    linarith only [hNormPlusESqLe, hSqExpand, hErrProdLe, hProdLeOne, hLogQLeT, hTermNonneg, hSqrtTLe, hT]
  have hSqrtRadicandLe2 : √((norm2 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * totalWeight5 sc.n a +
      2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ≤ 3 * √sc.T := by
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hRadicandLe
  have hAddSqrtLe : (sc.e + √((norm2 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * totalWeight5 sc.n a +
      2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((norm2 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * totalWeight5 sc.n a +
      2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 + 28 * (√((norm2 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * totalWeight5 sc.n a +
      2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e) + 196 * (sc.e * sc.e) := by ring
  have hSqrtRadicandLe : √((norm2 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * totalWeight5 sc.n a +
      2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) ^ 2 = norm2 (J.Y X) ^ 2 + 2 * (norm2 (J.Y X) * sc.e) + sc.e * sc.e + Real.log q -
      2 * totalWeight5 sc.n a + 2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T)) := by rw [hSqSqrt]; ring
  have hb1 : norm2 (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have hb2 : √((norm2 (J.Y X) + sc.e) ^ 2 + Real.log q - 2 * totalWeight5 sc.n a +
      2 * ((norm2 (J.Y X) + sc.e) * (4 * sc.e / sc.T))) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hSqrtRadicandLe2 he.le
  have heSqLe : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right heLeInvHundred he.le
  have hGramLower : totalWeight5 sc.n a - 100 * sc.e * sc.T ≤ pairing2 (J.Y X) (partitionValue w.A.toEquivariantModel X) := by
    linarith only [key, hAddSqrtLe, hSqrtRadicandLe, hb1, hb2, heSqLe, hSqrtTMulELe, heLeEMulT, hErrProdLe, heTMulNonneg]
  rw [abs_le]
  constructor
  · linarith only [hGramLower]
  · linarith only [hGramUpper]

end ZeroEstimates
