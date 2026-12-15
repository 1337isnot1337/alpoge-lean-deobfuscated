/- Reading edition
Combines a combination distance estimate and an averaged Gram bound to show partitioned
three-point combinations differ by at most C times a digit sum times √card of wide pairs.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.C.CombinationDistanceEstimate
public import P.Zeta.A.AveragedGramEstimate
public import P.Zeta.S.StackedCellFamilyInputs
public import P.Zeta.T.ThreePointCombinationMonotonicity
public import P.Zeta.T.TransferHelperMonotonicityLemmas
public import P.Zeta.E.ErrorScaleComparisonBounds
public import P.Zeta.C.ChartLiftDistance
public import P.Zeta.S.ShearedBoxFamilies
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.PartitionedCombinationDistance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

def partitionedCombinationDistance : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U radius3 US zc : ℝ} {modulus7 Q q₁ smallModulus : ℕ} [NeZero modulus7] [NeZero Q] [NeZero q₁] [NeZero smallModulus] {R₀ : ℕ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 → 1 ≤ (Fintype.card (GridParameters Φ β r) : ℝ) →
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * Q ≤ modulus7 → 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * smallModulus ≤ q₁ →
    sc.T ^ C * smallModulus ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → radius3 ≤ Real.log modulus7 →
    Real.log modulus7 + Real.log h + 40 * Real.log sc.T ≤ US → Real.log modulus7 ≤ US → 2 * Real.log modulus7 ≤ sc.T ^ (1 / 1000 : ℝ) →
    zc ≤ Real.log q₁ → zc ≤ Real.log smallModulus → radius3 ≤ Real.log Q → Real.log q₁ ≤ z →
    scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      ∀ ζ : ∀ x : GridParameters Φ β r, CellStableFamily w sc q₁ ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) →
        ∀ (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus),
          Uniform2 (fun o => (B' o, Z o)) →
            dist ((threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
                partitionValue w.A.toEquivariantModel B')
              ((threePointCombination h smallModulus R₀ (StructuralData.stack fun x => (ζ x).toStructuralData)).Y Z ⊞₂ partitionValue w.A.toEquivariantModel B') ≤
              C * PrimePowerApproximation.lowDigitSum sc 8 * Real.sqrt (Fintype.card (GridParameters Φ β r))

theorem partitionedCombinationDistance_holds : partitionedCombinationDistance := by
  obtain ⟨c₁, C₁, hL⟩ := combination_distance
  obtain ⟨c₂, C₂, hI⟩ := AveragedGram.averagedGramBound_holds
  obtain ⟨c₃, hCThreeSpec⟩ := StackedCellFamilies.stacked_family_existence
  refine ⟨max c₁ (max c₂ c₃) + 1,
    max C₁ (max C₂ (100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5))),
    le_trans (by positivity) ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q q₁ smallModulus _ _ _ _ R₀ hN hR hM1 hQLeAux hq₁ hMulDet hτ hlAux hlLe hScaleInput
    hScaleAux24 hZcLeLogPow2 hEstimate31 hLogQLe11 hLogNonneg2 hR₀ hRegAux3 J ζ hζ B' Z hPrimeQ
  set K := max C₁ (max C₂ (100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5))) with hK
  set M : ℝ := (Fintype.card (GridParameters Φ β r) : ℝ) with hMDef
  have hE := hR.env
  have hLargeT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.prime_power_scale_of_bounds.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hLargeT
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hR1 := ScaleConditions2.mono ((le_max_left c₁ (max c₂ c₃)).trans (Nat.le_succ _)) hR
  have hBalanceTwo := ScaleConditions2.mono (((le_max_left c₂ c₃).trans (le_max_right _ _)).trans (Nat.le_succ _)) hR
  have hBalanceThree := ScaleConditions2.mono (((le_max_right c₂ c₃).trans (le_max_right _ _)).trans (Nat.le_succ _)) hR
  have hTPowLeQ3 : ∀ C' : ℝ, C' ≤ K → sc.T ^ C' * smallModulus ≤ Q := fun C' hC' =>
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hOneLeT hC') (Nat.cast_nonneg _)) hMulDet
  have hC1LeK : C₁ ≤ K := le_max_left _ _
  have hC2LeK : C₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hOneLeSqrtM : 1 ≤ Real.sqrt M := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  have hLowDigitSumNonneg : ∀ k, 0 ≤ PrimePowerApproximation.lowDigitSum sc k := fun k => ShearedNodeEstimates.NestedShiftDistance.low_digit_sum_nonneg sc k
  have h₀ : ∀ v : Fin 3, dist ((coordinateSetoid (some (threePoints v)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y
        (fun o => liftAdd (B' o) (Z o)) ⊞₂ partitionValue w.A.toEquivariantModel B')
      ((coordinateSetoid (some (threePoints v)) smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData)).Y Z ⊞₂ partitionValue w.A.toEquivariantModel B') ≤
      |C₁| * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt M := fun v =>
    (hL hN hR1 hQLeAux hq₁ (hTPowLeQ3 C₁ hC1LeK) hτ hlAux hlLe hZcLeLogPow2 hEstimate31 hLogQLe11 hLogNonneg2 J ζ hζ v B' Z hPrimeQ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (hLowDigitSumNonneg 6)) (Real.sqrt_nonneg _))
  have h₁ := (hI hN hBalanceTwo hQLeAux (hTPowLeQ3 C₂ hC2LeK) hEstimate31 hτ hlAux hScaleInput hScaleAux24 hLogQLe11 hR₀ hRegAux3 J B' Z hPrimeQ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) (hLowDigitSumNonneg 7)) hMNonneg)
  have hLogQ1Le : Real.log q₁ ≤ US := by
    have a1 := hR.hULower8
    have a2 := hR.hUAddLogLeUS
    have a3 := Real.log_nonneg hOneLeT
    have hTRootNonneg : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg hTPos.le _
    linarith only [hLogNonneg2, a1, a2, a3, hTRootNonneg]
  have hIR := hCThreeSpec (Q := Q) (smallModulus := smallModulus) hN hBalanceThree hScaleInput hLogQ1Le hR₀ J ζ hζ
  have hTLeH : sc.T ≤ h := by
    have a1 := hE.threshold_le_half
    exact le_trans (le_self_pow₀ hOneLeT (by omega)) a1
  have hhPos : 0 < h := lt_of_lt_of_le hTPos hTLeH
  have hOneLeRho : (1 : ℝ) ≤ shiftedLevelCount β r := by
    have := hN.one_le_r
    have : 1 ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; omega
    exact_mod_cast this
  have hScaledRhoPos : 0 < scaledHeight2 h * shiftedLevelCount β r := by
    unfold scaledHeight2
    positivity
  set t : ℝ≥0 := Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) with htDef
  have ht : 0 < t := Real.toNNReal_pos.mpr hScaledRhoPos
  have htReal : (t : ℝ) = scaledHeight2 h * shiftedLevelCount β r := Real.coe_toNNReal _ hScaledRhoPos.le
  have htT : sc.T ≤ (t : ℝ) := by
    rw [htReal]
    unfold scaledHeight2
    nlinarith only [hOneLeRho, hhPos, hTLeH]
  have hc := PrimePowerApproximation.chart_lift_dist_le (k := 3) (by norm_num) threePoints_injective admissiblePoint_threePoints ht
    (fun i => coordinateSetoid (some (threePoints i)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
    (fun i => coordinateSetoid (some (threePoints i)) smallModulus (StructuralData.stack fun x => (ζ x).toStructuralData))
    (fun p => liftAdd p.1 p.2) IsAdmissibleZeta.shiftAdd_isBalanced
    (mul_nonneg (mul_nonneg (abs_nonneg _) (hLowDigitSumNonneg 6)) (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hLowDigitSumNonneg 5)) (fun i => (hIR i).1) (fun i => (hIR i).2) hPrimeQ h₀ h₁
  have hMonoSixEight := ScaleLemmas3.low_digit_sum_mono hOneLeT (show 6 ≤ 8 by norm_num)
  have hFiveLeSixSum := ScaleLemmas3.low_digit_sum_mono hOneLeT (show 5 ≤ 6 by norm_num)
  have hMonoFiveEight := ScaleLemmas3.low_digit_sum_mono hOneLeT (show 5 ≤ 8 by norm_num)
  have hInvTLeLowDigitSum : 1 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hSqrtLowSeven : Real.sqrt (PrimePowerApproximation.lowDigitSum sc 7) ≤ PrimePowerApproximation.lowDigitSum sc 8 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos.le]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hSqrtLowSix : Real.sqrt (PrimePowerApproximation.lowDigitSum sc 6 * sc.T ^ (1 / 2000 : ℝ)) ≤ PrimePowerApproximation.lowDigitSum sc 8 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_add hTPos, Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos.le]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hInvTLeDigitSum : 1 / (t : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 6 := (one_div_le_one_div_of_le hTPos htT).trans hInvTLeLowDigitSum
  have hBNondegenerate : Uniform2 B' := (nondegenerate_pair_iff.1 hPrimeQ).1
  have hf : (1 : ℝ) ≤ 4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 := by
    have a := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := segmentDegree β r)
    have b : (1 : ℝ) ≤ segmentDegree β r + 1 := by
      have := (Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ segmentDegree β r)
      linarith only [this]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) (one_le_pow₀ hOneLeT)
  have hQCastPos : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hQLeModulus : (Q : ℝ) ≤ modulus7 := le_trans (le_mul_of_one_le_left hQCastPos.le hf) hQLeAux
  have hLogQLe : Real.log Q ≤ Real.log modulus7 := Real.log_le_log hQCastPos hQLeModulus
  have hBoxCard : (Fintype.card (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) : ℝ) = (Q : ℝ) ^ Fintype.card (GridParameters Φ β r) := by
    rw [Fintype.card_pi]
    push_cast [ZMod.card, Finset.prod_const, Finset.card_univ]
    rfl
  have hH : H B' ≤ M * Real.log Q := by
    have := ZeroEstimates.entropy_le_log_card hBNondegenerate.1
    rw [hBoxCard, Real.log_pow] at this
    exact this
  have hu0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos.le _
  have hPartitionNormSqLe : norm2 (partitionValue w.A.toEquivariantModel B') ^ 2 ≤ M * sc.T ^ (1 / 1000 : ℝ) := by
    rw [normFromZero_partitionElement_sq hBNondegenerate.1]
    refine hH.trans (mul_le_mul_of_nonneg_left ?_ hMNonneg)
    have := Real.log_nonneg (show (1 : ℝ) ≤ modulus7 from le_trans (by exact_mod_cast NeZero.one_le) hQLeModulus)
    linarith only [hLogQLe, hScaleAux24, this]
  have hu : Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) = sc.T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos.le]
    norm_num
  have hv1 : 1 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow hOneLeT (by norm_num)
  have hPartitionNormAddOneLe : norm2 (partitionValue w.A.toEquivariantModel B') + 1 ≤ 2 * (Real.sqrt M * sc.T ^ (1 / 2000 : ℝ)) := by
    have a : norm2 (partitionValue w.A.toEquivariantModel B') ≤ Real.sqrt M * sc.T ^ (1 / 2000 : ℝ) := by
      rw [← hu, ← Real.sqrt_mul hMNonneg]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hPartitionNormSqLe)
    have b : 1 ≤ Real.sqrt M * sc.T ^ (1 / 2000 : ℝ) := one_le_mul_of_one_le_of_one_le hOneLeSqrtM hv1
    linarith only [a, b]
  have hNormAddOneNonneg : 0 ≤ norm2 (partitionValue w.A.toEquivariantModel B') + 1 := by
    unfold AuxiliaryTheory.MetricCone.norm2
    positivity
  have hA : |C₁| * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt M + 4 * PrimePowerApproximation.lowDigitSum sc 5 + 1 / (t : ℝ) ≤
      (|C₁| + 5) * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt M := by
    have hSixSumLeMulSqrtM : PrimePowerApproximation.lowDigitSum sc 6 ≤ PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt M := le_mul_of_one_le_right (hLowDigitSumNonneg 6) hOneLeSqrtM
    linarith only [hSixSumLeMulSqrtM, hFiveLeSixSum, hInvTLeDigitSum]
  have hErrorProductLe : (|C₁| * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt M + 4 * PrimePowerApproximation.lowDigitSum sc 5 + 1 / (t : ℝ)) *
      (norm2 (partitionValue w.A.toEquivariantModel B') + 1) ≤
      (2 * (|C₁| + 5)) * M * (PrimePowerApproximation.lowDigitSum sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by
    have p0 : 0 ≤ (|C₁| + 5) * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt M :=
      mul_nonneg (mul_nonneg (by positivity) (hLowDigitSumNonneg 6)) (Real.sqrt_nonneg _)
    calc _ ≤ ((|C₁| + 5) * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt M) * (2 * (Real.sqrt M * sc.T ^ (1 / 2000 : ℝ))) :=
          mul_le_mul hA hPartitionNormAddOneLe hNormAddOneNonneg p0
      _ = 2 * (|C₁| + 5) * (Real.sqrt M * Real.sqrt M) * (PrimePowerApproximation.lowDigitSum sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hMNonneg]
  have hSqrtErrorProductLe : Real.sqrt ((|C₁| * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt M + 4 * PrimePowerApproximation.lowDigitSum sc 5 + 1 / (t : ℝ)) *
      (norm2 (partitionValue w.A.toEquivariantModel B') + 1)) ≤ Real.sqrt (2 * (|C₁| + 5)) * Real.sqrt M * PrimePowerApproximation.lowDigitSum sc 8 := by
    calc _ ≤ Real.sqrt ((2 * (|C₁| + 5)) * M * (PrimePowerApproximation.lowDigitSum sc 6 * sc.T ^ (1 / 2000 : ℝ))) := Real.sqrt_le_sqrt hErrorProductLe
      _ = Real.sqrt (2 * (|C₁| + 5)) * Real.sqrt M * Real.sqrt (PrimePowerApproximation.lowDigitSum sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by
          rw [Real.sqrt_mul (x := 2 * (|C₁| + 5) * M) (by positivity),
            Real.sqrt_mul (x := 2 * (|C₁| + 5)) (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hSqrtLowSix (by positivity)
  have he1 : Real.sqrt (|C₂| * PrimePowerApproximation.lowDigitSum sc 7 * M) ≤ Real.sqrt |C₂| * PrimePowerApproximation.lowDigitSum sc 8 * Real.sqrt M := by
    rw [Real.sqrt_mul (x := |C₂| * PrimePowerApproximation.lowDigitSum sc 7) (mul_nonneg (abs_nonneg _) (hLowDigitSumNonneg 7)),
      Real.sqrt_mul (x := |C₂|) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSqrtLowSeven (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have i0 : |C₁| * PrimePowerApproximation.lowDigitSum sc 6 * Real.sqrt M ≤ |C₁| * PrimePowerApproximation.lowDigitSum sc 8 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMonoSixEight (abs_nonneg _)) (Real.sqrt_nonneg _)
  have hEightSumLeMulSqrtM : PrimePowerApproximation.lowDigitSum sc 8 ≤ PrimePowerApproximation.lowDigitSum sc 8 * Real.sqrt M := le_mul_of_one_le_right (hLowDigitSumNonneg 8) hOneLeSqrtM
  have hConstantLeK : 100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5) ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hScaledConstantLe := mul_le_mul_of_nonneg_right hConstantLeK (mul_nonneg (hLowDigitSumNonneg 8) (Real.sqrt_nonneg M))
  refine hc.trans ?_
  linarith only [i0, he1, hSqrtErrorProductLe, hMonoFiveEight, hMonoSixEight, hInvTLeDigitSum, hEightSumLeMulSqrtM, hScaledConstantLe]

end ZetaTheory.SieveParams.PartitionedCombinationDistance
