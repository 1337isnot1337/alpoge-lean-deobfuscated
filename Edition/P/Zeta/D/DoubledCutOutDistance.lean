/- Reading edition
Bounds the distance between a doubled cut-out of a combined shifted approximant and the
paired approximant sum by the low digit sum at level three.
-/

module
public import P.Zeta.M.MixingStepHypotheses
public import P.Zeta.M.MixingStepAuxiliaryEstimates
public import P.Zeta.C.CrossEnergyGramLowerBound
public import P.Zeta.R.ReflectionInvarianceOfApproximant
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Zeta.M.ModulusChangeForApproximants
public import P.Zeta.I.IndependentFixedBoxAssociativity
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Auxiliary.C.CATZeroGeodesicInterpolationPart2
public import P.Auxiliary.B.BoxMidpointGramIdentities
public import P.PrimeCoordinates.C.CutOutWeightProjections
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.S.ScalingParameterInequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

set_option maxHeartbeats 800000 in
theorem cut_out_double_dist_le (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam)
    {approxQGPrime : CellStableFamily w sc q ((1 - lam) • g')} {approxQPrimeG : CellStableFamily w sc q' ((1 - lam) • g)}
    {approxQPrimeGPrime : CellStableFamily w sc q' ((1 - lam) • g')} {approxQG : CellStableFamily w sc q ((1 - lam) • g)}
    (hApproxQGPrime : PrimePowerApproximation.CellApproximationBounds approxQGPrime) (hApproxQPrimeG : PrimePowerApproximation.CellApproximationBounds approxQPrimeG) (hApproxQPrimeGPrime : PrimePowerApproximation.CellApproximationBounds approxQPrimeGPrime) (hApproxQG : PrimePowerApproximation.CellApproximationBounds approxQG)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (cut2 w.A.toEquivariantModel 2 (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ approxQPrimeG.Y X' ⊞₂
        (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel X'))
      (approxQPrimeGPrime.Y X' ⊞₂ approxQG.Y Z) ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
  classical
  have hT := H.prime_power_scale_of_bounds
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  obtain ⟨hTwoLeE, hETwoLeOne, hEThree⟩ := MixingAux.low_digit_sum_bounds hT
  have he1 : sc.e ≤ 1 / sc.T := by
    refine hT.2.2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hZNondegenerate : Uniform2 Z := Uniform2.toPaired (E' := X') hIndep
  have hX' : Uniform2 X' := Uniform2.snd (E := Z) hIndep
  have hI : Indep Z X' := Uniform2.linear_independent_of_cover hIndep
  obtain ⟨Q, hQNonneg, hqLeQ, hLogQ, hQLe⟩ :=
    MixingAux.exists_scale_above_modulus hHundredLeT H.width_params_exist (Nat.pos_of_ne_zero (NeZero.ne q)) H.log_q_le
  haveI : NeZero Q := ⟨hQNonneg.ne'⟩
  have hScaledWeights : w.VanishingWeights sc Q ((1 - lam) • g') :=
    ((H.exists_good_modulus _ (MixingAux.isDecreasingProfile_smul3 H.toBoundedStep.2.2.1 _) (MixingAux.is_band_constant_smul H.tiles.2.2.1 _)
      (MixingAux.scaled_gPrime_le_top H)).1 Q hLogQ hQLe).some
  have hTopWeights : w.VanishingWeights sc Q top := ((H.exists_good_modulus top H.toBoundedStep.2.2.2 H.tiles.2.2.2 (fun _ _ => le_rfl)).1 Q hLogQ hQLe).some
  have hA := MixingAux.crossEnergy_self_le_of_dominated hT hTopWeights (MixingAux.isDecreasingProfile_smul3 H.toBoundedStep.2.2.1 (1 - lam)).1
    (MixingAux.scaled_gPrime_le_top H)
  have hB := MixingAux.crossEnergy_self_le_of_dominated hT hTopWeights (MixingAux.isDecreasingProfile_smul3 H.toBoundedStep.2.1 (1 - lam)).1
    (MixingAux.scaled_g_le_top H)
  have hForNondegeneratePair : ∀ V : SampleDomain → ZMod q × ZMod q', Uniform2 V →
      Uniform2 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => (MixingAux.nondegenerate_shift_split (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV).1
  have hfst : ∀ V : SampleDomain → ZMod q × ZMod q', Uniform2 V → Uniform2 fun o => (V o).1 :=
    fun V hV => Uniform2.toPaired (E' := fun o => (V o).2) hV
  have hsnd : ∀ V : SampleDomain → ZMod q × ZMod q', Uniform2 V → Uniform2 fun o => (V o).2 :=
    fun V hV => Uniform2.snd (E := fun o => (V o).1) hV
  let diffFamily : StructuralData w (ZMod q × ZMod q') :=
    approxQGPrime.toStructuralData.comap2 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) hForNondegeneratePair
  let shearedFiltration : StructuralData w (ZMod q × ZMod q') := add diffFamily (approxQPrimeG.toStructuralData.comap2 Prod.snd hsnd)
  let scaledFstFamily : StructuralData w (ZMod q × ZMod q') := (approxQG.toStructuralData.comap2 Prod.fst hfst).smul 2
  let scaledDiffFamily : StructuralData w (ZMod q × ZMod q') := diffFamily.smul 2
  have hN1 : ControlledApprox shearedFiltration scaledDiffFamily (Real.sqrt (crossEnergy sc.n ((1 - lam) • g') ((1 - lam) • g') +
      crossEnergy sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T)) := fun V hV =>
    (le_abs_self _).trans (Real.abs_le_sqrt
      (MixingAux.dist_sum_double_sq_le hApproxQGPrime hApproxQPrimeG (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV))
  have hN2 : ControlledApprox shearedFiltration scaledFstFamily (Real.sqrt (crossEnergy sc.n ((1 - lam) • g') ((1 - lam) • g') +
      crossEnergy sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * PrimePowerApproximation.lowDigitSum sc 2)) := fun V hV =>
    (le_abs_self _).trans (Real.abs_le_sqrt
      (MixingAux.dist_sum_double_approx_sq_le H hApproxQGPrime hApproxQPrimeG hApproxQG (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV))
  have s1 := ControlledApprox.doubleReweightAndCut 2 Prod.fst Prod.snd hN1 (pair2 Z X') hIndep
  have s2 := ControlledApprox.doubleReweightAndCut 2 Prod.fst Prod.snd hN2 (pair2 Z X') hIndep
  have hShearedEval : (doubleReweightAndCut 2 Prod.fst Prod.snd shearedFiltration).Y (pair2 Z X') =
      cut2 w.A.toEquivariantModel 2 (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ approxQPrimeG.Y X' ⊞₂
        (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel X') := rfl
  have hScaledFstEval : (doubleReweightAndCut 2 Prod.fst Prod.snd scaledFstFamily).Y (pair2 Z X') = (2 : ℝ≥0) • approxQG.Y Z :=
    (regularize_Y_eq_of_split (w := w) 2 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) scaledFstFamily (pair2 Z X')
      hIndep hI (x := (2 : ℝ≥0) • approxQG.Y Z) (x' := 0) (TowerApproximation.fixed_smul (approxQG.fix Z hZNondegenerate) 2) (zero_fixedByStabilizer2 _)
      (by rw [Filtration2.degree_smul, approxQG.mean Z hZNondegenerate, mul_zero]) zero_firstMoment (by rw [AuxiliaryTheory.MetricCone.box_zero]; rfl)).trans rfl
  have hScaledDiffEval : (doubleReweightAndCut 2 Prod.fst Prod.snd scaledDiffFamily).Y (pair2 Z X') =
      (2 : ℝ≥0) • (doubleReweightAndCut 1 Prod.fst Prod.snd diffFamily).Y (pair2 Z X') := by
    have h := regularize_smul (w := w) 1 2 (by norm_num) Prod.fst Prod.snd diffFamily (pair2 Z X') hIndep
    rwa [mul_one] at h
  have eA : (doubleReweightAndCut 1 Prod.fst Prod.snd diffFamily).Y (pair2 Z X') =
      cut2 w.A.toEquivariantModel 1 (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X') := rfl
  have h3 := MixingAux.cut_out_shifted_dist_le H hqLeQ hQLe hScaledWeights hApproxQGPrime hApproxQPrimeGPrime hIndep
  rw [← eA] at h3
  rw [← hShearedEval]
  have hXAbsLe := abs_le.mp (hApproxQPrimeGPrime.norm_sq_eq_weighted_step_sum X' hX')
  have ny := abs_le.mp (hApproxQG.norm_sq_eq_weighted_step_sum Z hZNondegenerate)
  have hx2 := sq_nonneg (norm2 (approxQPrimeGPrime.Y X'))
  have hy2 := sq_nonneg (norm2 (approxQG.Y Z))
  have hOneDivTNonneg : 0 ≤ 1 / sc.T := by positivity
  have hOneDivTLeOne : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos]; linarith
  have hTwoDivT : 2 / sc.T = 2 * (1 / sc.T) := by ring
  have hSixDivT : 6 / sc.T = 6 * (1 / sc.T) := by ring
  have hEightDivT : 8 / sc.T = 8 * (1 / sc.T) := by ring
  have hDivTwoHundred : 200 / sc.T = 200 * (1 / sc.T) := by ring
  have hS0 : 0 ≤ crossEnergy sc.n ((1 - lam) • g') ((1 - lam) • g') +
      crossEnergy sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T := by linarith [hXAbsLe.2, ny.2]
  have he0 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 2 := Real.rpow_nonneg hTPos.le _
  have hRadicandNonneg : 0 ≤ crossEnergy sc.n ((1 - lam) • g') ((1 - lam) • g') +
      crossEnergy sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * PrimePowerApproximation.lowDigitSum sc 2 := by linarith
  have d1 : dist ((doubleReweightAndCut 2 Prod.fst Prod.snd shearedFiltration).Y (pair2 Z X')) ((2 : ℝ≥0) • approxQPrimeGPrime.Y X') ≤
      Real.sqrt (crossEnergy sc.n ((1 - lam) • g') ((1 - lam) • g') +
        crossEnergy sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) +
        2 * (PrimePowerApproximation.lowDigitSum sc 2 + (2 / sc.T + 100 * sc.e)) := by
    have hs : dist ((doubleReweightAndCut 2 Prod.fst Prod.snd scaledDiffFamily).Y (pair2 Z X')) ((2 : ℝ≥0) • approxQPrimeGPrime.Y X') ≤
        2 * (PrimePowerApproximation.lowDigitSum sc 2 + (2 / sc.T + 100 * sc.e)) := by
      rw [hScaledDiffEval, MetricCone.dist_smul_smul2]
      push_cast
      linarith [h3]
    linarith [dist_triangle ((doubleReweightAndCut 2 Prod.fst Prod.snd shearedFiltration).Y (pair2 Z X'))
      ((doubleReweightAndCut 2 Prod.fst Prod.snd scaledDiffFamily).Y (pair2 Z X')) ((2 : ℝ≥0) • approxQPrimeGPrime.Y X'), s1]
  have d2 : dist ((doubleReweightAndCut 2 Prod.fst Prod.snd shearedFiltration).Y (pair2 Z X')) ((2 : ℝ≥0) • approxQG.Y Z) ≤
      Real.sqrt (crossEnergy sc.n ((1 - lam) • g') ((1 - lam) • g') +
        crossEnergy sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * PrimePowerApproximation.lowDigitSum sc 2) := by
    rw [← hScaledFstEval]
    exact s2
  have hxy : pairing2 (approxQPrimeGPrime.Y X') (approxQG.Y Z) = 0 := by
    rw [inner_comm]
    exact MixingAux.gram_eq_zero_of_indep3 approxQG approxQPrimeGPrime hZNondegenerate hX' hI
  have d3 : 4 * (crossEnergy sc.n ((1 - lam) • g') ((1 - lam) • g') +
      crossEnergy sc.n ((1 - lam) • g) ((1 - lam) • g)) - 8 / sc.T ≤
      dist ((2 : ℝ≥0) • approxQPrimeGPrime.Y X') ((2 : ℝ≥0) • approxQG.Y Z) ^ 2 := by
    rw [MetricCone.dist_smul_smul2, mul_pow, dist_sq_eq_norm_sq_sub_inner, hxy]
    push_cast
    linarith [hXAbsLe.1, ny.1]
  have hmid : approxQPrimeGPrime.Y X' ⊞₂ approxQG.Y Z = CompleteCATZeroSpace.mid ((2 : ℝ≥0) • approxQPrimeGPrime.Y X') ((2 : ℝ≥0) • approxQG.Y Z) := by
    rw [mid_eq_half_smul_box, ← smul_box, smul_smul]
    norm_num
  have hApproxNormBound := CompleteCATZeroSpace.dist_mid_sq_le ((2 : ℝ≥0) • approxQPrimeGPrime.Y X') ((2 : ℝ≥0) • approxQG.Y Z)
    ((doubleReweightAndCut 2 Prod.fst Prod.snd shearedFiltration).Y (pair2 Z X'))
  rw [← hmid] at hApproxNormBound
  have hs1 : (1 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hss : (sc.T ^ (1 / 2000 : ℝ)) ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hr0 : 0 ≤ Real.sqrt (crossEnergy sc.n ((1 - lam) • g') ((1 - lam) • g') +
      crossEnergy sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) := Real.sqrt_nonneg _
  have hSqSqrtS0 := Real.sq_sqrt hS0
  have hSqSqrtS20 := Real.sq_sqrt hRadicandNonneg
  have hSqrtBound : Real.sqrt (crossEnergy sc.n ((1 - lam) • g') ((1 - lam) • g') +
      crossEnergy sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) ≤ 2 * sc.T ^ (1 / 2000 : ℝ) := by
    by_contra hc
    push_neg at hc
    have h4 := mul_self_lt_mul_self (by positivity) hc
    have h5 : (1 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := one_le_mul_of_one_le_of_one_le hs1 hs1
    have hTwoDivT2 : 2 / sc.T = 2 * (1 / sc.T) := by ring
    nlinarith
  have he1 : sc.e ≤ 1 / sc.T := by
    refine hT.2.2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hDistApproxNonneg : 0 ≤ dist ((doubleReweightAndCut 2 Prod.fst Prod.snd shearedFiltration).Y (pair2 Z X')) ((2 : ℝ≥0) • approxQPrimeGPrime.Y X') := dist_nonneg
  have hDistNormNonneg : 0 ≤ dist ((doubleReweightAndCut 2 Prod.fst Prod.snd shearedFiltration).Y (pair2 Z X')) ((2 : ℝ≥0) • approxQG.Y Z) := dist_nonneg
  have D1 := mul_self_le_mul_self hDistApproxNonneg d1
  have D2 := mul_self_le_mul_self hDistNormNonneg d2
  have hDigitSumAddNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 2 + (2 / sc.T + 100 * sc.e) := by
    linarith [dist_nonneg (x := (doubleReweightAndCut 1 Prod.fst Prod.snd diffFamily).Y (pair2 Z X')) (y := approxQPrimeGPrime.Y X')]
  have hδ2 : PrimePowerApproximation.lowDigitSum sc 2 + (2 / sc.T + 100 * sc.e) ≤ 2 * PrimePowerApproximation.lowDigitSum sc 2 := by linarith
  have hDeltaMulRLe := mul_le_mul hδ2 hSqrtBound hr0 (by positivity)
  have hDeltaSqLe := mul_le_mul hδ2 hδ2 hDigitSumAddNonneg (by positivity)
  have hLowDigitSumSqLe : PrimePowerApproximation.lowDigitSum sc 2 * PrimePowerApproximation.lowDigitSum sc 2 ≤ PrimePowerApproximation.lowDigitSum sc 2 * sc.T ^ (1 / 2000 : ℝ) :=
    mul_le_mul_of_nonneg_left (hETwoLeOne.trans hs1) he0
  have hLowDigitSumLeMul : PrimePowerApproximation.lowDigitSum sc 2 ≤ PrimePowerApproximation.lowDigitSum sc 2 * sc.T ^ (1 / 2000 : ℝ) := le_mul_of_one_le_right he0 hs1
  have hD : dist ((doubleReweightAndCut 2 Prod.fst Prod.snd shearedFiltration).Y (pair2 Z X')) (approxQPrimeGPrime.Y X' ⊞₂ approxQG.Y Z) ^ 2 ≤
      PrimePowerApproximation.lowDigitSum sc 3 ^ 2 := by
    linarith
  have hLowThreeNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 3 := Real.rpow_nonneg hTPos.le _
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self hLowThreeNonneg hc
  nlinarith [hD]

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
