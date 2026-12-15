/- Reading edition
Combines growth closure, quotient specialization, frame, pairing, covering and other
hypotheses to derive the combined bound for a lifted growth function.
-/

module

public import P.Vojta.E.ExplicitHeightBoundImplications
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection
public import P.Vojta.P.PlaceLogSumHeightMajorant
public import P.Vojta.E.EulerIdentityForMissingBlocks
public import P.Vojta.S.SummingLocalChartHeightBounds
public import P.Vojta.T.TruncatedCountFinitePlaceFormula
public import P.Vojta.A.AssembledLogJacobianBounds
public import P.Vojta.D.DerivationsDeterminedByTranscendenceBases

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitBoundsAndTwoVarietyInputs
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs ArithmeticCore.V.Vojta.Field

theorem sum_product_inputs_assembly (additionLawsExistIff : GrowthClosureProperties) (hFirstEstimate6 : QuotientHeightBoundOfLift) (hSecondEstimate4 : TangentBoundsOfLift)
    (hAuxPolynomial2 : BoundedQuotientSpecialization) (liftStage2 : SpecialisedHeightBoundOfLift) (frames : TangentBoundOfLocalEstimates)
    (quotientJacobian : QuotientJacobianOfTangentBound) (slot_optional_label_card_le : FrameHeightBoundOfLift) (systemException : SystemExceptionOfBoundaryException)
    (systemHeight : SystemHeightOfFrameBounds) (eval_pairing_cancels : UniformBoundsOfCompatibleLeads) (elimination5 : EliminationOfSystemHeight) (pairing_radical_bound : TupleHeightOfQuotientJacobian)
    (baseStep : PrimitiveSumOfTupleHeight) (homogeneousRelations3 : HomogeneousRelationsOfBoxEstimates) (mapHeight : MapHeightOfHomogeneousRelations)
    (homogeneousBound2 : HomogeneousBoundOfElimination) (specializedJacobian : SpecializedJacobianOfTangentBound) (cover : PeriodChartBoundOfBoxEstimates)
    (dualPeriodHeight : DualPeriodHeightOfChartBounds) (periodHeight : PeriodHeightOfDualBasisBound) : HeightBoundsOfTangentException := by
  intro G G' hGGood hStep hEvalMem
  obtain ⟨good, hG'⟩ := hGGood
  have hL := additionLawsExistIff G good
  have lift : ∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j] := hL.2.2.2.2.2.2.2.1
  have hIteratePowLe : ∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ jump2 G b := hL.2.2.2.2.2.2.2.2.1
  have top : ∀ i < 99, Lift G^[99 ^ i] G' := fun i hi =>
    ⟨(lift i (i + 1) (by omega)).1, fun b =>
      ((lift i (i + 1) (by omega)).2 b).trans ((hIteratePowLe (i + 1) (by omega) b).trans (by simpa using hG' b))⟩
  have above : ∀ i b, G b ≤ G^[99 ^ i] b := fun i b => by
    simpa using hL.2.2.2.1 1 (99 ^ i) b b (Nat.one_le_pow _ _ (by norm_num)) le_rfl
  have sz : ∀ i, Size2.BoxEstimates G^[99 ^ i] := fun i => hStep _ (above i)
  have hIterGood : ∀ i, TangentExceptionalBound G^[99 ^ i] := fun i => hEvalMem _ (above i)
  have hLift := hFirstEstimate6 _ _ (lift 1 2 (by norm_num))
  have hLiftAux := hSecondEstimate4 _ _ (lift 1 2 (by norm_num))
  have hFrame := frames SmallHeight.place_log_sum_le_sum_heights _ _ (lift 2 3 (by norm_num)) hLift hLiftAux (hIterGood 2)
  have hq3 := hFirstEstimate6 _ _ (lift 1 3 (by norm_num))
  have hLiftAux23 := quotientJacobian _ _ (lift 3 4 (by norm_num)) hq3 hFrame
  have hFrameLift := systemHeight CenteredGaussianCombinations.coordinate_zero_of_missing_block _ _ (lift 4 5 (by norm_num)) hLiftAux23
    (slot_optional_label_card_le _ _ (lift 1 4 (by norm_num))) (systemException _ _ (lift 1 4 (by norm_num)))
  have hFrameNext := elimination5 eval_pairing_cancels _ _ (lift 5 6 (by norm_num)) hFrameLift
  have hLiftStep2 := mapHeight _ _ (lift 5 6 (by norm_num)) (homogeneousRelations3 _ _ (lift 4 5 (by norm_num)) (sz 4))
  have hFrameSize := liftStage2 _ _ (lift 2 3 (by norm_num)) (sz 2) hLift
  have hLiftSize2 := specializedJacobian _ _ (lift 3 4 (by norm_num)) (sz 3) hFrameSize hFrame
  have hFrameTop := dualPeriodHeight importedCharts.height_bound_from_local_estimates importedCharts.trunc_count_properties _ _ (top 4 (by norm_num)) (sz 4)
    (hAuxPolynomial2 _ _ (lift 3 4 (by norm_num)) (sz 3)) (cover _ _ (lift 3 4 (by norm_num)) (sz 3)) hLiftSize2
  exact ⟨frames SmallHeight.place_log_sum_le_sum_heights _ _ (top 2 (by norm_num)) hLift hLiftAux (hIterGood 2), elimination5 eval_pairing_cancels _ _ (top 5 (by norm_num)) hFrameLift,
    pairing_radical_bound _ _ (top 4 (by norm_num)) hLiftAux23, baseStep _ _ (top 5 (by norm_num)) (pairing_radical_bound _ _ (lift 4 5 (by norm_num)) hLiftAux23),
    homogeneousBound2 _ _ (top 6 (by norm_num)) hLiftStep2 hFrameNext, periodHeight LogJacobianBounds.finite_dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis G' hFrameTop⟩

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitBoundsAndTwoVarietyInputs
