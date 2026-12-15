/- Reading edition
Chains the component estimates into the main count, then a uniform bound, a conductor
count, an asymptotic statement, and finally the positive-density conclusion under the
stated hypotheses.
-/

module
public import P.Consequences.S.SieveEulerProductSpecifications
public import P.Consequences.T.TateReductionAndConductorSpecifications
public import P.Consequences.C.CorollaryReductionSteps

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open StatementData ArithmeticResults.DiscriminantCounting

theorem main_count_of_components {C₁ C₂ : ℕ → ℕ} (h₁ : LargeHeightCountFamily C₁)
    (h₂ : ConductorCountFamily C₂) (hZeroCoeffCount : ZeroCoefficientCountBound) (hSupportInput2 : DistinctPrimePowerBound) (hSieveAux : TruncatedLatticeFiniteness)
    (hDiscFactorization : DiscriminantFactorizationIdentities) (hPointwiseSieve : PointwiseSieveTruncationBound) (hSieveEstimate : FixedIndexSieveSumEstimate)
    (hPrimitiveReduction : SieveTailPrimitiveReduction) (hLargeQuotient : LargeQuotientCountFromPairBounds) (hTailCount : TailCountFromPrimitiveReduction) (hTailWeight : TailWeightFromPrimitiveReduction)
    (hCountFromBounds : TruncatedCountFromSieveBounds) : TruncatedConductorCountEstimate C₁ C₂ :=
  hCountFromBounds hPointwiseSieve hSieveEstimate hSieveAux (hTailWeight hPrimitiveReduction hSupportInput2) C₁ C₂
    (hTailCount hPrimitiveReduction C₁ C₂ (hLargeQuotient hDiscFactorization hZeroCoeffCount C₁ C₂ h₁ h₂))

theorem uniform_count_bound_assembly (h₁ : ExplicitLargeHeightCountReduction) (h₂ : ExplicitConductorCountReduction)
    (hTruncatedCount : ∀ C₁ C₂, LargeHeightCountFamily C₁ → ConductorCountFamily C₂ → TruncatedConductorCountEstimate C₁ C₂)
    (hZeroCoeffCount : ZeroCoefficientCountBound) (hVolumeScaling : DiscriminantVolumeScaling) (hCoeff : EulerProductApproximation) (hLargeACount : LargeACountFromAxisAndTailBounds)
    (hCountFromBounds : CountEstimateFromEulerProduct) : ConditionalModelCountFamily :=
  fun K C hK hC => hCountFromBounds hCoeff hVolumeScaling _ _ (h₂ K C hK hC) (hLargeACount hZeroCoeffCount _ (h₁ K C hK hC))
    (hTruncatedCount _ _ (h₁ K C hK hC) (h₂ K C hK hC))

theorem conductor_count_bound (h : ConditionalModelCountFamily)
    (hAssumption4 : IsStableAtTwoAndThree shortLocalConductorExponent) (hImageAux6 : ConductorBoundedClassBijection) :
    ConditionalClassCountFamily := by
  intro K C hK hC n X hX
  obtain ⟨hfin, hb⟩ := h K C hK hC shortLocalConductorExponent hAssumption4 n X hX
  have himage := (hImageAux6 X).image_eq
  refine ⟨himage ▸ hfin.image _, ?_⟩
  rw [← himage, (hImageAux6 X).injOn.ncard_image]
  exact hb

theorem asymptotic_of_conductor_bound (h : ConditionalClassCountFamily) : ConditionalClassCountPowerSaving := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := abc_family_of_abc hA
  obtain ⟨C, hC⟩ := count_family_of_hypothesis hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨explicitCountingErrorBound (largeHeightCountConstant K C) (augmentedCountingBound (largeHeightCountConstant K C)) n, fun X hX => ?_⟩
  obtain ⟨hfin, hb⟩ := h K C hK hC n X hX
  refine ⟨hfin, hb.trans ?_⟩
  gcongr

theorem positive_density_conclusion (h : ConditionalClassCountPowerSaving) (hPos : EulerProductConvergenceAndPositivity)
    (hAssumption4 : IsStableAtTwoAndThree shortLocalConductorExponent) (hContradiction : CountConclusionFromPositiveConstant) :
    ConditionalClassCountAsymptotic :=
  fun hA hC => hContradiction (hPos shortLocalConductorExponent hAssumption4).2 (h hA hC)

end ArithmeticResults.ConductorCount2
