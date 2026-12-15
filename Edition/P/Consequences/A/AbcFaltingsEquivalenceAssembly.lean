/- Reading edition
Assembles period integrability, lattice, radical and invariant estimates into conditional
implications, culminating in the equivalence between abc and an integral Faltings height
conductor bound.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem complex_period_lower_bound2 (hInt : ComplexPeriodIntegrability) (hSetAux : ComplexLowerBoundOfIntegrability) : ComplexPeriodLowerBound :=
  hSetAux hInt

theorem real_period_lower_bound (hInt : RealPeriodIntegrability) (hSetAux : RealLowerBoundOfIntegrability) :
    RealPeriodLowerBound :=
  hSetAux hInt

theorem lattice_period_lower_bound2 (exponentialPolynomialHeight : EvenEisensteinRecurrence) (hMinimal : PeriodBoundOfEisensteinRecurrence) :
    LatticePeriodLowerBound :=
  hMinimal exponentialPolynomialHeight

theorem period_covolume_lower_bound2 (exponentialPolynomialHeight : EvenEisensteinRecurrence) (hMinimal : PeriodBoundOfEisensteinRecurrence)
    (hCases4 : CovolumeBoundOfPeriodBound) : PeriodCovolumeLowerBound :=
  hCases4 (hMinimal exponentialPolynomialHeight)

theorem abc_implies_integral_curve_bounds2 (hPeriodIntegrability : ComplexPeriodIntegrability) (hComplexLower : ComplexLowerBoundOfIntegrability)
    (hBoundInput2 : RealPeriodIntegrability) (hBoundOfInput : RealLowerBoundOfIntegrability) (exponentialPolynomialHeight : EvenEisensteinRecurrence)
    (hMinimal : PeriodBoundOfEisensteinRecurrence) (hDiv : DivisorCountPowerBound) (hRepr2 : AbcImpliesInvariantBound)
    (hEffectiveHeight : IntegralBoundsOfInvariantBound) : AbcImpliesIntegralCurveBounds :=
  fun habc ↦ hEffectiveHeight (hComplexLower hPeriodIntegrability) (hBoundOfInput hBoundInput2) (hMinimal exponentialPolynomialHeight) hDiv (hRepr2 habc)

theorem faltings_height_upper_comparison (hPeriodIntegrability : ComplexPeriodIntegrability) (hComplexLower : ComplexLowerBoundOfIntegrability)
    (hComp : FaltingsComparisonOfPeriodLower) : FaltingsHeightUpperComparison :=
  hComp (hComplexLower hPeriodIntegrability)

theorem pointwise_abc_curve_height_bound (hScale2 : LocalMinimalScaleBound) (hCount4 : LocalScaleImpliesRadicalOrderBound)
    (hSumSpec3 : GlobalInvariantHeightComparisons) (hEstimateAux8 : ExceptionalJDiscriminantBound) (codim_bound_aux : DiscriminantJLocalCorrectionBound)
    (hSplitData : CurveHeightBoundOfLocalEstimates) : PointwiseAbcCurveHeightBound :=
  hSplitData (hCount4 hScale2) hSumSpec3 hEstimateAux8 codim_bound_aux

theorem uniform_abc_implies_curve_bounds (hPeriodIntegrability : ComplexPeriodIntegrability) (hComplexLower : ComplexLowerBoundOfIntegrability)
    (hComp : FaltingsComparisonOfPeriodLower) (hScale2 : LocalMinimalScaleBound) (hCount4 : LocalScaleImpliesRadicalOrderBound)
    (hSumSpec3 : GlobalInvariantHeightComparisons) (hEstimateAux8 : ExceptionalJDiscriminantBound) (codim_bound_aux : DiscriminantJLocalCorrectionBound)
    (hSplitData : CurveHeightBoundOfLocalEstimates) (hEffectiveHeight : UniformCurveBoundsOfComparisons) : UniformAbcImpliesCurveBounds :=
  (hEffectiveHeight (pointwise_abc_curve_height_bound hScale2 hCount4 hSumSpec3 hEstimateAux8 codim_bound_aux hSplitData)
    (faltings_height_upper_comparison hPeriodIntegrability hComplexLower hComp)).1

theorem sharp_abc_implies_sharp_bounds (hPeriodIntegrability : ComplexPeriodIntegrability) (hComplexLower : ComplexLowerBoundOfIntegrability)
    (hComp : FaltingsComparisonOfPeriodLower) (hScale2 : LocalMinimalScaleBound) (hCount4 : LocalScaleImpliesRadicalOrderBound)
    (hSumSpec3 : GlobalInvariantHeightComparisons) (hEstimateAux8 : ExceptionalJDiscriminantBound) (codim_bound_aux : DiscriminantJLocalCorrectionBound)
    (hSplitData : CurveHeightBoundOfLocalEstimates) (hEffectiveHeight : UniformCurveBoundsOfComparisons) : SharpAbcImpliesSharpCurveBounds :=
  (hEffectiveHeight (pointwise_abc_curve_height_bound hScale2 hCount4 hSumSpec3 hEstimateAux8 codim_bound_aux hSplitData)
    (faltings_height_upper_comparison hPeriodIntegrability hComplexLower hComp)).2

theorem explicit_abc_faltings_bound2 (hPeriodIntegrability : ComplexPeriodIntegrability) (hComplexLower : ComplexLowerBoundOfIntegrability)
    (hInt : AbcBoundImpliesGcdScaledBound) (hBound10 : GcdScaledAbcImpliesRadicalPowerBound) (hScale2 : MinimalModelCommonScaleBound)
    (hApprox : RadicalPowerImpliesInvariantPower) (hTop : ExplicitFaltingsOfInvariantEstimate) : ExplicitAbcFaltingsBound :=
  hTop (hComplexLower hPeriodIntegrability) fun ε K hε hε' hK h ↦
    hApprox ε K hε hε' hK hScale2 (hBound10 ε K hε hε' hK (hInt ε K h))

theorem integral_faltings_implies_abc (hPeriodIntegrability : ComplexPeriodIntegrability) (hComplexLower : ComplexLowerBoundOfIntegrability)
    (hComparisonInput2 : ComplexPeriodUpperBound) (hRepr2 : InvariantBoundOfFaltingsBound) (hEstimate32 : AbcTripleMinimalCurveExists)
    (hPrelim4 : AbcOfTripleCurveAndInvariantBound) : IntegralFaltingsBoundImpliesAbc :=
  fun h ↦ hPrelim4 hEstimate32 (hRepr2 (hComplexLower hPeriodIntegrability) hComparisonInput2 h)

theorem abc_iff_integral_faltings (carryDigits : AbcImpliesIntegralCurveBounds) (hFricke : IntegralFaltingsBoundImpliesAbc) :
    AbcConjecture ↔ IntegralFaltingsConductorBound :=
  ⟨fun h ↦ (carryDigits h).1, hFricke⟩

theorem complex_period_eq_covolume (hFiniteFibre : WeierstrassPFiberDescription) (hCases4 : PeriodCovolumeOfPFibers) :
    ComplexPeriodEqualsCovolume :=
  hCases4 hFiniteFibre

theorem disc_j_height_upper_comparison (hPeriodIntegrability : ComplexPeriodIntegrability) (hComplexLower : ComplexLowerBoundOfIntegrability)
    (hComparisonInput2 : ComplexPeriodUpperBound) (hComp : JHeightComparisonOfPeriodBounds) : DiscriminantJHeightUpperComparison :=
  hComp (hComplexLower hPeriodIntegrability) hComparisonInput2

end ArithmeticResults
