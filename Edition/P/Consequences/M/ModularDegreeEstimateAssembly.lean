/- Reading edition
Combines cusp form integrals, modular translate counts, period multipliers and covolume
estimates to derive modular bounds under Szpiro or abc hypotheses.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem strip_estimate_of_divisor_bound (hParseval3 : StripParsevalFormula) (hDiv : DivisorCountPowerBound)
    (hStripInterp : StripInterpolationOfParseval) : CuspFormStripIntegralPowerBound :=
  hStripInterp hParseval3 hDiv

theorem cusp_integral_of_strip_and_slash (hParseval3 : StripParsevalFormula) (hSlashChange3 : SlashIntegralChangeOfVariables) (hTailContraction : TailContractionOfStripFormula) :
    CuspFormNormCosetDecompositionAndBound :=
  hTailContraction hParseval3 hSlashChange3

theorem cover_estimate_of_congruence_count (hSlashChange3 : SlashIntegralChangeOfVariables) (hResidueCount : ShortLatticeVectorsInResidueClass) (hEichler : StripBoundOfChangeOfVariables)
    (hTruncatedBounds : ShortVectorBoundImpliesIntegralEstimate) : TruncatedMassStripBound :=
  hTruncatedBounds hResidueCount (hEichler hSlashChange3)

theorem cusp_size_level_power_bound (hSlashChange3 : SlashIntegralChangeOfVariables) (hParseval3 : StripParsevalFormula) (hDiv : DivisorCountPowerBound)
    (hStripInterp : StripInterpolationOfParseval) (hTailContraction : TailContractionOfStripFormula) (hResidueCount : ShortLatticeVectorsInResidueClass) (hEichler : StripBoundOfChangeOfVariables)
    (hTruncatedBounds : ShortVectorBoundImpliesIntegralEstimate) (hMassBound7 : MassBoundOfStripEstimates) : peterssonNormBoundOfCoefficients :=
  hMassBound7 (strip_estimate_of_divisor_bound hParseval3 hDiv hStripInterp) (cusp_integral_of_strip_and_slash hParseval3 hSlashChange3 hTailContraction)
    (cover_estimate_of_congruence_count hSlashChange3 hResidueCount hEichler hTruncatedBounds) hDiv

theorem fibre_degree_covolume_bound (hEichlerPeriod : EichlerPeriodStatement) (hSlashChange3 : SlashIntegralChangeOfVariables)
    (hParseval3 : StripParsevalFormula) (hTailContraction : TailContractionOfStripFormula) (hAuxInput9 : MultiplicityOpennessOfEichler) (hMultBoundary : MultiplicityBoundaryOfEichler)
    (hFiberArea : HolomorphicFiberAreaFormula) (hCombined14 : LatticePeriodizationIntegralBounds) (hAnalyticRank : PeriodDegreeBoundOfAreaFormula) :
    fiberDegreeCovolumeBound :=
  hAnalyticRank hEichlerPeriod (hAuxInput9 hEichlerPeriod) (hMultBoundary hEichlerPeriod) hFiberArea hCombined14 (cusp_integral_of_strip_and_slash hParseval3 hSlashChange3 hTailContraction)

theorem fibre_bound_of_area_estimates (hEichlerPeriod : EichlerPeriodStatement) (hSlashChange3 : SlashIntegralChangeOfVariables)
    (hParseval3 : StripParsevalFormula) (hTailContraction : TailContractionOfStripFormula) (hAuxInput9 : MultiplicityOpennessOfEichler) (hMultBoundary : MultiplicityBoundaryOfEichler)
    (hFiberArea : HolomorphicFiberAreaFormula) (hCombined14 : LatticePeriodizationIntegralBounds) (hAnalyticRank : PeriodDegreeBoundOfAreaFormula)
    (hModelEstimate2 : PeriodEstimateOfDegreeBound) : fiberDegreeCovolumeIdentity :=
  hModelEstimate2 hEichlerPeriod hFiberArea hCombined14 (cusp_integral_of_strip_and_slash hParseval3 hSlashChange3 hTailContraction)
    (fibre_degree_covolume_bound hEichlerPeriod hSlashChange3 hParseval3 hTailContraction hAuxInput9 hMultBoundary hFiberArea hCombined14 hAnalyticRank)

theorem weighted_radical_dvd_level (hTraceReduction3 : primeTraceReductionBounds) (hDegree13 : PrimeLevelTraceInvariance)
    (hLevelDvd2 : LevelDivisibilityOfTrace) (hRecInput : SquareDivisibilityOfTrace) (hLevelCriterion : LevelCriterionOfPrimeBounds) :
    weightedRadicalDividesLevel :=
  hLevelCriterion hTraceReduction3 (hLevelDvd2 hDegree13) (hRecInput hDegree13 (hLevelDvd2 hDegree13))

theorem gamma1_period_multiplier_le_sixty (hEichlerPeriod : EichlerPeriodStatement) (hCosetPerm : PrimePowerCosetPermutation) (hTraceReduction3 : primeTraceReductionBounds)
    (hPeriodReduction2 : PeriodReductionOfCosetPermutation) : boundedGammaZeroPeriodTransfer :=
  hPeriodReduction2 hEichlerPeriod hCosetPerm hTraceReduction3

theorem modular_translate_count_of_aux (hCircleBound : CircleBoundOfModularDomination) (hSeriesBound : IntegralSeriesRelationBound)
    (hCountableZeros : EisensteinCountableZeros) (hDiskEstimate : MeromorphicDiskEstimate) (hTranslateBound2 : TranslateBoundOfPolynomialRelation)
    (hClassCount : ModularPowerSeriesIndependence) : ModularTranslateCountBound2 :=
  hClassCount hCircleBound hSeriesBound hCountableZeros hDiskEstimate hTranslateBound2

theorem translate_estimate_of_count_bound (hClassCount : ModularTranslateCountBound2) (hOrbitBound2 : PairedModularOrbitBound) :
    PairedModularTranslateCountBound :=
  hOrbitBound2 hClassCount

theorem gamma1_estimate_of_eisenstein_data (hEisensteinQExp : RestrictedEisensteinIntegralQExp) (hGammaOneEisenstein : GammaOneEisensteinCharacterization)
    (hQuotientCriterion : EisensteinQuotientCriterion) : GammaOneSeparatingFunctionExists :=
  hQuotientCriterion hEisensteinQExp hGammaOneEisenstein

theorem period_class_count_of_modular_data (hClassCount : ModularTranslateCountBound2) (hOrbitBound2 : PairedModularOrbitBound)
    (hEisensteinQExp : RestrictedEisensteinIntegralQExp) (hGammaOneEisenstein : GammaOneEisensteinCharacterization) (hQuotientCriterion : EisensteinQuotientCriterion)
    (hCosetLower : GammaOneCosetLowerBound) (hReciprocalY : ReciprocalYTranslationProperties) (hNegInvExpansion : eichlerNegInverseYIntegralExpansion) (hEichlerPeriod : EichlerPeriodStatement)
    (hClassBound2 : PeriodClassCountOfTranslateBounds) : PeriodClassCountBound :=
  hClassBound2 (translate_estimate_of_count_bound hClassCount hOrbitBound2) (gamma1_estimate_of_eisenstein_data hEisensteinQExp hGammaOneEisenstein hQuotientCriterion)
    hCosetLower hReciprocalY hNegInvExpansion hEichlerPeriod

theorem period_multiplier_of_class_count (hClassBound2 : PeriodClassCountBound) (hPeriodReduction2 : boundedGammaZeroPeriodTransfer)
    (hEichlerPeriod : EichlerPeriodStatement) (hLogPeriod3 : PeriodModularSymbolBound) : logarithmicPeriodMultiplierBound :=
  hLogPeriod3 hClassBound2 hPeriodReduction2 hEichlerPeriod

theorem modular_bound_of_szpiro_invariants (hWeierstrassL3 : WeierstrassLFunction) (hFrameLipschitz2 : WeierstrassCoefficientBound)
    (hLevelCriterion : weightedRadicalDividesLevel) (hLogPeriod3 : logarithmicPeriodMultiplierBound) (hAnalyticRank : fiberDegreeCovolumeBound)
    (hMassBound7 : peterssonNormBoundOfCoefficients) (hFiberArea : PeriodCovolumeLowerBound) (hSzpiroConsequence : SzpiroInvariantBound)
    (hAssembly3 : InvariantSizeBoundOfJointEstimates) : modularDegreeUpperBound :=
  hAssembly3 hWeierstrassL3 hFrameLipschitz2 hLevelCriterion hLogPeriod3 hAnalyticRank hMassBound7 hFiberArea hSzpiroConsequence

theorem modular_bound_of_abc_invariants (hWeierstrassL3 : WeierstrassLFunction) (hFrameLipschitz2 : WeierstrassCoefficientBound)
    (hLevelCriterion : weightedRadicalDividesLevel) (hLogPeriod3 : logarithmicPeriodMultiplierBound) (hAnalyticRank : fiberDegreeCovolumeBound)
    (hMassBound7 : peterssonNormBoundOfCoefficients) (hFiberArea : PeriodCovolumeLowerBound) (hSzpiroConsequence : AbcImpliesInvariantBound)
    (hAssembly3 : InvariantSizeBoundOfJointEstimates) : modularDegreeBoundOfAbc :=
  fun habc ↦
    modular_bound_of_szpiro_invariants hWeierstrassL3 hFrameLipschitz2 hLevelCriterion hLogPeriod3 hAnalyticRank hMassBound7 hFiberArea (hSzpiroConsequence habc) hAssembly3

end ArithmeticResults
