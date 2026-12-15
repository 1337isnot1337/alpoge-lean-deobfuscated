/- Reading edition
Combines analytic growth estimates, period bounds, canonical height inequalities and basis
reduction to derive conditional elliptic L-series bounds and small spanning families.
-/

module
public import P.Consequences.E.EllipticLSeriesPeriodBoundStatements

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem uniform_slash_cusp_decay_of_estimates (hParseval2 : StripParsevalFormula) (hTailContract2 : CuspFormNormCosetDecompositionAndBound) (hSlashChange : SlashIntegralChangeOfVariables)
    (hPeterssonBound : peterssonNormBoundOfCoefficients) (hAuxDecay : AuxiliaryBoundsImplySlashCuspDecay) : UniformSlashCuspDecay :=
  hAuxDecay hParseval2 hTailContract2 hSlashChange hPeterssonBound

theorem strip_bound_of_mellin_and_estimates (hMellin2 : CuspFormMellinContinuation) (hParseval2 : StripParsevalFormula)
    (hTailContract2 : CuspFormNormCosetDecompositionAndBound) (hSlashChange : SlashIntegralChangeOfVariables) (hPeterssonBound : peterssonNormBoundOfCoefficients) (hAuxDecay : AuxiliaryBoundsImplySlashCuspDecay)
    (hInv : ReciprocalGammaStripBound) (hMellinDecay : MellinAndDecayImplyStripBound) : LSeriesVerticalStripBound :=
  hMellinDecay hMellin2 (uniform_slash_cusp_decay_of_estimates hParseval2 hTailContract2 hSlashChange hPeterssonBound hAuxDecay) hInv

theorem fricke_growth_of_mellin_and_divisors (hMellin2 : CuspFormMellinContinuation) (hDiv : DivisorCountPowerBound)
    (hFricke : MellinDivisorBoundsImplyFrickeGrowth) : FrickeNearOneGrowthBound :=
  hFricke hMellin2 hDiv

theorem derivative_bound_of_analytic_inputs (hMellin2 : CuspFormMellinContinuation) (hParseval2 : StripParsevalFormula) (hTailContract2 : CuspFormNormCosetDecompositionAndBound)
    (hSlashChange : SlashIntegralChangeOfVariables) (hPeterssonBound : peterssonNormBoundOfCoefficients) (hAuxDecay : AuxiliaryBoundsImplySlashCuspDecay) (hInv : ReciprocalGammaStripBound)
    (hMellinDecay : MellinAndDecayImplyStripBound) (hCountInput5 : ZeroFreeNearOneGrowthBound) (hDiv : DivisorCountPowerBound)
    (hFricke : MellinDivisorBoundsImplyFrickeGrowth) (hCover21 : GrowthBoundsImplyDerivativeBound) : LSeriesDerivativeAtOneBound :=
  hCover21 (strip_bound_of_mellin_and_estimates hMellin2 hParseval2 hTailContract2 hSlashChange hPeterssonBound hAuxDecay hInv hMellinDecay) hCountInput5
    (fricke_growth_of_mellin_and_divisors hMellin2 hDiv hFricke)

theorem central_identity_of_mellin_and_eichler (hMellin2 : CuspFormMellinContinuation) (hEichler3 : EichlerPeriodStatement)
    (hRealPeriod : MellinEichlerImplyCentralIdentity) : CentralValueEichlerPeriodIdentity :=
  hRealPeriod hMellin2 hEichler3

theorem short_model_of_scale_and_convergence (hMin : MinimalModelCommonScaleBound) (hHeightConv : CanonicalHeightConvergence) (hShortModel2 : ShortModelReductionOfScaleBound) :
    HeightPreservingShortModelReduction :=
  hShortModel2 hMin hHeightConv

theorem regulator_bound_of_height_and_basis (hMin : MinimalModelCommonScaleBound) (hHeightConv : CanonicalHeightConvergence)
    (hShortModel2 : ShortModelReductionOfScaleBound) (hLatticeInput : CanonicalHeightParallelogram) (hHeightLower : CanonicalHeightLowerBound2)
    (hReducedBasis : ReducedBasisProductBound) (hRegulatorBasis : RegulatorLowerBoundOfBasisReduction) : RegulatorInvariantSizeLowerBound :=
  hRegulatorBasis (short_model_of_scale_and_convergence hMin hHeightConv hShortModel2) hLatticeInput hHeightLower hReducedBasis

theorem central_period_ratio_of_inputs (hWeierstrassL : WeierstrassLFunction) (hFrameLipschitz : WeierstrassCoefficientBound)
    (hTraceBounds4 : primeTraceReductionBounds) (hRadicalDvd3 : weightedRadicalDividesLevel) (hLogPeriod2 : logarithmicPeriodMultiplierBound) (hMellin2 : CuspFormMellinContinuation)
    (hEichler3 : EichlerPeriodStatement) (hPeriodAux3 : MellinEichlerImplyCentralIdentity) (hSmallPrime4 : SmallPrimeNotDividingLevel)
    (hParseval2 : StripParsevalFormula) (hTailContract2 : CuspFormNormCosetDecompositionAndBound) (hSlashChange : SlashIntegralChangeOfVariables) (hPeterssonBound : peterssonNormBoundOfCoefficients)
    (hAuxDecay : AuxiliaryBoundsImplySlashCuspDecay) (hInv : ReciprocalGammaStripBound) (hMellinDecay : MellinAndDecayImplyStripBound)
    (hCountInput5 : ZeroFreeNearOneGrowthBound) (hDiv : DivisorCountPowerBound) (hFricke : MellinDivisorBoundsImplyFrickeGrowth)
    (hCover21 : GrowthBoundsImplyDerivativeBound) (hPeriodOfAbc : PeriodConductorLowerBounds) (hCentralValue2 : CentralPeriodRatioBoundAssembly) :
    CentralPeriodRatioDivisorBound :=
  hCentralValue2 hWeierstrassL hFrameLipschitz hTraceBounds4 hRadicalDvd3 hLogPeriod2 (central_identity_of_mellin_and_eichler hMellin2 hEichler3 hPeriodAux3) hSmallPrime4
    (derivative_bound_of_analytic_inputs hMellin2 hParseval2 hTailContract2 hSlashChange hPeterssonBound hAuxDecay hInv hMellinDecay hCountInput5 hDiv hFricke hCover21) hPeriodOfAbc

theorem derivative_regulator_bound_of_inputs (hWeierstrassL : WeierstrassLFunction) (hFrameLipschitz : WeierstrassCoefficientBound)
    (hRadicalDvd3 : weightedRadicalDividesLevel) (hMellin2 : CuspFormMellinContinuation) (hParseval2 : StripParsevalFormula) (hTailContract2 : CuspFormNormCosetDecompositionAndBound)
    (hSlashChange : SlashIntegralChangeOfVariables) (hPeterssonBound : peterssonNormBoundOfCoefficients) (hAuxDecay : AuxiliaryBoundsImplySlashCuspDecay) (hInv : ReciprocalGammaStripBound)
    (hMellinDecay : MellinAndDecayImplyStripBound) (hCountInput5 : ZeroFreeNearOneGrowthBound) (hDiv : DivisorCountPowerBound)
    (hFricke : MellinDivisorBoundsImplyFrickeGrowth) (hCover21 : GrowthBoundsImplyDerivativeBound) (hPeriodOfAbc : PeriodConductorLowerBounds)
    (hMin : MinimalModelCommonScaleBound) (hHeightConv : CanonicalHeightConvergence) (hShortModel2 : ShortModelReductionOfScaleBound)
    (hTorsionCard : UniformTorsionCardBound) (hLatticeInput : CanonicalHeightParallelogram) (hHeightLower : CanonicalHeightLowerBound2)
    (hReducedBasis : ReducedBasisProductBound) (hRegulatorBasis : RegulatorLowerBoundOfBasisReduction) (hGenHeight : DerivativeRegulatorBoundAssembly) : LDerivativePeriodRegulatorBound :=
  hGenHeight hWeierstrassL hFrameLipschitz hRadicalDvd3
    (derivative_bound_of_analytic_inputs hMellin2 hParseval2 hTailContract2 hSlashChange hPeterssonBound hAuxDecay hInv hMellinDecay hCountInput5 hDiv hFricke hCover21) hPeriodOfAbc
    (short_model_of_scale_and_convergence hMin hHeightConv hShortModel2) hTorsionCard
    (regulator_bound_of_height_and_basis hMin hHeightConv hShortModel2 hLatticeInput hHeightLower hReducedBasis hRegulatorBasis)

theorem small_spanning_family_of_inputs (hWeierstrassL : WeierstrassLFunction) (hFrameLipschitz : WeierstrassCoefficientBound)
    (hRadicalDvd3 : weightedRadicalDividesLevel) (hMellin2 : CuspFormMellinContinuation) (hParseval2 : StripParsevalFormula) (hTailContract2 : CuspFormNormCosetDecompositionAndBound)
    (hSlashChange : SlashIntegralChangeOfVariables) (hPeterssonBound : peterssonNormBoundOfCoefficients) (hAuxDecay : AuxiliaryBoundsImplySlashCuspDecay) (hInv : ReciprocalGammaStripBound)
    (hMellinDecay : MellinAndDecayImplyStripBound) (hCountInput5 : ZeroFreeNearOneGrowthBound) (hDiv : DivisorCountPowerBound)
    (hFricke : MellinDivisorBoundsImplyFrickeGrowth) (hCover21 : GrowthBoundsImplyDerivativeBound) (hPeriodOfAbc : PeriodConductorLowerBounds)
    (hMin : MinimalModelCommonScaleBound) (hHeightConv : CanonicalHeightConvergence) (hShortModel2 : ShortModelReductionOfScaleBound)
    (hTorsionCard : UniformTorsionCardBound) (hLatticeInput : CanonicalHeightParallelogram) (hHeightLower : CanonicalHeightLowerBound2)
    (hReducedBasis : ReducedBasisProductBound) (hRegulatorBasis : RegulatorLowerBoundOfBasisReduction) (hGenHeight : DerivativeRegulatorBoundAssembly)
    (hRealPeriod2 : RealPeriodLowerBound) (hSmallGen : SmallGeneratorsOfRegulatorBound) : SmallHeightSpanningFamilyBound :=
  hSmallGen
    (derivative_regulator_bound_of_inputs hWeierstrassL hFrameLipschitz hRadicalDvd3 hMellin2 hParseval2 hTailContract2 hSlashChange hPeterssonBound hAuxDecay hInv hMellinDecay hCountInput5 hDiv
      hFricke hCover21 hPeriodOfAbc hMin hHeightConv hShortModel2 hTorsionCard hLatticeInput hHeightLower hReducedBasis hRegulatorBasis hGenHeight)
    hRealPeriod2 (short_model_of_scale_and_convergence hMin hHeightConv hShortModel2) hLatticeInput hHeightLower hReducedBasis

theorem abc_implies_elliptic_lseries_bounds2 (hWeierstrassL : WeierstrassLFunction) (hFrameLipschitz : WeierstrassCoefficientBound)
    (hTraceBounds4 : primeTraceReductionBounds) (hRadicalDvd3 : weightedRadicalDividesLevel) (hLogPeriod2 : logarithmicPeriodMultiplierBound) (hMellin2 : CuspFormMellinContinuation)
    (hEichler3 : EichlerPeriodStatement) (hPeriodAux3 : MellinEichlerImplyCentralIdentity) (hSmallPrime4 : SmallPrimeNotDividingLevel)
    (hParseval2 : StripParsevalFormula) (hTailContract2 : CuspFormNormCosetDecompositionAndBound) (hSlashChange : SlashIntegralChangeOfVariables) (hPeterssonBound : peterssonNormBoundOfCoefficients)
    (hAuxDecay : AuxiliaryBoundsImplySlashCuspDecay) (hInv : ReciprocalGammaStripBound) (hMellinDecay : MellinAndDecayImplyStripBound)
    (hCountInput5 : ZeroFreeNearOneGrowthBound) (hDiv : DivisorCountPowerBound) (hFricke : MellinDivisorBoundsImplyFrickeGrowth)
    (hCover21 : GrowthBoundsImplyDerivativeBound) (hCentralValue2 : CentralPeriodRatioBoundAssembly) (hMin : MinimalModelCommonScaleBound)
    (hHeightConv : CanonicalHeightConvergence) (hShortModel2 : ShortModelReductionOfScaleBound) (hLatticeInput : CanonicalHeightParallelogram) (hReducedBasis : ReducedBasisProductBound)
    (hRegulatorBasis : RegulatorLowerBoundOfBasisReduction) (hGenHeight : DerivativeRegulatorBoundAssembly) (hRealPeriod2 : RealPeriodLowerBound)
    (hSmallGen : SmallGeneratorsOfRegulatorBound) (hPeriodOfAbc : ExplicitEstimateStatements → PeriodConductorLowerBounds) (hHeightLower : ExplicitEstimateStatements → CanonicalHeightLowerBound2)
    (hTorsionCard : ExplicitEstimateStatements → UniformTorsionCardBound) : AbcImpliesEllipticLSeriesBounds := fun habc ↦
  ⟨derivative_regulator_bound_of_inputs hWeierstrassL hFrameLipschitz hRadicalDvd3 hMellin2 hParseval2 hTailContract2 hSlashChange hPeterssonBound hAuxDecay hInv hMellinDecay hCountInput5 hDiv
      hFricke hCover21 (hPeriodOfAbc habc) hMin hHeightConv hShortModel2 (hTorsionCard habc) hLatticeInput (hHeightLower habc) hReducedBasis hRegulatorBasis hGenHeight,
    central_period_ratio_of_inputs hWeierstrassL hFrameLipschitz hTraceBounds4 hRadicalDvd3 hLogPeriod2 hMellin2 hEichler3 hPeriodAux3 hSmallPrime4 hParseval2 hTailContract2
      hSlashChange hPeterssonBound hAuxDecay hInv hMellinDecay hCountInput5 hDiv hFricke hCover21 (hPeriodOfAbc habc) hCentralValue2,
    small_spanning_family_of_inputs hWeierstrassL hFrameLipschitz hRadicalDvd3 hMellin2 hParseval2 hTailContract2 hSlashChange hPeterssonBound hAuxDecay hInv hMellinDecay hCountInput5
      hDiv hFricke hCover21 (hPeriodOfAbc habc) hMin hHeightConv hShortModel2 (hTorsionCard habc) hLatticeInput (hHeightLower habc) hReducedBasis hRegulatorBasis hGenHeight
      hRealPeriod2 hSmallGen,
    regulator_bound_of_height_and_basis hMin hHeightConv hShortModel2 hLatticeInput (hHeightLower habc) hReducedBasis hRegulatorBasis⟩

theorem derivative_period_bound_of_inputs (hWeierstrassL : WeierstrassLFunction) (hFrameLipschitz : WeierstrassCoefficientBound)
    (hMellin2 : CuspFormMellinContinuation) (hParseval2 : StripParsevalFormula) (hTailContract2 : CuspFormNormCosetDecompositionAndBound) (hSlashChange : SlashIntegralChangeOfVariables)
    (hPeterssonBound : peterssonNormBoundOfCoefficients) (hAuxDecay : AuxiliaryBoundsImplySlashCuspDecay) (hInv : ReciprocalGammaStripBound)
    (hMellinDecay : MellinAndDecayImplyStripBound) (hCountInput5 : ZeroFreeNearOneGrowthBound) (hDiv : DivisorCountPowerBound)
    (hFricke : MellinDivisorBoundsImplyFrickeGrowth) (hCover21 : GrowthBoundsImplyDerivativeBound) (hRealPeriod2 : RealPeriodLowerBound)
    (hLatticePeriod : LatticePeriodLowerBound) (hStep83 : LSeriesDerivativePeriodReduction) : LSeriesDerivativePeriodBound :=
  hStep83 hWeierstrassL hFrameLipschitz
    (derivative_bound_of_analytic_inputs hMellin2 hParseval2 hTailContract2 hSlashChange hPeterssonBound hAuxDecay hInv hMellinDecay hCountInput5 hDiv hFricke hCover21) hRealPeriod2
    hLatticePeriod

theorem reduced_basis_of_height_inputs (hMin : MinimalModelCommonScaleBound) (hHeightConv : CanonicalHeightConvergence)
    (hShortModel2 : ShortModelReductionOfScaleBound) (hLatticeInput : CanonicalHeightParallelogram) (hHeightLower : CanonicalHeightLowerBound2)
    (hReducedBasis : ReducedBasisProductBound) (hSmallGen : ReducedBasisReduction) : ReducedMordellWeilBasisExists :=
  hSmallGen (short_model_of_scale_and_convergence hMin hHeightConv hShortModel2) hLatticeInput hHeightLower hReducedBasis

end ArithmeticResults
