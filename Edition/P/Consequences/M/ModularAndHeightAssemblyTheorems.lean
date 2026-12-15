/- Reading edition
Combines abc-type inequalities, cusp form coefficient and derivative bounds, period lower
bounds, and torsion height estimates into assembled curve size, height, and final main
statements.
-/

module
public import P.Consequences.E.ExplicitArithmeticCorollaryStatements

@[expose] public section

namespace ArithmeticResults

open StatementData Real

theorem one_le_of_natural_inequality_at {ε : ℝ} {K : ℕ} (h : AbcInequalityAt ε K) : (1 : ℝ) ≤ K := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have h2 := h 1 1 2 one_pos one_pos (Nat.coprime_one_left 1) rfl
    rw [hK] at h2
    norm_num at h2
  · exact_mod_cast hK

theorem primitive_radical_power_bound_one_fiftieth (hInt : AbcBoundImpliesGcdScaledBound) (hGcdRadical : GcdScaledAbcImpliesRadicalPowerBound) {K : ℕ → ℕ}
    (hK : ∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) : PrimitiveRadicalPowerBound (1 / 50) (K 49) := by
  have hK49 : AbcInequalityAt (1 / 50) (K 49) := by
    have := hK 49
    norm_num at this ⊢
    exact this
  exact hGcdRadical _ _ (by norm_num) (by norm_num) (one_le_of_natural_inequality_at hK49) (hInt _ _ hK49)

theorem cusp_form_coefficient_bound_assembly (hDiv : ExplicitDivisorCountBound3) (hStripInput : StripBoundOfDivisorCount)
    (hPetersson : PeterssonBoundOfStripAndTail) (hParseval4 : StripParsevalFormula) (hTailContr : CuspFormNormCosetDecompositionAndBound)
    (hTruncMass : TruncatedMassStripBound) : PeterssonBoundWithConstant explicitPeterssonConstant :=
  hPetersson _ _ (hStripInput _ hParseval4 hDiv) hTailContr hTruncMass hDiv

theorem modular_degree_period_bound_assembly (hLP : ExplicitWeightTwelvePair) (hCentralValue2 : TranslateCountOfLogInequalities)
    (hAuxiliary6 : SingleTranslateBoundOfDiskEstimates) (hPeriodStep : PairedTranslateBoundOfSingle) (hSt : PeriodClassBoundOfPairedTranslates)
    (hPeriodClass : PeriodMultiplierOfPeriodClassBound) (hCircleBound2 : CircleBoundOfModularDomination) (hSeriesRel : IntegralSeriesRelationBound) (hDiskEst : MeromorphicDiskEstimate)
    (hTranslate7 : TranslateBoundOfPolynomialRelation) (hMinLevelDvd : GammaOneSeparatingFunctionExists) (hCosetLower2 : GammaOneCosetLowerBound)
    (hRecipY : ReciprocalYTranslationProperties) (hNegInvExp : eichlerNegInverseYIntegralExpansion) (hE : EichlerPeriodStatement) (hPeriodTransfer : boundedGammaZeroPeriodTransfer) :
    GammaZeroPeriodMultiplierBound explicitPeriodMultiplierConstant :=
  hPeriodClass _ (hSt _ (hPeriodStep _ (hAuxiliary6 weightTwelvePairConstant (by unfold weightTwelvePairConstant; norm_num) hCircleBound2 hSeriesRel hLP hDiskEst hTranslate7
    hCentralValue2)) hMinLevelDvd hCosetLower2 hRecipY hNegInvExp hE) hPeriodTransfer hE

theorem modular_height_bound_assembly (hMainAssembly : DegreeBoundOfPeriodsAndPetersson) (hPeriodMult : GammaZeroPeriodMultiplierBound explicitPeriodMultiplierConstant)
    (hPetersson : PeterssonBoundWithConstant explicitPeterssonConstant) (hWeierL : WeierstrassLFunction)
    (hCoeff : WeierstrassCoefficientBound) (hFiberDegree : fiberDegreeCovolumeBound) (hCovolume3 : PeriodCovolumeLowerBound) :
    InvariantWeightedDegreeBound explicitDegreeBoundConstant :=
  hMainAssembly _ _ hWeierL hCoeff hPeriodMult hFiberDegree hPetersson hCovolume3

theorem curve_size_radical_assembly (hLevelDegree : LevelDegreeBoundOfAuxiliaryBounds)
    (hPeriodMult : GammaZeroPeriodMultiplierBound explicitPeriodMultiplierConstant) (hPetersson : PeterssonBoundWithConstant explicitPeterssonConstant)
    (hInput48 : ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
      CurveSizeRadicalBound (sizeConstant2 K))
    (hWeierL : WeierstrassLFunction) (hCoeff : WeierstrassCoefficientBound) (hRadDvdLevel : weightedRadicalDividesLevel)
    (hFiberDegree : fiberDegreeCovolumeBound) (hCovolume3 : PeriodCovolumeLowerBound) : NaturalAbcImpliesLevelDegreeBound := fun K hK =>
  hLevelDegree _ _ _ hWeierL hCoeff hRadDvdLevel hPeriodMult hFiberDegree hPetersson hCovolume3 (hInput48 K hK)

theorem derivative_coefficient_bound_assembly (hSectionsEq : InvGammaGrowthStatement) (hStripBound2 : CuspDecayStatement)
    (hStripGrowth2 : LFunctionGrowthStatement) (hZeroFree2 : NearOneBoundStatement) (hFricke : NearOneLevelStatement)
    (hCB : DerivativeBoundStatement) (hDiv : ExplicitDivisorCountBound3) (hPetersson : PeterssonBoundWithConstant explicitPeterssonConstant)
    (hGrowth25 : CuspFormMellinContinuation) (hParseval4 : StripParsevalFormula) (hTailContr : CuspFormNormCosetDecompositionAndBound) (hSlashCov : SlashIntegralChangeOfVariables) :
    DerivativeAtOneBound derivativeConstValue :=
  hCB _ _ _ (hStripGrowth2 _ _ hGrowth25 (hStripBound2 _ hParseval4 hTailContr hSlashCov hPetersson) hSectionsEq) hZeroFree2
    (hFricke _ hGrowth25 hDiv hSectionsEq)

theorem period_lower_bound_assembly (hCS : PeriodDerivativeStatement) (hCB : DerivativeAtOneBound derivativeConstValue)
    (hWeierL : WeierstrassLFunction) (hCoeff : WeierstrassCoefficientBound) (hRealPeriod5 : RealPeriodLowerBound)
    (hLatticePeriod2 : LatticePeriodLowerBound) : PeriodDerivativeBound periodDerivativeConst :=
  hCS _ hWeierL hCoeff hCB hRealPeriod5 hLatticePeriod2

theorem main_height_torsion_assembly (hSM : ShortModelComparisonFromScaleBound) (hRegFromHeight : RegulatorBoundFromHeightInputs)
    (hLevelDeriv : LevelDerivativeBoundFromInputs) (hNB : CentralNumeratorBoundFromInputs) (hLevelBasis : LevelBasisBoundFromDerivativeBound)
    (hSmallPrime5 : SmallPrimeStatement) (hCB : DerivativeAtOneBound derivativeConstValue)
    (hPeriodMult : GammaZeroPeriodMultiplierBound explicitPeriodMultiplierConstant)
    (hRealPeriod : ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → PeriodLowerBound (periodConstant K))
    (hHeightLower : ∀ K : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → CanonicalHeightLowerBound (heightConstant K))
    (hTorsionCard : ∀ K : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → TorsionCardBound (torsionCardConstant K))
    (hInt : AbcBoundImpliesGcdScaledBound) (hGcdRadical : GcdScaledAbcImpliesRadicalPowerBound) (scalingEquiv : MinimalModelCommonScaleBound)
    (hHeightConv2 : CanonicalHeightConvergence) (hParallelogram5 : CanonicalHeightParallelogram) (hReducedBasis2 : ReducedBasisProductBound)
    (hWeierL : WeierstrassLFunction) (hCoeff : WeierstrassCoefficientBound) (hTraceBounds5 : primeTraceReductionBounds)
    (hRadDvdLevel : weightedRadicalDividesLevel) (hEichlerId : CentralValueEichlerPeriodIdentity) (hRealPeriod5 : RealPeriodLowerBound) :
    AbcImpliesLevelAndRegulatorBounds := by
  intro K hK
  have hS := primitive_radical_power_bound_one_fiftieth hInt hGcdRadical hK
  have hLatticePeriod2 := hSM scalingEquiv hHeightConv2
  have hL : CanonicalHeightLowerBound (1 / (heightDenominator (K 49) : ℝ)) := hHeightLower _ hS
  have hRegBound2 : InvariantLogPowerRegulatorBound (explicitRegulatorConstant K) := hRegFromHeight _ _ hLatticePeriod2 hParallelogram5 hL hReducedBasis2
  have hA : LevelDerivativeRegulatorBound (explicitLevelDerivativeConstant K) :=
    hLevelDeriv _ _ _ _ _ hWeierL hCoeff hRadDvdLevel hCB (hRealPeriod K hK) hLatticePeriod2 (hTorsionCard _ hS) hRegBound2
  exact ⟨hA, hNB _ _ _ _ hWeierL hCoeff hTraceBounds5 hRadDvdLevel hPeriodMult hEichlerId hSmallPrime5 hCB (hRealPeriod K hK),
    hLevelBasis _ _ _ hA hRealPeriod5 hLatticePeriod2 hParallelogram5 hL hReducedBasis2, hRegBound2⟩

theorem alternate_height_torsion_assembly (hSM : ShortModelComparisonFromScaleBound) (hRegFromHeight : RegulatorBoundFromHeightInputs)
    (hSB : MixedRadicalLevelBoundsFromInputs) (hRegulator2 : RegulatorBasisBoundFromHeightInputs)
    (hSmallPrime5 : SmallPrimeStatement) (hCB : DerivativeAtOneBound derivativeConstValue)
    (hPeriodMult : GammaZeroPeriodMultiplierBound explicitPeriodMultiplierConstant)
    (hRealPeriod : ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → PeriodLowerBound (periodConstant K))
    (hHeightLower : ∀ K : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → CanonicalHeightLowerBound (heightConstant K))
    (hTorsionCard : ∀ K : ℕ, PrimitiveRadicalPowerBound (1 / 50) K → TorsionCardBound (torsionCardConstant K))
    (hInt : AbcBoundImpliesGcdScaledBound) (hGcdRadical : GcdScaledAbcImpliesRadicalPowerBound) (scalingEquiv : MinimalModelCommonScaleBound)
    (hHeightConv2 : CanonicalHeightConvergence) (hParallelogram5 : CanonicalHeightParallelogram) (hReducedBasis2 : ReducedBasisProductBound)
    (hWeierL : WeierstrassLFunction) (hCoeff : WeierstrassCoefficientBound) (hTraceBounds5 : primeTraceReductionBounds)
    (hRadDvdLevel : weightedRadicalDividesLevel) (hEichlerId : CentralValueEichlerPeriodIdentity) : AbcImpliesMixedAndBasisBounds := by
  intro K hK
  have hS := primitive_radical_power_bound_one_fiftieth hInt hGcdRadical hK
  have hLatticePeriod2 := hSM scalingEquiv hHeightConv2
  have hL : CanonicalHeightLowerBound (1 / (heightDenominator (K 49) : ℝ)) := hHeightLower _ hS
  have hRegBound2 : InvariantLogPowerRegulatorBound (explicitRegulatorConstant K) := hRegFromHeight _ _ hLatticePeriod2 hParallelogram5 hL hReducedBasis2
  exact ⟨hSB _ _ _ _ _ _ _ hWeierL hCoeff hTraceBounds5 hRadDvdLevel hPeriodMult hEichlerId hSmallPrime5 hCB (hRealPeriod K hK) hLatticePeriod2
    (hTorsionCard _ hS) hRegBound2, hRegulator2 _ _ hLatticePeriod2 hParallelogram5 hL hReducedBasis2⟩

theorem final_main_theorem_assembly (hCA : RadicalBoundsFromLevelAndModularity)
    (hAbcLevelDeg : NaturalAbcImpliesLevelDegreeBound) (hGenHeight : AbcImpliesLevelAndRegulatorBounds) (hPeriodPair4 : CompatiblePeriodPairExists)
    (hWeierL : WeierstrassLFunction) (hCoeffBound33 : MinimalLevelOfFrickeEigenform) (hRadDvdLevel : weightedRadicalDividesLevel)
    (hMinLevelDvd : MinimalLevelDividesWeightedRadicalMul) : AbcModularityImpliesRadicalBounds := fun K hK hMod =>
  hCA _ _ hPeriodPair4 hWeierL hCoeffBound33 hRadDvdLevel hMinLevelDvd (hAbcLevelDeg K hK) (hGenHeight K hK).1 hMod

end ArithmeticResults
