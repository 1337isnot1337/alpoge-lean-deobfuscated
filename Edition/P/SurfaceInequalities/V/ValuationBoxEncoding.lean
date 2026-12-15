/- Reading edition
States that the thirty-one implication steps of the valuation toolkit together yield the
full bundle of valuation estimates under the four background hypotheses.
-/

import P.SurfaceInequalities.V.ValuationBoxStatements

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open ValuedFunctionFields

theorem box_estimates_of_inputs (h1 : AbsValueToValuationStep) (h2 : GaussNormStep) (h3 : GaussExtensionStep) (h4 : TraceValuationStep) (h5 : TraceRecurrenceAndAnnihilation2) (hNodalStep : TracePowerBoundStep)
    (h7 : TracePolynomialStep) (hValuationPower2 : FrameOrderPropertiesReduction) (hTraceEvalSum : TraceEvalSumStep) (hPowerTrace : PowerTraceDegreeStep) (hResidueSum3 : ResidueSumStep)
    (h12 : TracePolynomialIdentitiesReduction) (h13 : PairingDerivativeStep) (hTracePairing2 : TracePairingStep) (hTransfer65 : NormHomogeneityReduction) (hUpperGauss : UpperGaussBoundStep)
    (hLowerGauss : LowerGaussBoundStep) (hIntegrality8 : IntegralityCriterionStep) (hLocalIntegrality2 : LocalIntegralityStep) (hCriticalPoint : CriticalPointStep) (h21 : RootDerivativeBoundReduction)
    (hAlgDerivation : AlgebraicDerivationStep) (h23 : ShiftChainConditionReduction) (hPartialFraction : PartialFractionStep) (hResidueNorm : ResidueNormBoundStep) (hParentTree : ParentTreeStep) (hImplicitChart : ImplicitChartStep)
    (hPairingEdge : PairingEdgeStep) (hPairingSmall : PairingSmallStep) (hDeterminantSup : DeterminantSupStep) (h31 : DeterminantLevelStep) :
    FunctionFieldInputs → DerivationLiftProperty → GluingAndGenusBound.AlgebraicValuationExtension → GluingAndGenusBound.FrameDifferentOrder → BoxEstimates := fun c p e d =>
  have init3 : AbsValueIsValuation := h1
  have polyData2 : GaussNormProperties2 := h2
  have polyBound : GaussValuationExtension2 := h3 e polyData2
  have evalSpec : TracePowerValuationBound := h4 e
  have hPrevStep : TraceRecurrenceAndAnnihilation := h5
  have sum_induced_powers_eq_induced_ker : ValuationBoundOfPowerTraces := hNodalStep hPrevStep
  have tracePolynomial : TracePolynomialDegreeBound := h7 c
  have exists_sum_bound : FrameOrderProperties := hValuationPower2 c d
  have growth6 : TracePolynomialEvalSum := hTraceEvalSum c exists_sum_bound tracePolynomial
  have homogeneousChartPolynomial : PowerTraceDegreeBound := hPowerTrace c exists_sum_bound tracePolynomial
  have pairing6 : ResidueSumRelations := hResidueSum3 c exists_sum_bound
  have traceForm : TracePolynomialAndPairingIdentities := h12 c exists_sum_bound tracePolynomial growth6 pairing6
  have traceBound2 : PairingDerivativeFormula := h13 c exists_sum_bound
  have quartic : TracePairingAndDerivation := hTracePairing2 c p exists_sum_bound traceForm traceBound2
  have hDecode : NormNonnegAndHomogeneous := hTransfer65 exists_sum_bound homogeneousChartPolynomial
  have above2 : ValuationAboveGaussBound := hUpperGauss polyData2 polyBound evalSpec exists_sum_bound homogeneousChartPolynomial
  have below : ValuationComparison := hLowerGauss polyData2 sum_induced_powers_eq_induced_ker exists_sum_bound homogeneousChartPolynomial
  have valuation2 : IntegralityFromGaussBound := hIntegrality8 polyData2
  have powBound2 : LocalIntegralityOfNormBound := hLocalIntegrality2 polyData2 sum_induced_powers_eq_induced_ker exists_sum_bound homogeneousChartPolynomial valuation2
  have ae_regular_fibre_update_of_sublevel : CriticalPointNearRoot := hCriticalPoint polyData2
  have hPolyStep : RootDerivativeValuationBound := h21 polyData2
  have inertia_commutator_pow_prime_eq_one : AlgebraicDerivationBound := hAlgDerivation ae_regular_fibre_update_of_sublevel hPolyStep
  have hCombined : ShiftChainCondition := h23 c e polyData2 exists_sum_bound inertia_commutator_pow_prime_eq_one
  have derivData2 : PartialFractionSumBound := hPartialFraction polyData2
  have powSpec : ResidueSumNormBound := hResidueNorm polyData2 exists_sum_bound pairing6 traceForm derivData2
  have parent : ParentTreeDecomposition := hParentTree
  have edge : WeightedPairingValuationLtOne := hImplicitChart parent
  have parentStep : PairingEdgeDecomposition := hPairingEdge pairing6 traceForm hDecode powSpec parent
  have edgeStep : PairingValueSmall := hPairingSmall pairing6 traceForm powSpec edge
  have poleData : DeterminantSupCharacterization := hDeterminantSup
  have assembled2 : DeterminantLevelOneBound := h31 poleData
  ⟨init3, polyData2, polyBound, hPrevStep, evalSpec, sum_induced_powers_eq_induced_ker, tracePolynomial, growth6, exists_sum_bound, homogeneousChartPolynomial, pairing6, traceForm, quartic,
    hDecode, above2, below, powBound2, hCombined, parentStep, edgeStep, poleData, assembled2⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
