/- Reading edition
Combines the abstract trace steps to prove the vertical expansion identity, combines
Kodaira–Spencer steps to prove the pairing statement, and assembles all hypotheses into
the four main conclusions.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

theorem vertical_log_jacobian_expansion (l1 : FiniteRankTraceStep) (hTateTrace : TateTraceStep) (hLaurentCoord2 : LaurentCoordinateStep) (hChartUnit4 : ChartUnitInput) (hVirasoro : VirasoroCommutatorStep)
    (hSplittingBound : AdaptedLinearSectionStatement) (hInterpolation2 : InterpolationStep) (hVerticalExpansion : LocalFormulaOfInputs) : LocalFormula :=
  have co := hChartUnit4 l1 (hTateTrace l1) hLaurentCoord2
  hVerticalExpansion hLaurentCoord2 co (hVirasoro hLaurentCoord2 co) (hInterpolation2 l1 hLaurentCoord2 hSplittingBound)

theorem nat_pairing_poly_of_steps (h1 : LaurentExpansionStep) (h2 : DerivationLiftStep) (h3 : PoleBoundsStep) (hResidueFormula : ResidueFormulaStep) (hPairingLinear : PairingLinearStep)
    (hResidueRealization : ResidueRealizationStep) (hTransport18 : TransportStep) (hKodairaSpencer : KodairaSpencerAssembly) (c : FunctionFieldInputs) : DerivationLiftProperty :=
  have lo := h3 c (h1 c) (h2 c)
  have derivationResidueSum := hResidueFormula c (h1 c) lo
  hKodairaSpencer c (h1 c) (h2 c) derivationResidueSum (hPairingLinear c (h1 c) (h2 c) lo derivationResidueSum) (hResidueRealization c (h1 c) (h2 c) lo derivationResidueSum) (hTransport18 c (h1 c) lo derivationResidueSum)

theorem local_concentration_results_of_inputs (l1 : FiniteRankTraceStep) (hTateTrace : TateTraceStep) (hLaurentCoord2 : LaurentCoordinateStep) (hChartUnit4 : ChartUnitInput) (hVirasoro : VirasoroCommutatorStep)
    (hSplittingBound : AdaptedLinearSectionStatement) (hInterpolation2 : InterpolationStep) (hVerticalExpansion : LocalFormulaOfInputs) (hDetLogDeriv : DetLogDerivStep) (h1 : LaurentExpansionStep) (h2 : DerivationLiftStep)
    (h3 : PoleBoundsStep) (h4 : FrameRealizationStep) (h5 : TraceProportionalStep) (hDualBasis13 : DualBasisStep) (h7 : PoleDataExtensionOfInputs) (hFrameHeight2 : FrameHeightStep)
    (hChangeBasis2 : TauChangeOfBasisOfInputs) (hResidueFormula : ResidueFormulaStep) (hPairingLinear : PairingLinearStep) (hResidueRealization : ResidueRealizationStep) (hTransport18 : TransportStep) (hKodairaSpencer : KodairaSpencerAssembly)
    (s1 : ProductRealizationStep) (s2 : GlobalDataStep) (hReducedTrace : ReducedTraceStep) (m1 : ReductionCompatStep) (hLocalExpansion2 : LocalExpansionReductionStep) (hReductionDiff : ReductionCompatibilityOfInputs)
    (hIntegralReduction : IntegralReductionStep) (hMainBounds : BestApproximationOfValuationFacts) (hVectorFieldLift : VectorFieldLiftStep) (hIntegralLift : IntegralLiftStep) (hDualBasisLift : DualBasisLiftStep) (hBasisReduction : BasisReductionStep)
    (hTraceReduction : TraceReductionStep) (hReducedTraceLift : ReducedTraceLiftStep) (hNormBound55 : NormBoundStep) (g1 : InvariantBasisStep) (g2 : LogDerivModStep) (hSectionAbsorption : LocalConcentrationOfInputs)
    (hSlopeUniqueness : SlopeUniquenessStep) (hLaurentNormalization : ScaledLogDerivationOfInputs) (hStandardCharts : ReductionOfStandardCharts) (hQuadraticGrowth : QuadraticGrowthStep) (c : FunctionFieldInputs) (a : NormMeanDegreeAxioms)
    (m : ModelProperties) (f : Approximation3) (r : SplitSectionDimension) (b : MainResults) (n : ImportedModelsCofinite) (s : SplitModelsExist) :
    DerivationLiftProperty ∧ DerivationValuationProperty ∧ DerivationNormBound ∧ DeltaQuadraticGrowth :=
  have v := vertical_log_jacobian_expansion l1 hTateTrace hLaurentCoord2 hChartUnit4 hVirasoro hSplittingBound hInterpolation2 hVerticalExpansion
  have p := nat_pairing_poly_of_steps h1 h2 h3 hResidueFormula hPairingLinear hResidueRealization hTransport18 hKodairaSpencer c
  have co := h1 c
  have la := h2 c
  have lo := h3 c co la
  have cs := h4 c co la lo
  have hValBounds := hDualBasis13 c co lo
  have derivationResidueSum := hResidueFormula c co lo
  have hMembership := m1 c a m f
  have rc := hLocalExpansion2 c m f co hMembership
  have hProgressionBound := hReductionDiff c m f la hMembership
  have hCombined := hIntegralReduction c m co lo hMembership rc hProgressionBound
  have hFinal := hIntegralLift c co la lo hMembership rc hCombined (hMainBounds a) (hVectorFieldLift c m f r co la lo hMembership rc)
  have lt := hReducedTraceLift hValBounds (hReducedTrace c co la v (s1 cs) (s2 c m)) hMembership hCombined hFinal (hDualBasisLift c m f r co hMembership rc) (hBasisReduction m f hMembership)
    (hTraceReduction c f co lo hMembership rc hProgressionBound hCombined)
  ⟨p, g2 c a, hSectionAbsorption a n p (g2 c a) (hNormBound55 c m f co lo derivationResidueSum (hPairingLinear c co la lo derivationResidueSum) hMembership rc hProgressionBound hCombined hFinal) (g1 c a m f b),
    hQuadraticGrowth a s b (hSlopeUniqueness c a) (hStandardCharts c a m b la lo hValBounds (hFrameHeight2 c co la (h7 c co lo) (h5 c co la v cs)) (hChangeBasis2 c co hDetLogDeriv) lt
      (hLaurentNormalization c (g2 c a)))⟩

end ArithmeticCore.ValuedFunctionFields.Conjugation
