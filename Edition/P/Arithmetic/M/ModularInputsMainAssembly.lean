/- Reading edition
Combines many supplied modular, theta, character sum, torsion and uniformization inputs to
conclude a height or radical bound, a height bound statement, and a uniform prime bound
together.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticCore.ExtendedVars.HasNormalizerImage

open ArithmeticResults

theorem main_bounds_of_modular_inputs (hThetaWeight : ThetaWeightExists) (hWeilRepresentation : FiniteWeilRepresentation) (hMod : ThetaEtaTransformationAndExpansion)
    (hDiscExpansion : LevelOneDiscriminantExpansion) (hModularValueBound : ModularValueBoundOfExpansion) (hModularValueGalois : ModularValueGaloisCompatibility) (hEisensteinGalois : EisensteinFormsWithGaloisAction)
    (hThetaInput : BoundedFundamentalDomainModulus) (hThetaRealization : ThetaRealizationOfModularData) (hIndependence2 : SparseQuadraticCharacterIndependence)
    (hSumNonvanishing2 : SumNonvanishingOfIndependence) (hSupport26 : JPoleNonvanishingOfModularBounds) (hJPoleBound : JPoleBoundOfTorsionData) (hQuadraticBoxCount : AnisotropicQuadraticBoxCount)
    (hAmbiguity : MatrixCoefficientAmbiguityBound) (hConcentration : UnaryThetaConcentrationBounds) (hCuspNonvanishing : CuspNonvanishingOfThetaEstimates)
    (hTheta18 : CyclotomicAlternativeOfThetaData) (hOrder2 : LocalBoundsOfTorsionRealization) (hSplit14 : RadicalAlternativeOfLocalBounds)
    (hOfSplitData : ConsequencesOfRadicalAlternative) (hTruncatedXAddition : TruncatedXAdditionLaw) (hTorsionValuationBounds : TorsionProductValuationBounds) (hTorsionProduct8 : GeometricTorsionProductIdentity)
    (hUniformization4 : ComplexUniformization3) (hVariableChange : VariableChangePointEquivalence) :
    heightOrRadicalBound ∧ heightBoundStatement ∧ uniformPrimeBound := by
  have hGaloisCompat2 := hModularValueBound hDiscExpansion
  have hTransformData := hThetaRealization hModularValueGalois hEisensteinGalois hMod hUniformization4 hTorsionProduct8
  have hIntegral := hSupport26 (hSumNonvanishing2 hIndependence2) hMod hGaloisCompat2
  have hAuxBound := hJPoleBound hTruncatedXAddition hVariableChange hTorsionProduct8 hTransformData hThetaWeight hWeilRepresentation hThetaInput
  have hThetaAux := hCuspNonvanishing hQuadraticBoxCount hAmbiguity hConcentration
  have hThetaData2 := hTheta18 hThetaWeight hWeilRepresentation hMod hGaloisCompat2 hModularValueGalois hThetaInput hTransformData hIntegral hAuxBound hThetaAux
  have hFinal := hSplit14 hThetaData2 (hOrder2 hTorsionValuationBounds hTorsionProduct8 hVariableChange hTransformData hThetaWeight hWeilRepresentation hThetaInput)
  exact ⟨hFinal, hOfSplitData hFinal⟩

end ArithmeticCore.ExtendedVars.HasNormalizerImage
