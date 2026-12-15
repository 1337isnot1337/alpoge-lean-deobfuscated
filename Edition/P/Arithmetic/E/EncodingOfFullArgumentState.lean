/- Reading edition
Collects a long list of previously established reduction steps and auxiliary propositions
as hypotheses and packages them into the final Witt weight conclusion of the development.
-/

import P.Arithmetic.D.DerivedImageProgramStatements

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

theorem weight_bound_of_inputs2 (hMatchedGen : IndependentTensorDecompositionHypothesis) (hInter : IntersectionHypothesis) (hBase26 : InjectiveChoiceStep) (hAux27 : OrthonormalTensorStep)
    (auxLemma : TensorUnitBallStep) (combineAux : TensorGaloisStep) (mkTelescope : ExponentialFrameStep)
    (telescoping : WeightedMeanBoundOfInputs) (derivLimit : AsymptoticSumBoundHypothesis) (scaledDerivation3 : ScaledDerivationStep) (descentReduction : MomentBoundHypothesis) (hFinal15 : RecursiveApproxStep)
    (outputLemma : DerivedProductApproxStep) (basicFacts : RiemannRochStep) (mkStructure : LocalDerivationStep) (hLocalImp : MapsIntoLevelsStep) (archimedeanLemma : NonzeroJetTensorOfInputs)
    (mkCover : SectionProductStep) (mkSecondLead : UnitDerivedProductStep) (mkMatching : FullDerivedImageStep) (mkGenerated : EventualSpanStep)
    (mkSupport : EmbeddingSeparationStep) (hDisjoint17 : DisjointSupportStep) (mkSpread : GenusOneAutomorphismStep) (mkBounded : FixedPlaceOrderStep)
    (mkRefined : GenusOneDegreeStep) (prepare : CombinationSystemOfInputs) (mkGauge : SquareModelExistsStep) (mkFamily : PlaceComparisonStep)
    (mkFamilyBound : SectionEmbeddingStep) (hKernelSpec : UniqueDiagonalPlaceOfInputs) (mkShape : DiagonalVanishingStep) (mkShapeBound : TwistedSpanStep)
    (hConstants3 : TensorSpanDescentHypothesis) (entropyStep2 : SpanPropagationStep) (mkLocal : OrderTransferStep) (mkBoundedRep : LevelRaisingStep)
    (exists_lift5 : BoundedRepresentationStep2) (mkRepresentation : DiagonalOrderStep) (mkAssembled : TwistedBoundaryStep) (hAuxiliary4 : EventualFullImageStep)
    (mkLeadChain : ReductionCompatibilityStep) (approxStep : SeparableSpecializationOfInputs) (mkApproxBound : LeadValuationStep) (mkReducedBound : GenusZeroDivisorStep)
    (mkTelescoped : GenusZeroLeadStep) (mkCombination : FiberInterpolationStep) (hPick2 : SectionSelectionOfInputs) (mkForwardChain : ForwardChainStep)
    (hApproxPick : AveragedLeadCostStep) (hTelescopePick : GenusZeroLeadCostStep) (hAssemble2 : TransferCostStep) (hMainStep3 : WeightedJetBoundOfInputs)
    (finish3 : WeightBoundOfAsymptoticEstimate) (ctx2 : FunctionFieldInputs) (baseData12 : NormMeanDegreeAxioms) (setting : ModelProperties)
    (approxInput2 : BooleanVertexApprox) (approximation2 : Approximation3) (hMainResults : MainResults) (hBridge2 : DerivationLiftProperty) (hClosing : DeltaQuadraticGrowth)
    (hPositivity : HeightGrowthBounds) : WittWeightAtLeast :=
  have matched2 : IndependentTensorDecomposition := hMatchedGen
  have inter3 : Inter := hInter
  have base10 : InjectiveNonvanishingChoice := hBase26
  have aux5 : OrthonormalTensorBasis2 := hAux27
  have auxDerived : TensorNormUnitBall := auxLemma aux5
  have combinedAux : TensorGaloisOrthonormal := combineAux baseData12 aux5 auxDerived
  have telescope2 : NormalizedTensorExpansion := mkTelescope baseData12
  have hProp : WeightedMeanBoundByImageDegrees := telescoping baseData12
  have foundations : AsymptoticQuadraticSumBound := derivLimit
  have leadOutput : JetMapRescaling := scaledDerivation3
  have outputData : MomentBoundOfLowerMoments := descentReduction
  have finalData : RecursiveApproxClosure := hFinal15
  have outputDerived : DerivedProductApproxBound := outputLemma outputData
  have basic3 : GaloisBasis := basicFacts ctx2
  have structureData : LocalDerivationBehavior := mkStructure ctx2
  have leadBound : JetMapOrderAndDivisorBounds := hLocalImp ctx2 basic3 structureData leadOutput
  have archimedean : ExistsNonzeroJetTensor := archimedeanLemma ctx2 inter3 leadBound
  have cover3 : SectionProductSurjectivity := mkCover ctx2 basic3
  have secondLead : UnitDerivedProductExists := mkSecondLead ctx2 basic3 structureData leadOutput
  have matching : SpanToFullDerivedImage := mkMatching ctx2 basic3 matched2 inter3 leadBound secondLead
  have generated2 : EventualSpanCondition := mkGenerated ctx2 basic3 matched2
  have support5 : EmbeddingsSeparatedByDerivation := mkSupport ctx2 structureData
  have disjoint3 : DisjointSupport := hDisjoint17 ctx2 support5
  have spread3 : GenusOneAutomorphismWithFixedPlaces := mkSpread ctx2 basic3 structureData
  have bounded3 : TwistedProductOrderBound := mkBounded ctx2 basic3 structureData leadOutput
  have refined2 : GenusOneDerivedDegreeBound := mkRefined ctx2 basic3 matched2 spread3 bounded3
  have combination2 : InterpolationWeightBound := prepare ctx2 basic3
  have gauge2 : SquareModelExists := mkGauge ctx2
  have family6 : SquareModelPlaceComparison := mkFamily ctx2 structureData
  have familyBound : SquareModelSectionEmbedding := mkFamilyBound ctx2 family6
  have familyRep : UniqueDiagonalPlace := hKernelSpec ctx2 basic3 family6 familyBound
  have shape2 : DiagonalVanishingCriterion := mkShape ctx2 structureData family6
  have shapeBound : DiagonalTwistedSpanInclusion := mkShapeBound ctx2 family6 familyBound shape2
  have constants3 : TensorSpanDescent := hConstants3
  have entropy : SpanConditionPropagation := entropyStep2 ctx2 basic3 cover3 family6 familyBound shape2 shapeBound constants3
  have localData11 : LowDegreeOrderTransfer := mkLocal ctx2 basic3 matched2 leadOutput family6 familyBound
  have boundedRep : DerivationRaisesSectionLevel := mkBoundedRep ctx2 structureData
  have boundedRepData : DiagonalAndOffDiagonalDerivationOrders := exists_lift5 ctx2 structureData disjoint3 family6 familyRep
  have representation2 : DiagonalOrderEstimates := mkRepresentation ctx2 basic3 family6 familyBound shape2 boundedRep boundedRepData
  have assembled : TwistedBoundarySections := mkAssembled ctx2 archimedean family6 familyBound shape2 localData11 representation2
  have conclusion4 : EventualFullDerivedImage := hAuxiliary4 gauge2 familyRep assembled generated2 entropy matching
  have leadChain : ReductionCompatibility2 := mkLeadChain setting approximation2 leadOutput
  have reduced2 : EquivariantReduction := approxStep ctx2 baseData12 setting approximation2
  have approxBound2 : LeadCoefficientValuationBound := mkApproxBound ctx2 setting approxInput2 leadOutput finalData outputDerived
  have reducedBound2 : GenusZeroReductionDivisor := mkReducedBound ctx2 setting reduced2
  have telescoped : GenusZeroLeadBound := mkTelescoped setting telescope2 refined2 leadChain reduced2 reducedBound2
  have combinationBound : InterpolationOnFibers := mkCombination ctx2 setting combination2
  have picked : InjectiveSectionSelection := hPick2 ctx2 setting base10 reduced2 combinationBound
  have forwardChain : JetNormDropFormula := mkForwardChain baseData12 approximation2 auxDerived leadChain reduced2
  have approxPicked : AveragedLeadCostBound := hApproxPick setting approxBound2 picked
  have telescopePicked : GenusZeroLeadCostBound := hTelescopePick reduced2 telescoped picked
  have assembledChain : TransferCostQuadraticBound := hAssemble2 setting forwardChain approxPicked telescopePicked
  have mainResult : WeightedJetDegreeBound :=
    hMainStep3 ctx2 baseData12 hMainResults inter3 auxDerived combinedAux hProp assembledChain
  finish3 hBridge2 hClosing hPositivity conclusion4 mainResult foundations

end ArithmeticCore.ValuedFunctionFields.riemannRoch
