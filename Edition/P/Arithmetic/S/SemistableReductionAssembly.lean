/- Reading edition
Combines all the individual step implications with the ground and local axioms to derive
the transport statement, the root strip statement, and existence of split models under
transitivity and cofiniteness
-/

import P.Arithmetic.S.SemistableReductionStepStatements

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

theorem model_results_of_inputs (h1 : ComponentGermUniquenessReduction) (h2 : ComponentMatchingStep) (h3 : GermEqualityOfInputs) (h4 : MainImplication2) (h5 : ModelTransportStep) (hSaturatedLift : ParameterWitnessOfInputs)
    (h7 : MidValuationStep) (hSplitData4 : SplitDataStep) (hSplitSlope : SplitSlopeStep) (hMidIntegrality : MidIntegralityStep) (hSplitIntegrality : SplitIntegralityStep) (h12 : InsertionSkeletonStep)
    (h13 : InsertionReductionStep) (hInsertionWeight : InsertionWeightStep) (hInsertionOrthogonal : InsertionOrthogonalStep) (hMidpointInsertion : MidpointInsertionStep) (hInsertionDegree : InsertionDegreeStep) (hShortChainSlope : ShortChainSlopeStep)
    (hNodeExpansion : NodeExpansionStep) (hDegreeTwoTwist : DegreeTwoTwistStep) (h21 : DegreeTwoProductStep) (hChainExpansion : ChainExpansionStep) (h23 : ContractionSkeletonStep) (hContractedModelExists : ContractedModelExistsStep)
    (hBalancedValuation : BalancedValuationStep) (hEquivariantSymmetry : EquivariantSymmetryStep) (hSymmetricInsertion : SymmetricInsertionStep) (hUniformMassGap : CountingPrinciple) (hNegativeDegree : NegativeDegreeStep) (hZeroDegreeNode : ZeroDegreeNodeStep)
    (h31 : ModelReductionOfInputs) (h32 : StableApproximationStep) (hRootStrips : RootStripsStep) (hInsertedModel : InsertedModelStep) (hShortChainIntegrality : ShortChainIntegralityStep) (hContractedModel : ContractedModelStep)
    (hUniformGap : ContractibleImageStep) (G : GlobalGeometryInputs) (K : LocalModelInputs) (W : MainInputs2) :
    ModelProperties ∧ BooleanVertexApprox ∧ (TransitivityStatement → ImportedModelsCofinite → SplitModelsExist) :=
  have stepOne := h1 G K W
  have ac := h5 G K (h2 G K) (h4 G K stepOne (h3 G K W))
  have hMidValuation := h7 G K stepOne
  have ins := hMidpointInsertion (hSplitData4 G K (hSaturatedLift G.saturated_of_lift_base) hMidValuation) h12 hInsertedModel (h13 G K hMidValuation (hSplitIntegrality G K (hMidIntegrality G K))) (hInsertionWeight G K (hSplitSlope G K hMidValuation))
    (hInsertionOrthogonal G K)
  have re := hInsertionDegree K.skel
  have st := hShortChainSlope G K
  have ta := hNodeExpansion G K W
  have hChain := hContractedModelExists G K (hChainExpansion G K ta (h21 G K W st (hDegreeTwoTwist G K ta))) (h23 K.skel) (hContractedModel G K st (hShortChainIntegrality G K))
  have ha := hBalancedValuation G K
  have hRes := hEquivariantSymmetry G K ac hMidValuation ha
  have hPowInst := hSymmetricInsertion ins ha hRes
  ⟨⟨K.skel, K.gaussSum, K.vertex, K.coord, K.factor, K.split, K.inside, K.middle, K.stepBound8, K.degree, K.fill,
    K.move, ac, K.jetData, W.map_inl3, W.chains⟩, hRootStrips G K W (h32 G K hMidValuation ins re hChain),
    fun c n => h31 K n re hPowInst (hNegativeDegree K c hChain hRes) (hZeroDegreeNode K c re hChain hRes hPowInst (hUniformMassGap K.skel) (hUniformGap K.skel))⟩

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
