/- Reading edition
An assembly lemma that combines many separately stated reduction, orbit, valuation,
block-size and growth inputs to derive the final count statement of the development.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

theorem main_of_components2 (hStateInput2 : EigenAgeBasicsGoal) (hStateTransfer : KernelImageSplitGoal) (hBlockAuxInput : DirectSumGoal) (hBlockTransfer : CyclicGradedGoal)
    (hBlockInput2 : BlockDataGoal) (hRemoveAux2 : PermutationEigenImplication) (hBoundedFibers : BoundedFibersAlias) (hActionAuxInput : GapResidueGoal) (hIntegerStepsInput : FrameTransportImplication)
    (hGroupActionStep : GroupActionGoal) (hActionDataInput : MonodromyGoal) (hOrbitInput : QuotientGenusGoal) (hOrbitStep2 : InvariantSetAlgebraicityGoal) (hOrbitCountInput : OrbitCountGoal)
    (hOrbitBoundInput : OrderBoundGoal) (hFiberOrbitInput : SignatureTwoGoal) (hContextInput : ValuationGapGoal) (hStepActionInput : EigenSetupGoal)
    (hUpBounds : MultiplicityImplication) (hLargePoint : EigenBoundReduction) (hValuationPower : GapSequenceImplication) (hJetApprox : InterpolationImplication) (hComplexBranches : FixedPointWeightImplication)
    (hSchemeInput : SchemeSettingImplication) (hSchemeAuxInput2 : NormalizedSectionGoal) (hSkeletonActionInput : ActionPropsGoal) (hSkeletonStepsInput : OperatorPropsGoal)
    (hSchemeReduction : ReductionImplication2) (hSkeleton : GlobalEigenImplication) (hSkeletonSchemeInput : EdgeRotationGoal) (hFrameStep4 : ShortOffDiagonalImplication) (hSkeletonDataInput : MixedEdgeGoal)
    (hIntegralAuxInput : BlockReductionGoal) (hSaturationAuxInput : FreeSplitGoal) (hSaturationInput : IntegralSaturationGoal) (hModelInput7 : FixingLevelGoal) (hParameterInput : ShiftChainGoal)
    (hReduction61 : EquivariantReductionImplication) (hModelActionInput : RotationMatchGoal) (hSecondConstantInput : EquivariantLinearGoal) (hScaledConstruction : HypersurfaceImplication)
    (hModelBoundInput : LengthDataGoal) (hStateBoundInput : AgeValuationGoal) (hEncodingInput : ValuationSumGoal) (hAdapt : AdaptedBasisGoal) (hDrop3 : DropBoundImplication)
    (hParameterAuxInput : CanonMeanGoal) (hSetup8 : SetupImplication) (hSetupDataInput : UniformizerDerivativeGoal) (hParametrizationPoles : PolesGoal) (hJacobianSmall : WronskianSetupImplication)
    (hDeterministicStep : WronskianImplication) (hDetEncodingInput : SectionDropGoal) (hCountAuxInput : FlatnessByDescentOfInputs) (hFinalCount : CountImplication) (c : FunctionFieldInputs)
    (a : NormMeanDegreeAxioms) (m : ModelProperties) (hFullPair : TransitivityStatement) (hSplitModels : SplitModelsExist) (hSmoothPrimality : Approximation3) (hWeightNorms : MainResults)
    (hNatPairing : DerivationLiftProperty) (hSectionsAbsorbed : DerivationNormBound) (hLogDeriv10 : DerivationValuationProperty) (hDeltaGrowth : DeltaQuadraticGrowth) (hPositivity2 : HeightGrowthBounds) (hWittWeight3 : WittWeightAtLeast) : Count2 :=
  have hState2 : EigenspaceStatement := hStateInput2
  have hStateData : EigenAgeKernelImageSplit := hStateTransfer hState2
  have hBlockAux2 : EigenDimDirectSum := hBlockAuxInput
  have hBlockCondition : CyclicGradedAgeBound := hBlockTransfer hState2
  have hBlockData2 : PermutationEigenspaceBound := hBlockInput2 hState2 hBlockAux2 hBlockCondition
  have hAdmissiblePair : PermutationEigenBound := hRemoveAux2 hState2 hBlockData2
  have hFibers2 : HasBoundedFibers := hBoundedFibers
  have hActionAux2 : GapSequenceResidueBound := hActionAuxInput
  have hIntegerSteps : DifferentialTransportCompat := hIntegerStepsInput c
  have hGroupAction : PullbackActionLaws := hGroupActionStep c hIntegerSteps
  have hActionData2 : FixedPointRotationPrimitive := hActionDataInput c hGroupAction
  have hOrbitData : QuotientGenusFormula := hOrbitInput c hGroupAction
  have hFiberDist2 : OrbitRigidityStatement := hOrbitStep2 hGroupAction hOrbitData
  have hOrbitCount : RiemannHurwitzFormula := hOrbitCountInput hGroupAction hOrbitData
  have hOrbitBound : OrderLeSixteenDegree := hOrbitBoundInput hGroupAction hFiberDist2 hOrbitCount
  have hFiberOrbitData : FixedPointOrderBound := hFiberOrbitInput hGroupAction hFiberDist2 hOrbitCount
  have hContextData : ValuationGapSet := hContextInput c
  have hStepAction : QuadraticDifferentialEigenSetup := hStepActionInput c hIntegerSteps hGroupAction
  have hOrbitStepData : EigenMultiplicityBound := hUpBounds c hIntegerSteps hGroupAction hOrbitData hContextData hStepAction
  have hStateFiberData : EigenvalueAgeBound := hLargePoint hState2 hFibers2 hOrbitBound hStepAction hOrbitStepData
  have hStepAux23 : GapSequenceExists := hValuationPower c hContextData hStepAction
  have hStateAction : InterpolationWeightBound := hJetApprox c hState2 hGroupAction hContextData hStepAction
  have hActionResult : FixedPointWeightBound := hComplexBranches hActionAux2 hGroupAction hActionData2 hFiberOrbitData hStepAux23 hStateAction
  have hSchemeSetting : SchemeSetting2 := hSchemeInput c hGroupAction
  have hSchemeAux2 : ResidueNormalizedSectionExists := hSchemeAuxInput2 c
  have hSkeletonAction : GroupActionBasicProps := hSkeletonActionInput c m.skel hGroupAction
  have hSkeletonSteps : GlobalOperatorProps := hSkeletonStepsInput c m.skel hIntegerSteps hSkeletonAction
  have hSchemeData : Reduction2 := hSchemeReduction c m.skel hSchemeSetting hSchemeAux2
  have hSkeletonState : GlobalEigenvalueBound := hSkeleton m.skel hState2 hStateData hBlockData2 hAdmissiblePair hStepAction hStateFiberData hSkeletonAction hSkeletonSteps
    hSchemeData
  have hSkeletonScheme : EdgeRotationProducts := hSkeletonSchemeInput m.skel hGroupAction hSchemeSetting hSkeletonAction
  have hSkeletonOrbit : IsShortOffDiagonal := hFrameStep4 m.skel hGroupAction hActionData2 hOrbitBound hSkeletonAction hSkeletonScheme
  have hSkeletonData : MixedEdgeLowerBound := hSkeletonDataInput m.skel hGroupAction hActionResult hSkeletonAction hSkeletonState hSkeletonScheme hSkeletonOrbit
  have hIntegralAux11 : ConnectedDegreeBalance := hIntegralAuxInput m.skel
  have hSaturationAux : FreeSplitCriterion := hSaturationAuxInput m.skel
  have hIntegralSaturated : LargeDegreeFractionalMatching := hSaturationInput m.skel hSkeletonAction hSkeletonState hSkeletonOrbit hSkeletonData hIntegralAux11 hSaturationAux
  have hModelData2 : FixingLevelExists := hModelInput7 c m
  have hParameterData : ShiftChainExistsAndApprox := hParameterInput a
  have hReductionData4 : EquivariantReduction := hReduction61 c m
  have hModelAction : ReductionRotationMatch := hModelActionInput c m hGroupAction
  have hSecondConstantData : ReductionEquivariantLinear := hSecondConstantInput c m hSmoothPrimality
  have hScaledData2 : OrthonormalBasisReduces := hScaledConstruction a m hSmoothPrimality hSecondConstantData
  have hModelBound4 : LengthDataFromReduction := hModelBoundInput m hFullPair hParameterData hModelAction
  have hStateBound2 : AgeEqualsValuationSum := hStateBoundInput hState2 hParameterData hSecondConstantData hScaledData2
  have hEncoding3 : ValuationSumBounds := hEncodingInput a m hSplitModels hDeltaGrowth hSkeletonSteps hSkeletonState hIntegralSaturated hModelData2 hParameterData hReductionData4 hModelBound4 hStateBound2
  have hScaledBound11 : AdaptedBasisExists2 := hAdapt c a hWeightNorms
  have hDropData : SuccessiveMinimaDropBound := hDrop3 a hWeightNorms
  have hParameterAux3 : CanonMeanValue := hParameterAuxInput c a
  have hSetup9 : DerivationCompatibility := hSetup8 c
  have hSetupData : UniformizerDerivativeProps := hSetupDataInput c a hSetup9
  have hBlockSizeData : DerivationLocalBound := hParametrizationPoles a hNatPairing hSectionsAbsorbed hLogDeriv10 hSetupData
  have hCubicData : DerivationWronskianSetup := hJacobianSmall c hNatPairing hSetup9
  have hDeterministic : WronskianHeightBound := hDeterministicStep a hSetup9 hSetupData hBlockSizeData hCubicData
  have hDetEncoding : LargeGenusHeightBound := hDetEncodingInput a hEncoding3 hScaledBound11 hDropData hSetupData hBlockSizeData hDeterministic
  have hCountAux : KernelHeightBound := hCountAuxInput a
  hFinalCount a hWeightNorms hDeltaGrowth hPositivity2 hWittWeight3 hParameterAux3 hBlockSizeData hCubicData hDetEncoding hCountAux

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
