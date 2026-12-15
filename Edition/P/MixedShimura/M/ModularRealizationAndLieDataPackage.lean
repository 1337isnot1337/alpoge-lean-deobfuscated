/- Reading edition
Combines core, model, curve, toolkit and auxiliary inputs to establish together modular
realizations, existence of minimal Lie data, the least Lie algebra property, and
bounded-degree algebraic relations.
-/

import Mathlib
import P.MixedShimura.I.InputBundlesAndMainTheorem
import P.Siegel.C.CoreHypothesisBundle
import P.MixedShimura.H.HypothesisBundlesAndAssembly
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem ext_of_inputs (c : Siegel2.AnalyticUniformization.Core) (m : Siegel2.AnalyticUniformization.ImportedModel) (G : GeometricAndArithmeticHypotheses) (fl : auxiliaryForms) (reducedPoly : Inputs2) (fb : factorization3) : Ext :=
  have hUBase2 : Siegel2.AnalyticUniformization.hNeg := c.u1
  have hUDerived : Siegel2.AnalyticUniformization.ActionCocycleIdentities := c.action_identities_hold hUBase2
  have hUConsequence : Siegel2.AnalyticUniformization.CoverIsCoveringMap := c.coveringMap_holds hUDerived
  have hUCombined : Siegel2.AnalyticUniformization.AnalyticLiftingUpperHalfPlane := c.analyticContinuation_holds hUDerived hUConsequence
  have hBaseEstimate2 : Siegel2.AnalyticUniformization.PolynomialComplementConnected := c.hUniformization
  have hDerivedEstimate2 : Siegel2.AnalyticUniformization.recursive_bound_spec := c.hRecursiveBound hBaseEstimate2
  have hUAux9 : Siegel2.AnalyticUniformization.IdentityPrincipleOnCover := c.hModelInput hUDerived
  have hMulDBound2 : Siegel2.AnalyticUniformization.LaplacianBasicFacts := c.hMulDBound
  have hKAddTwo2 : Siegel2.AnalyticUniformization.OperatorAnticommutators := c.k2 hMulDBound2
  have hLogMulDLe2 : Siegel2.AnalyticUniformization.SchwarzPickUpperHalfPlane := c.hLogMulDLe
  have hCubicInput : Siegel2.AnalyticUniformization.hOneLeJ := c.hFirstCond
  have hCubicAux2 : Siegel2.AnalyticUniformization.hLambdaBounds := c.hSum8
  have hCubic2 : Siegel2.AnalyticUniformization.hJCube := c.hStep53 hUBase2 hCubicInput hCubicAux2
  have hEstimate35 : Siegel2.AnalyticUniformization.hMeetDist := c.hFixed53 hUBase2 hCubicInput hCubic2
  have hExponentInput : Siegel2.AnalyticUniformization.MatrixInvDetDerivative := c.hLeMul3 hUBase2
  have hThetaMulLe2 : Siegel2.AnalyticUniformization.IntegralLatticeBasisExists := c.hThetaMulLe
  have hExponentAux4 : Siegel2.AnalyticUniformization.ProjectionTraceNonneg := c.projected_imaginary_flow_bound
  have hBoundExponent : Siegel2.AnalyticUniformization.AdjointPairs := c.k1_2 hUBase2 hExponentInput hExponentAux4
  have hThetaMulUpper2 : Siegel2.AnalyticUniformization.LogGramDetSubharmonicity := c.hThetaMulUpper hUBase2 hCubic2 hBoundExponent
  have hLogConsequence : Siegel2.AnalyticUniformization.ProductExpansionNormBounds := c.hLower8 hLogMulDLe2
  have hCombinedLogBound : Siegel2.AnalyticUniformization.HeightLogBoundNearCusp := c.hOperatorInput hUDerived hUCombined hLogConsequence
  have hCombinedEstimate2 : Siegel2.AnalyticUniformization.SubharmonicConstancy := c.hAnalyticAux3 hDerivedEstimate2 hKAddTwo2 hCombinedLogBound
  have hThetaAux12 : Siegel2.AnalyticUniformization.AnalyticLevelSection := c.hUniformizationAux
  have hCubicConsequence : Siegel2.AnalyticUniformization.DerivativeSpanRigidity := c.hAnalyticControl hCubic2 hUAux9
  have hThetaCombined : Siegel2.AnalyticUniformization.LatticeSpanProperty := lattice_bound_on_cover hCubic2 hThetaMulLe2 hThetaMulUpper2 hCombinedEstimate2 hThetaAux12 hCubicConsequence
  have hEstimateConsequence : Siegel2.AnalyticUniformization.AdjointRepresentationExists := c.hUniform12 hUBase2 hCubicInput hCubicAux2 hCubic2 hEstimate35
  have hAggregateAux : Siegel2.AnalyticUniformization.RealSpanRationalCriterion := c.hMatrixInput4
  have hRoutingDepth : Siegel2.AnalyticUniformization.RealSpanLieClosure := c.routingDepth
  have hAThree : Siegel2.AnalyticUniformization.hHost := c.a3
  have hRoutingInput : Siegel2.AnalyticUniformization.ConstantFinrankOnConnected := c.hDerivationInput
  have hRoutingAux2 : Siegel2.AnalyticUniformization.hFamilyBound2 := c.hShiftEq11
  have hRoutingCombined : Siegel2.AnalyticUniformization.MinimalLieSubalgebraCriterion := lie_subalgebra_bound_on_cover hCubicInput hCubic2 hEstimate35 hCubicConsequence hRoutingDepth hRoutingInput hRoutingAux2
  have hSum13 : Siegel2.AnalyticUniformization.BlockDiagonalRepresentation := c.hsum
  have hSumCombined : Siegel2.AnalyticUniformization.LieDifferenceProperty := representation_bound_on_cover hEstimateConsequence hSum13 hThetaCombined
  have hAggregateInput : Siegel2.AnalyticUniformization.MultiplicityBound := c.hMatrixAux3
  have hAggregateSupport : Siegel2.AnalyticUniformization.RationalLieSubalgebraExists := c.hRigidity
  have hAggregateBound : Siegel2.AnalyticUniformization.CanonicalHeightBoundForInducedHom := monodromy_lie_algebra_of_inputs hCubicInput hCubic2 hSumCombined hAggregateAux hAggregateInput hAggregateSupport
  have hNBase : Siegel2.AnalyticUniformization.hPos13 := c.n0
  have hNInput : Siegel2.AnalyticUniformization.existsTranscendenceBasis := c.hUniformization2
  have hNAux10 : Siegel2.AnalyticUniformization.existsSeparableSystem := c.hAnalyticInput3
  have hCInput : Siegel2.AnalyticUniformization.InverseFunctionTheorem2 := c.hUniformizationInput
  have hCBase : Siegel2.AnalyticUniformization.ArithmeticComputability := c.c0
  have hCDerived2 : Siegel2.AnalyticUniformization.PointMapInjective := c.hAuxResult hCBase hCInput
  have hCAux13 : Siegel2.AnalyticUniformization.CompactFundamentalSet := c.hEntropyLe3
  have hCCombined : Siegel2.AnalyticUniformization.FiniteLocalSectionCover := c.hEntropyAux hCDerived2 hCAux13
  have hCOne2 : Siegel2.AnalyticUniformization.PointMorphisms := c.c1 hUDerived hCDerived2 hCCombined
  have hPairedRowProduct : Siegel2.AnalyticUniformization.pairedRowProduct := m.f1
  have hBinaryField : Siegel2.AnalyticUniformization.BinaryField := m.f2
  have hMixedEstimate : Siegel2.AnalyticUniformization.IntegralScalingHeightBound := m.hCombined3 hBaseEstimate2 hCCombined
  have hFieldInput2 : Siegel2.AnalyticUniformization.ExpSeriesAnalyticity := m.hUniformizationBound
  have hFieldDerived : Siegel2.AnalyticUniformization.ThetaAnalyticProperties := m.hHeightInput hFieldInput2
  have hFieldAux7 : Siegel2.AnalyticUniformization.periodicity := m.hWittFamily
  have hFieldSupport : Siegel2.AnalyticUniformization.RationalVanishingIdentity := m.hLinearVanish
  have hFieldCombined : Siegel2.AnalyticUniformization.transformLaw := m.hFamilyInput2 G.galois_composition_and_level_four hCubicAux2 hUDerived hFieldDerived hFieldSupport
  have hUJoint : Siegel2.AnalyticUniformization.ActionDerivativeFormula := action_derivative_from_inputs hUBase2 hUDerived
  have hFieldConsequence : Siegel2.AnalyticUniformization.ThetaModerateGrowth := m.hCommonInput hFieldDerived
  have hUniformizationDerived : Siegel2.AnalyticUniformization.LevelFourPeriodicVectorsFixed := c.hAnalyticInput2 hUDerived
  have hConstantZero : Siegel2.AnalyticUniformization.importedConstantZero := c.exists_injective_family_of_distinct_fibers
  have hExponentDerived : Siegel2.AnalyticUniformization.normSeminormProps := c.hUniform4 hUBase2 hExponentInput
  have hEtaleSpecialization : Siegel2.AnalyticUniformization.hMonoParams := c.b2 hUBase2 hExponentInput hConstantZero hExponentDerived
  have hHeightComparisons : Siegel2.AnalyticUniformization.HeightSizeComparisons := c.t1 hUBase2 hUAux9
  have hThetaParallelogram : Siegel2.AnalyticUniformization.hNPos4 := c.n1
  have hCDerived : Siegel2.AnalyticUniformization.algebraicRelationRestricts := c.hInputA2 hCInput
  have hNDerived : Siegel2.AnalyticUniformization.algebraicityFromRelation := c.hRayInput hNBase
  have hNormalizedEvaluation : Siegel2.AnalyticUniformization.NormalizedEvaluationBound := c.hPeriod3 hThetaParallelogram hCDerived hNDerived hNInput
  have hThetaEstimate5 : Siegel2.AnalyticUniformization.ImplicitDataFromFrame := c.hAnalyticComparison hCBase hThetaParallelogram hNAux10
  have hUniformizationEstimate : Siegel2.AnalyticUniformization.SectionDataFromImplicit := c.hComparisonAux3 hUBase2 hCInput
  have hAdjointTrace : Siegel2.AnalyticUniformization.hSmulUnit := c.hPeriod2 hNBase hNAux10
  have hTraceEstimate : Siegel2.AnalyticUniformization.SectionDataProperties := c.hSmallInput hNBase hThetaParallelogram hCDerived hNDerived hAdjointTrace
  have hSmallEstimate : Siegel2.AnalyticUniformization.BlockDerivativeFormula := c.hSmall hUBase2 hExponentInput hNBase hCDerived hNDerived hAdjointTrace
  have hThetaAux13 : Siegel2.AnalyticUniformization.normSubmultiplicative := c.hPeriodic3 hUBase2 hNBase hThetaParallelogram
  have hZeroDerived : Siegel2.AnalyticUniformization.normMonotone := c.hMonodromy hConstantZero
  have hActionMinors : Siegel2.AnalyticUniformization.hBOne := c.b1 hNBase hThetaParallelogram hExponentDerived hThetaAux13 hZeroDerived
  have hUniformizationAux2 : Siegel2.AnalyticUniformization.truncationTailBound := c.hFrame11 hUBase2
  have hBasicInput : Siegel2.AnalyticUniformization.normSliceDecomposition := c.hFrameBound2
  have hDegreeCutoff : Siegel2.AnalyticUniformization.ZeroLocusRealization := algebraic_closure_step G.f.hMonomialLift hBinaryField
  ⟨hUDerived, hUCombined, hDerivedEstimate2, hUAux9, hKAddTwo2, hBaseEstimate2, hLogMulDLe2, hCubicInput, hCubicAux2, hCubic2, hUBase2, hEstimate35, hExponentInput, hThetaMulLe2, hThetaCombined, hEstimateConsequence, hAggregateAux, hRoutingDepth, hAThree,
    hRoutingCombined, fl.hML2, fl.hOptimalInput, G.f.hLTwo, fl.hSymmetricInput, G.f.hRouting2, fl.hMFourth, fl.subvar, fl.subvarSpec, hAggregateBound, G.f.hEstimates2, G.f.levelProperty,
    G.f.hIntegerGalois, hNBase, G.f.perturbBounds, G.f.hCoefficientNorm, fb.hB1, fl.hMatrixInput, fb.hMLeB2, fb.hDepth8, G.f.hSecondAux2, hNInput, hNAux10, hCInput, hCOne2, hPairedRowProduct, hBinaryField,
    hMixedEstimate, fb.hScaledBasis, hFieldDerived, hFieldAux7, hFieldCombined, hUJoint, G.f.hMonomialLift, fb.frobBase, hFieldConsequence, hUniformizationDerived, hEtaleSpecialization, hHeightComparisons, hThetaParallelogram, hNormalizedEvaluation, hThetaEstimate5, hUniformizationEstimate,
    hTraceEstimate, hSmallEstimate, hActionMinors, hUniformizationAux2, hBasicInput, fl.hPartitionInput, hDegreeCutoff, hExponentDerived, hCBase, hAdjointTrace, fl.algebraic, reducedPoly.growth2⟩

theorem modular_and_lie_package (r : JetIndex) (c : Siegel2.AnalyticUniformization.Core) (m : Siegel2.AnalyticUniformization.ImportedModel) (G : GeometricAndArithmeticHypotheses) (fl : auxiliaryForms) (reducedPoly : Inputs2) (fb : factorization3) :
    hasModularRealizations ∧ MinimalLieDataExists ∧ MinimalLieAlgebraLeast ∧ BoundedDegreeAlgebraicRelations :=
  have h := main_theorem_of_packages r (ext_of_inputs c m G fl reducedPoly fb)
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩, h.2⟩

end MixedShimura2.AnalyticUniformization
