/- Reading edition
Bundles the external statements from concentration, nodal, Gaussian combination, height,
parameter, and field embedding developments into conjunction structures that feed one
master hypothesis record.
-/

import P.Arithmetic.N.NodalReductionStatementCatalog
import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.H.HeightInequalityFramework
import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.S.ScalarExtensionModuliFramework

namespace ArithmeticCore.CurveModuli

open ValuedFunctionFields

structure TraceConcentrationInputs : Prop where
  traceBound3 : Conjugation.LaurentExpansionAxioms
  localInput3 : Conjugation.DerivationLiftAxioms
  basic4 : Conjugation.ResidueAndSpecializationProperties
  localConcentration : Conjugation.DerivationPoleBounds

structure NodalInputs : Prop where
  initialData4 : GluingAndGenusBound.GluedRiemannRochCount
  baseData10 : GluingAndGenusBound.MonomialDependenceOfManyValues
  auxiliaryData4 : GluingAndGenusBound.SeparatedPoleChoiceExists
  setup : GluingAndGenusBound.PoleSumRegularity
  compat11 : GluingAndGenusBound.FrameDifferentOrder
  keep : GluingAndGenusBound.DerivationCompatibility
  conductor3 : GluingAndGenusBound.GaussNormProperties2
  degree23 : GluingAndGenusBound.GaussPointCriterion
  tail4 : GluingAndGenusBound.AlgebraicValuationExtension
  construction2 : GluingAndGenusBound.ValueGroupPreservedAlgebraic
  constructionInput : GluingAndGenusBound.ScaledPointsAreResidueSettings
  constructionAux : GluingAndGenusBound.NormOfProductAlgebra
  comparison4 : GluingAndGenusBound.NormDivisorMultiplicity
  comparisonInput5 : GluingAndGenusBound.PoleSumGaussConverse
  comparisonAux : GluingAndGenusBound.StableBranchSetExists
  regular9 : GluingAndGenusBound.CofinitePairGaussAgreement
  preliminaryBound : GluingAndGenusBound.CofiniteStabilizerFixes
  valuation6 : GluingAndGenusBound.GaussPointPolynomialNorm
  approxInput : GluingAndGenusBound.GaussValuationExists
  approx : GluingAndGenusBound.SimultaneousValuationApproximation
  normDet : GluingAndGenusBound.NormDeterminantFormula
  approxAux : GluingAndGenusBound.ResidueDiskRootCount
  approxBound : GluingAndGenusBound.PoleSumGaussPoint
  semistable2 : GluingAndGenusBound.CofiniteGaussIntegrality
  residueInput : GluingAndGenusBound.GaussPointRestriction
  residueAux : GluingAndGenusBound.FiniteExtensionsOfValuation
  residue : GluingAndGenusBound.Reduction2
  residueData : GluingAndGenusBound.AutomorphismMovesIntegral
  residueBound : GluingAndGenusBound.DerivationBoundRational
  reduction14 : GluingAndGenusBound.GaussPointsFinite
  localData8 : GluingAndGenusBound.GaloisOrthonormalBasis
  blowup3 : GluingAndGenusBound.ClosureToolkitHolds
  connectionData2 : GluingAndGenusBound.ReductionDimensionBound
  connectionAux : GluingAndGenusBound.NodeLocalRingGeneration
  minimal2 : GluingAndGenusBound.PartnerValuationLowerBound
  connectInput : GluingAndGenusBound.PoleFunctionChartMembership
  connect : GluingAndGenusBound.GaussianModelTransitive
  intermediateData : GluingAndGenusBound.FiniteOrthonormalBasis
  intermediateInput : GluingAndGenusBound.NodeProductEquation
  intermediateAux : GluingAndGenusBound.FilteredChartTreeExists
  intermediateBound : GluingAndGenusBound.GaussFamilyOrthonormalBasis
  reductionInput2 : GluingAndGenusBound.FiniteSubspaceOrthonormal
  reductionAux : GluingAndGenusBound.TraceCharpolyIntegral
  jacobianData2 : GluingAndGenusBound.OrthonormalBasisReduces
  fibreData : GluingAndGenusBound.CofiniteResidueTriviality
  fibreConstruction : GluingAndGenusBound.SimpleRootPolynomialExists
  fibreAux : GluingAndGenusBound.IntegralOverGaussPolynomials
  fibreBound : GluingAndGenusBound.NormReductionCompatible
  exists_dualising_nodal_derivation2 : GluingAndGenusBound.LocalDerivationBound
  fibreInput : GluingAndGenusBound.CoordinateRingIntegrality
  fibre : GluingAndGenusBound.RelativeHeightBounds
  bounded : GluingAndGenusBound.Bounded2
  tame : GluingAndGenusBound.RegularityOfEnumeration
  smooth3 : GluingAndGenusBound.PoleDegreeAdditive
  componentGerm : GluingAndGenusBound.ComponentGermUniqueness
  avoid : GluingAndGenusBound.FiniteHyperplaneAvoidance2
  moebius : GluingAndGenusBound.InverseConstantShiftProperties
  shift : GluingAndGenusBound.PowerPerturbationPreservesRegularity
  specialize9 : GluingAndGenusBound.GenusBoundAndCompatibleLifting
  transfer : GluingAndGenusBound.LowerBoundOfNonnegativeFirstMoment
  nodal2 : GluingAndGenusBound.SingleGaussOrthonormal
  centre : GluingAndGenusBound.orthogonalCore
  flipInput : GluingAndGenusBound.NodalReductionConsequences
  flip : GluingAndGenusBound.NodalShiftInverse
  direction : GluingAndGenusBound.BranchCentreExists
  zeroData : GluingAndGenusBound.DisjointBranchGenusBound
  zeroInput : GluingAndGenusBound.TwistedSupOrthonormal
  zeros : GluingAndGenusBound.OrderSumBound
  stratify : GluingAndGenusBound.LocalBumpFunctions
  partition : GluingAndGenusBound.ExistsRepresentativesWithGenusBounds
  normalize5 : GluingAndGenusBound.LocalOrderComparison
  integral5 : GluingAndGenusBound.LocalModelAtPrime
  model7 : GluingAndGenusBound.ApproxClosureIsGerm
  zeroAux : GluingAndGenusBound.ValuationCentreInChart
  discriminant4 : GluingAndGenusBound.LocalUpCountIdentity
  cover : GluingAndGenusBound.ExistenceOfCompatibleCover
  glue4 : GluingAndGenusBound.LocalOrderDifferenceBoundAndEquality
  assemble : GluingAndGenusBound.ModelExistenceOfUniformSpreadGain
  finalInput : GluingAndGenusBound.ShiftChainAndGenusBound
  finalAux : GluingAndGenusBound.RefinedNodalModelExists
  resolve3 : GluingAndGenusBound.GaussianRayModelExists
  conclusion3 : GluingAndGenusBound.CofiniteGoodReduction

structure GaussianCombinationInputs : Prop where
  normal : riemannRoch.IndependentTensorDecomposition
  inter : riemannRoch.Inter
  mean3 : riemannRoch.InjectiveNonvanishingChoice
  rescaleInput : riemannRoch.OrthonormalTensorBasis2
  rescale : riemannRoch.NormalizedTensorExpansion
  telescope : riemannRoch.WeightedMeanBoundByImageDegrees
  limit : riemannRoch.AsymptoticQuadraticSumBound
  lead : riemannRoch.JetMapRescaling
  kill : riemannRoch.MomentBoundOfLowerMoments
  gaussianInput : riemannRoch.RecursiveApproxClosure
  point_bound_inputs : riemannRoch.GaloisBasis
  combinationData : riemannRoch.LocalDerivationBehavior
  combinationAux : riemannRoch.SquareModelExists
  reduceInput : riemannRoch.TensorSpanDescent
  reduce : riemannRoch.EquivariantReduction
  centeredData : riemannRoch.TensorNormUnitBall
  centeredAux : riemannRoch.DerivedProductApproxBound
  scaling : riemannRoch.JetMapOrderAndDivisorBounds
  gaussianCombination : riemannRoch.SectionProductSurjectivity
  gaussianAux : riemannRoch.UnitDerivedProductExists
  gaussianBase : riemannRoch.EventualSpanCondition
  centering : riemannRoch.EmbeddingsSeparatedByDerivation
  symmetric3 : riemannRoch.GenusOneAutomorphismWithFixedPlaces
  fixedPoint : riemannRoch.TwistedProductOrderBound
  linear4 : riemannRoch.InterpolationWeightBound
  combination : riemannRoch.SquareModelPlaceComparison
  normalization : riemannRoch.DerivationRaisesSectionLevel
  varianceBound : riemannRoch.ReductionCompatibility2
  tailBound3 : riemannRoch.GenusZeroReductionDivisor
  entropyStep : riemannRoch.TensorGaloisOrthonormal
  start : riemannRoch.ExistsNonzeroJetTensor
  supportSplit : riemannRoch.SpanToFullDerivedImage
  independent2 : riemannRoch.DisjointSupport
  covariance : riemannRoch.GenusOneDerivedDegreeBound
  translation2 : riemannRoch.SquareModelSectionEmbedding
  shiftBound : riemannRoch.DiagonalVanishingCriterion
  copyCount2 : riemannRoch.LeadCoefficientValuationBound
  chainStep2 : riemannRoch.InterpolationOnFibers
  variance : riemannRoch.JetNormDropFormula
  diag : riemannRoch.UniqueDiagonalPlace
  reduction3 : riemannRoch.DiagonalTwistedSpanInclusion
  refinement : riemannRoch.LowDegreeOrderTransfer
  selection2 : riemannRoch.GenusZeroLeadBound
  pick : riemannRoch.InjectiveSectionSelection
  representation : riemannRoch.SpanConditionPropagation
  cross : riemannRoch.DiagonalAndOffDiagonalDerivationOrders
  localData9 : riemannRoch.AveragedLeadCostBound
  patching : riemannRoch.GenusZeroLeadCostBound
  gluing : riemannRoch.DiagonalOrderEstimates
  extension4 : riemannRoch.TransferCostQuadraticBound
  hGaussian : riemannRoch.TwistedBoundarySections
  global : riemannRoch.WeightedJetDegreeBound
  surj : riemannRoch.EventualFullDerivedImage

structure HeightInputs2 : Prop where
  monotone6 : Height.JetCoefficientNormBound
  heightComparison : Height.CubicSectionUnitExists
  nonneg11 : Height.LinearFormDegreeBounds
  product3 : Height.SlopeBoundAxioms
  short : Height.IsShortOffDiagonal
  triangle5 : Height.LocalUnitSectionExists
  heightBound5 : Height.JetStepHeightBound
  additive : Height.PointHeightIncrementBound
  filtration4 : Height.SectionTwistComparison
  grading2 : Height.LocalHeightsExist
  flagData : Height.NonpositiveHeightBound
  flag : Height.EffectiveDivisorHeightBound
  upper : Height.GlobalVolumeInequality
  sign : Height.HeightNonnegativity
  heightData : Height.SlopeSublinearGrowth

structure ParameterAgeInputs : Prop where
  hGammaU : CurveAutomorphisms.EigenspaceStatement
  direct : CurveAutomorphisms.EigenDimDirectSum
  boundedFibers2 : CurveAutomorphisms.HasBoundedFibers
  orbit2 : CurveAutomorphisms.GapSequenceResidueBound
  carry : CurveAutomorphisms.DifferentialTransportCompat
  rowData : CurveAutomorphisms.ValuationGapSet
  columnData : CurveAutomorphisms.ResidueNormalizedSectionExists
  finite3 : CurveAutomorphisms.ConnectedDegreeBalance
  setup2 : CurveAutomorphisms.FreeSplitCriterion
  normalForm2 : CurveAutomorphisms.FixingLevelExists
  simplify : CurveAutomorphisms.ShiftChainExistsAndApprox
  reduce : CurveAutomorphisms.EquivariantReduction
  adaptation : CurveAutomorphisms.ReductionEquivariantLinear
  adapt : CurveAutomorphisms.AdaptedBasisExists2
  drop : CurveAutomorphisms.SuccessiveMinimaDropBound
  setupData : CurveAutomorphisms.CanonMeanValue
  keep : CurveAutomorphisms.DerivationCompatibility
  kernel : CurveAutomorphisms.KernelHeightBound
  orbitData3 : CurveAutomorphisms.EigenAgeKernelImageSplit
  symmetry : CurveAutomorphisms.CyclicGradedAgeBound
  act : CurveAutomorphisms.PullbackActionLaws
  jacobianData2 : CurveAutomorphisms.OrthonormalBasisReduces
  jacobianSetup : CurveAutomorphisms.UniformizerDerivativeProps
  jac : CurveAutomorphisms.DerivationWronskianSetup
  blocks : CurveAutomorphisms.PermutationEigenspaceBound
  rotation : CurveAutomorphisms.FixedPointRotationPrimitive
  geometricData : CurveAutomorphisms.QuotientGenusFormula
  schemeData : CurveAutomorphisms.QuadraticDifferentialEigenSetup
  scheme_geometric_inputs : CurveAutomorphisms.SchemeSetting2
  edgeData : CurveAutomorphisms.GroupActionBasicProps
  vertexData2 : CurveAutomorphisms.ReductionRotationMatch
  unitEdgeData : CurveAutomorphisms.AgeEqualsValuationSum
  finite_poles2 : CurveAutomorphisms.DerivationLocalBound
  edgeSpan : CurveAutomorphisms.PermutationEigenBound
  fixed : CurveAutomorphisms.OrbitRigidityStatement
  stabilizer5 : CurveAutomorphisms.RiemannHurwitzFormula
  mult : CurveAutomorphisms.EigenMultiplicityBound
  exists_order_set_card_eq_finrank : CurveAutomorphisms.GapSequenceExists
  linear4 : CurveAutomorphisms.InterpolationWeightBound
  residueData2 : CurveAutomorphisms.GlobalOperatorProps
  residue : CurveAutomorphisms.Reduction2
  determinism : CurveAutomorphisms.EdgeRotationProducts
  detStep : CurveAutomorphisms.LengthDataFromReduction
  det : CurveAutomorphisms.WronskianHeightBound
  signatureData : CurveAutomorphisms.OrderLeSixteenDegree
  signature : CurveAutomorphisms.FixedPointOrderBound
  ramify : CurveAutomorphisms.EigenvalueAgeBound
  branch : CurveAutomorphisms.FixedPointWeightBound
  short : CurveAutomorphisms.IsShortOffDiagonal
  parts : CurveAutomorphisms.GlobalEigenvalueBound
  saturation3 : CurveAutomorphisms.MixedEdgeLowerBound
  pure : CurveAutomorphisms.LargeDegreeFractionalMatching
  auxData6 : CurveAutomorphisms.ValuationSumBounds
  finiteness7 : CurveAutomorphisms.LargeGenusHeightBound

structure FieldEmbeddingInputs : Prop where
  derive : curve2.ChartDerivationReduction
  extend10 : curve2.CurveBaseChangeExists
  embed17 : curve2.ScalarExtensionBasics
  finiteFieldModel : curve2.TransferabilityExtends
  restrict7 : curve2.FiniteSupportForElementLifts
  compose3 : curve2.RigidConstantsTransport
  exp : curve2.ExponentialSeriesExists
  square : curve2.BaseChangeData
  count7 : curve2.AutomorphismsTrivialHighGenus
  separate : curve2.IntermediateFieldFGAndFixed
  nodes : curve2.Applications
  lift22 : curve2.GenericZeroWithTrdegBound
  planeGenus : curve2.OnePlacePlaneModelExists
  trace2 : curve2.GenusSingularPointBound
  injective13 : curve2.InfiniteRecurrence
  constantsBase : curve2.FrameExtensionExists
  constantsData : curve2.DerivationDescent
  constants : curve2.ConjugateLiftExists
  basisAction : curve2.IsPullbackBy
  derivSpec : curve2.IndependentDerivationsExist
  action : curve2.ModelTransportUnique
  embeddingData3 : curve2.PlaneModelWithLargeTrdeg
  embeddingBound : curve2.RigidConstantsEmbeddingUnique
  galois : curve2.FlatnessPairingTransport
  descend : curve2.TransferOfFixingModuliField
  fieldTower : curve2.NondegenerateFrameExists
  towerData : curve2.RigidCurvesExist

structure AuxiliaryResults13 : Prop where
  saturated_of_lift_base : FunctionFieldInputs
  degreeSub : NormMeanDegreeAxioms
  model : ModelProperties
  base22 : GaussPointProperties
  spanMap : Approximation3
  quotient3 : SplitSectionDimension
  bilinear2 : MainResults
  pairing : DerivationLiftProperty
  valueBound : DeltaQuadraticGrowth
  positivity : HeightGrowthBounds
  stability_of_bounds : SplitModelsExist
  ext : curve2.ScalarExtensionPackage
  trace : TraceConcentrationInputs
  nodal : NodalInputs
  taylorGaussNorm : GaussianCombinationInputs
  height : HeightInputs2
  age : ParameterAgeInputs
  field : FieldEmbeddingInputs

end ArithmeticCore.CurveModuli
