/- Reading edition
Project Zilber–Pink · P.M42106

The two records reduce mixed Shimura Zilber–Pink to a uniform kernel level
bound for one S. Here S assigns a family of theta functions to each datum D.
CompatibilityConditions supplies the coordinate bound for every S.

The counting argument gives two conclusions. The first (nb.1) enters the
proof of PolynomialBoundOrSmallConjugate S. The second (nb.2) controls
product families. For the chosen S, the kernel and coordinate bounds give
hSmallOrValuation. Combining this with the discriminant estimate sz gives
hInertAlternative. The final lift argument uses both counting conclusions
to prove SpecialSetConclusion S, so S witnesses the last existential.

Field names follow the hypotheses here. For example, bracketTransfer
preserves eligibility along a double bracket, and etaLiftingAndAlgebraicity
records the two conclusions about etaOfScale in Z.uniformGeneralTypeBound.
-/

import P.Shimura.U.UniformizingFamiliesAndAssemblyStatements
import P.Shimura.M.MixedShimuraFrameFormsAndEmbeddings

set_option autoImplicit false
namespace MixedShimura3
open PureShimura2
def uniformBoundsImplyConclusion : Prop :=
  StabilizerSubspaceBound → CartanTransferAlongBracket →
    ∀ S, H.uniformCoordinateSystemBound S → uniformKernelLevelBound S → SmallOrValuationBound S
structure CompatibilityConditions : Prop where
  (base : ThetaBaseExistence)
  (red : AdaptedPolynomialBasis)
  (quadraticProjection : QuadraticProjectionBound)
  (conj : GaloisTransportOfLieDomains)
  (m0 : LinearGroup.FrobeniusNorm)
  (k : LinearGroup.K)
  (dominatingVector : LinearGroup.DominatingRationalVectorExists)
  (t1 : LinearGroup.HeightSizeComparisons)
  (t2 : LinearGroup.hMulLe17)
  (frameOrbitBound : LinearGroup.hBetaLe5)
  (galoisSupportAndDegree : LinearGroup.ValuationMatrixBounds)
  (stepDescent : LinearGroup.StepDescentProperty)
  (blockBounds : LinearGroup.BlockStatementFamily)
  (preservesLeaves : LinearGroup.SelfCorrespondencePreservesLeafSpace)
  (commutatorSpan : FunctionalTranscendence.CommutatorSpanStatement)
  (coverTranscendence : H.ConnectedCoverTranscendence)
  (atlas : MixedShimura2.AnalyticUniformization.FiniteChartCover2)
  (en : MixedShimura2.AnalyticUniformization.LieEnvelopeDimensionCondition)
  (normalizedEvaluation : FunctionalTranscendence.NormalizedEvaluationBound)
  (implicitData : FunctionalTranscendence.ImplicitDataFromFrame)
  (sectionData : FunctionalTranscendence.SectionDataFromImplicit)
  (core : FunctionalTranscendence.uniformLevelBound)
  (zariskiLimitInput : G.zariskiLimit)
  (uniformLevelExistence : MixedShimura2.Special2.UniformLevelExistenceCondition)
  (lcm : MixedShimura2.Special2.BoundedLieHullStatement)
  (sublinearHeight : Z.AuxiliaryHeightSublinear)
  (plus : Z.ExistsAdaptedTranscendenceBasis)
  (etaLiftingAndAlgebraicity : Z.uniformGeneralTypeBound)
  (galoisAction : Z.GaloisActionOnDomainPoints)
  (thetaRigidityInput : Z.thetaRigidity)
  (coordinateBound : ∀ S, H.uniformCoordinateSystemBound S)
  (torsionOfKernel : ∀ S, uniformKernelLevelBound S → torsionLevelFromThreeBounds S)
structure AllInputs : Prop where
  (expansionContext : ExpansionContextExists)
  (frameTransport : frameTransportUnderBasisChange)
  (fundamentalCover : FundamentalSetCover)
  (schemeConjugation : ∀ S, SchemeConjugationCompatibility S)
  (specialAxioms : SpecialSubvarietyAxioms)
  (localParametrization : SpecialLocalParametrization)
  (countableUnion : AnalyticCountableUnionCriterion)
  (projectionDimension : ProjectionDimensionBound)
  (complexityFiniteness : BoundedComplexityFiniteness)
  (liftDimension : LiftDimensionFormula)
  (productModel : ProductModelCriterion)
  (productAndOrbit : ProductModelAndOrbitCriterion)
  (coordinateComparison : CoordinateComparisonAndActionGraphs)
  (localFiniteness : LocalFinitenessOfTranslates)
  (sliceGrowth : CountableFieldSliceGrowthBound)
  (alg : SliceDimensionReduction)
  (specialPointDensity : SpecialPointDensity)
  (algebraicThetaRatios : SpecialThetaRatiosAlgebraic)
  (spec : SchemeSpecializationReduction)
  (two : ProductCompatibility4)
  (closedCorrespondence : ProductCorrespondenceClosedOverField)
  (curveCriterion : CurveTranscendenceBound → SliceSubvarietyAndDimension → CurveCriterionForLift)
  (fiberOfNoLift : SliceSubvarietyAndDimension → FiberConditionOfNoLift)
  (curveFromCounting : CountingGivesAnalyticCurve)
  (countingAndFamilies : CountingAndFamilyBoundReduction)
  (sliceCorrespondence : SliceSubvarietyAndDimension → SliceCorrespondenceWithDimension)
  (familyAndCover : SliceSubvarietyAndDimension → FamilyCriterionAndCountableCover)
  (wz : ComparisonAssembly)
  (ar : SpecialLiftAssembly)
  (em : ArithmeticLiftAssembly)
  (core : uniformLevelBound)
  (finitenessOfLift : optFiniteOfCoreAndLift)
  (ind : FinalLiftAssembly)
  (localCharts : LocalChartFamilyExists)
  (familyRealization : FamilyPointRealization)
  (blockForm : FamilyRepresentationBlockForm)
  (kin : FamilyCriterionAssembly)
  (as : UniformizationFromInputs)
  (vectorField : AnalyticVectorFieldData)
  (chartBounds : ChartBoundsAssembly)
  (interp : GeometryFromTransportAndInverse)
  (fiberHeight : UniformFiberHeightBound)
  (rootDiscriminant : RootDiscriminantBound)
  (thetaHeight : ThetaHeightComparison)
  (arith : PolynomialBoundAssembly)
  (heightByDiscriminant : DiscriminantEstimateAssembly)
  (extensionHeightStep : FieldExtensionHeightStep)
  (stabilizerBound : StabilizerSubspaceBound)
  (bracketTransfer : CartanTransferAlongBracket)
  (smallOrValuation : uniformBoundsImplyConclusion)
  (emb : coordinateEmbeddingExists)
  (dom : embeddingDomainCorrespondence)
  (aut : domainAutomorphismProperties)
  (closureAndSeparation : formClosureAndSeparation)
  (grp : compatibleLevelsExist)
  (growthClosed : CoordinateClosedImpliesGrowthClosed)
  (coordinateClosed : FormClosedImpliesCoordinateClosed)
  (distinguishedSubvarieties : distinguishedSetsAreSubvarieties)
  (st : mixedShimuraReduction)
theorem zilber_pink_of_exists_parameter (o : CompatibilityConditions)
    (n : AllInputs) : ConclusionFromUniformKernel := by
  rintro ⟨S, e⟩
  have al := n.alg n.frameTransport n.specialAxioms n.localParametrization
    n.coordinateComparison n.localFiniteness n.sliceGrowth
  have sp := fun S =>
    n.spec o.conj n.frameTransport n.fundamentalCover n.specialAxioms
      n.localParametrization n.countableUnion n.complexityFiniteness
      n.productAndOrbit n.coordinateComparison al n.specialPointDensity
      n.algebraicThetaRatios S (n.schemeConjugation S)
  have as := n.as o.atlas o.en o.normalizedEvaluation o.implicitData o.sectionData o.core
    n.specialAxioms n.countableUnion n.projectionDimension n.localCharts
    (n.kin o.commutatorSpan o.coverTranscendence n.familyRealization n.blockForm)
  have hFamilyAndCover := n.familyAndCover al
  have ge := n.interp n.frameTransport n.specialAxioms n.countableUnion
    n.coordinateComparison al hFamilyAndCover
    (n.chartBounds o.zariskiLimitInput n.frameTransport n.specialAxioms
      n.localParametrization n.countableUnion n.coordinateComparison al hFamilyAndCover
      n.closedCorrespondence n.localCharts as n.vectorField)
  have nb := n.countingAndFamilies n.expansionContext n.frameTransport n.fundamentalCover
    n.specialAxioms n.countableUnion n.productAndOrbit n.coordinateComparison al n.two
    (n.curveCriterion as al) n.curveFromCounting
  have hSmallOrValuation :=
    n.smallOrValuation n.stabilizerBound n.bracketTransfer S (o.coordinateBound S) e
  have sz := n.heightByDiscriminant o.sublinearHeight o.plus o.etaLiftingAndAlgebraicity
    o.galoisAction o.thetaRigidityInput n.rootDiscriminant S
  have hInertAlternative :=
    n.extensionHeightStep o.red o.quadraticProjection o.conj o.m0 o.k o.dominatingVector
      o.t1 o.t2 o.frameOrbitBound o.galoisSupportAndDegree o.stepDescent o.blockBounds
      o.preservesLeaves n.rootDiscriminant S hSmallOrValuation sz
  exact n.st o.base n.frameTransport n.specialAxioms hFamilyAndCover n.emb n.dom n.aut
    n.closureAndSeparation n.grp n.growthClosed n.coordinateClosed n.distinguishedSubvarieties
    sp n.productAndOrbit al ⟨S,
    n.ind n.core n.finitenessOfLift
      (n.wz n.frameTransport n.specialAxioms n.liftDimension al hFamilyAndCover ge
        (n.sliceCorrespondence al))
      (n.ar o.conj n.frameTransport n.fundamentalCover n.specialAxioms
        n.complexityFiniteness n.liftDimension al n.schemeConjugation
        (n.sliceCorrespondence al))
      (n.em n.specialAxioms n.productModel n.coordinateComparison al)
      n.productAndOrbit al ge nb.2 S (sp S)
      (n.arith o.uniformLevelExistence o.lcm n.fiberHeight n.rootDiscriminant
        n.thetaHeight n.frameTransport n.specialAxioms n.productModel n.productAndOrbit
        al (n.fiberOfNoLift al) nb.1 S (n.schemeConjugation S) (sp S)
        hSmallOrValuation sz hInertAlternative (o.torsionOfKernel S e))⟩
end MixedShimura3
