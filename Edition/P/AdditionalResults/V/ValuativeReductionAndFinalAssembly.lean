/- Reading edition
Defines residue maps of valuation rings and reductions of iterated dynamical points,
states transcendence-degree consequences, and assembles bundled hypotheses into the main
combined theorem through chained implications.
-/

import P.AdditionalResults.T.ThetaUniformizationSmallPointsChain
import P.AdditionalResults.T.TopLevelHyperbolicityAssembly

set_option autoImplicit false
noncomputable section
namespace Bound2.T
open MvPolynomial Filter Coordinates4 Bound2.A
open BoundContext (defectIdeal translateWitt embed2 Over IsValuationCenter)

section
variable {Ω k ι : Type} [Field Ω] [Algebra ℂ Ω] [Field k] [Algebra ℂ k] {O : ValuationSubring Ω} (ρ : O →+* k)
def IsDominantMap : Prop := Function.Surjective ρ ∧ (∀ a, ρ a = 0 ↔ O.valuation a < 1) ∧ ∀ c : ℂ, ∃ h : algebraMap ℂ Ω c ∈ O, ρ ⟨_, h⟩ = algebraMap ℂ k c
def IsNormalizedProjectiveReduction (y : ι → Ω) (j : ι) (z : ι → k) : Prop := y j ≠ 0 ∧ ∃ h : ∀ i, y i / y j ∈ O, z = fun i => ρ ⟨_, h i⟩
end
def ValuationSpecializationProperties2 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (O : ValuationSubring Ω), (Over ℂ O → ∃ (k : Type) (_ : Field k) (_ : Algebra ℂ k) (ρ : O →+* k), IsDominantMap ρ) ∧
  ∀ (k ι : Type) [Field k] [Algebra ℂ k] [Fintype ι] (ρ : O →+* k), IsDominantMap ρ → (∀ y : ι → Ω, y ≠ 0 → ∃ j z, IsNormalizedProjectiveReduction ρ y j z) ∧ ∀ y : ι → O, IsValuationCenter O (fun i => (y i : Ω)) (defectIdeal ℂ (ρ ∘ y)) ∧
    ∀ P : Place2 ι, ∃ h : aeval (fun i => (y i : Ω)) P ∈ O, ρ ⟨_, h⟩ = aeval (ρ ∘ y) P
def SpecializedOrbitPairIdealIntersection : Prop := ∀ (W : W.DynamicalFieldData) (O : W.V) (k : Type) [Field k] [Algebra ℂ k] (ρ : O →+* k) d d' (C : HomogeneousConeEndomorphism d) (C' : HomogeneousConeEndomorphism d') y y' j j' z z' a a' b (c c' : W.Ω), 2 ≤ d → 2 ≤ d' → Bound2.W.HasDenseRange O →
  IsDominantMap ρ → 0 < b → C.J ≤ defectIdeal ℂ y → C'.J ≤ defectIdeal ℂ y' → ⇑(W.s ^ b) ∘ y = c • polynomialIterate2 C.F a y → ⇑(W.s ^ b) ∘ y' = c' • polynomialIterate2 C'.F a' y' → IsNormalizedProjectiveReduction ρ y j z → IsNormalizedProjectiveReduction ρ y' j' z' →
    C.J ≤ defectIdeal ℂ z ∧ selectRows y y' ≤ selectRows (polynomialIterate2 C.F a y) (polynomialIterate2 C'.F a' y') ∧ (∀ n, selectRows y y' ≤ selectRows (polynomialIterate2 C.F (a * n) z) (polynomialIterate2 C'.F (a' * n) z')) ∧ ∀ g ∉ selectRows y y', ∃ n, g ∉ selectRows (polynomialIterate2 C.F (a * n) z) (polynomialIterate2 C'.F (a' * n) z')
def BoundedModelPairsDerivation : Prop := BihomogeneousIdealProperties → ProjectiveIterateProperties → ValuationSpecializationProperties2 → SpecializedOrbitPairIdealIntersection
def ReductionTranscendenceDegree : Prop := ∀ (W : W.DynamicalFieldData) (O : W.V) (k : Type) [Field k] [Algebra ℂ k] (ρ : O →+* k) d (C : HomogeneousConeEndomorphism d) y j z (K : W.F) (n : ℕ), 2 ≤ d → Bound2.W.HasDenseRange O → IsDominantMap ρ → IsProjectivelyCompatibleOrbitPoint W C y → IsNormalizedProjectiveReduction ρ y j z →
  Bound2.W.IsClosedInvariantField K → Bound2.W.algebraicClosureOfSet (embed2 y) = K → Bound2.W.HasCenterDimension O K n → translateWitt ℂ (embed2 z) = n ∧ translateWitt ℂ (embed2 y) = Bound2.W.transcendenceDegree K
def ReductionDegreeDerivation : Prop := W.CommonDominatingModelExists → ConeAndEscapeRateProperties → PrimeIdealAndTranscendenceProperties → PairSpecializationDegreeBound → ProjectiveIterateProperties → ValuationSpecializationProperties2 → SpecializedOrbitPairIdealIntersection → ReductionTranscendenceDegree
def PairDegenerationCriterion : Prop := ∀ N d (f : ProjectiveEndomorphism ℂ N d) Y a j M (θ : ProjectiveEndomorphism ℂ M (d ^ j)) B (H : AbelianUniformization θ B) A (Ω k : Type) [Field Ω] [Algebra ℂ Ω] [Field k] [Algebra ℂ k]
  (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω) (x' : Fin (N + 1) → k) (c' : Fin (M + 1) → k), 2 ≤ d → 1 ≤ j → IsConeVariety Y → Std H → AuxiliaryBounds H → x ≠ 0 → c ≠ 0 → x' ≠ 0 → c' ≠ 0 →
  NonvanishingLocus c = B → NonvanishingLocus x' = f.map_mem2^[a] '' Y → IsAlgebraicallyClosedUnderAction (embed2 x) (embed2 c) → translateWitt ℂ (embed2 x') + translateWitt ℂ (embed2 c) = translateWitt ℂ (embed2 c') + translateWitt ℂ (embed2 x) → hasDenseSmallPoints A θ (NonvanishingLocus c') → selectRows x c ≤ selectRows (polynomialIterate2 f.F j x) (polynomialIterate2 θ.F 1 c) →
  (∀ n, selectRows x c ≤ selectRows (polynomialIterate2 f.F (j * n) x') (polynomialIterate2 θ.F (1 * n) c')) → (∀ g ∉ selectRows x c, ∃ n, g ∉ selectRows (polynomialIterate2 f.F (j * n) x') (polynomialIterate2 θ.F (1 * n) c')) → IsSpecialByCorrespondence f Y
def PairCriterionDerivation : Prop := NearIdentitySymmetryExtension → HeightAndCanonicalHeightLaws → PrimeIdealAndTranscendenceProperties → BihomogeneousIdealProperties → PairSpecializationDegreeBound → ProjectiveIterateProperties → ProjectiveGenericPointCorrespondence → BiProjectiveGenericPointCorrespondence → SmallPointsCoveredByCosets → PairDegenerationCriterion
def AllSetupsSatisfyTarget : Prop := ∀ H, W.FinalReductionFromSaturation H
def FinalStatementDerivation : Prop := GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → ExistsSplitModelOfIterateImage → DenseSmallHeightImpliesModelSmall → EventualHeightComparison → HeightAndCanonicalHeightLaws → ProjectiveIterateProperties → ProjectiveGenericPointCorrespondence → ValuationSpecializationProperties2 → SpecializedOrbitPairIdealIntersection → ReductionTranscendenceDegree → PairDegenerationCriterion → AllSetupsSatisfyTarget

structure HeightAndDynamicsFacts : Prop where
  (dot_killing_invariant : A.GenericFilterBasicFacts) (hNeZero60 : A.HeightBasicProperties) (ht : A.GenericHeightBoundOfSubordination) (hh : A.CanonicalHeightAndIterateProperties) (dom : A.GenericFilterMapOfRationalEvaluation) (rightEmbeddedSubgroup : A.jacobianBoundUnderEmbedding) (dominance_iff_algebraic : A.DominanceIffAlgebraic) (nonemptyBases : A.boundedCommonFieldExtension) (spanGrowth : A.GradedSpanGrowth) (domainData : A.IdealConjugationInvariance) (fin : A.ScaleChainInvariantUnderReindexing) (mu : A.InvariantMeasureProperties) (jetRows : A.EquidistributionHeightAndPushforward) (volumeAux : A.TwistedSumMeasureIdentity) (ratData : A.ClosedSetRegularity)
  (free : A.GenericCompatibilityCriterion) (cs : A.ConeAndEscapeRateProperties) (modelAux : A.ExistsSplitModelOfIterateImage) (modelBound : A.DenseSmallHeightImpliesModelSmall) (fiberPoly : A.EventualHeightComparison) (coneInput : A.ConePotentialAndCharts) (rk : A.AffineImageClosureDimensionBound) (pre : A.frameReductionExists) (galoisTransport3 : A.TorsionImpliesDenseSpecialisations) (lieBound : A.AnalyticImageProperties) (symmetryExt : A.NearIdentitySymmetryExtension) (rat : A.LatticeSpanOrLargerSubspaceInClosure)
  (dim : V.AlgebraicDimensionProperties) (rootData6 : V.EntireMapAnalyticityAndUniqueness) (factDim : V.DerivativeRankLeImageDimension) (sectionBound3 : V.LatticeEndomorphismFiniteIndex) (structProps2 : V.QuadraticFunctionProperties) (cone : V.UniformizationBasicFacts) (scaledMixedDiscriminant : K.MixedDiscriminantProperties) (chain : K.HolomorphicPullbackProperties) (chainAux : K.PlurisubharmonicExamples) (mixedMongeAmpereMeasure : K.MeasureStatement) (one : K.StandardMongeAmpereDensityAndMoments)
  (existence2 : Z.PrincipalOpenAndNormalizationProperties) (conn : Z.DensePreconnectedPrincipalOpen) (localData6 : Z.AdmissibleWeightClosure) (glue : Z.LocalMeasureComparison) (jac : Z.existsUnitJacobianMinor) (mod : W.CommonDominatingModelExists)
structure AuxiliaryLemmaBundle : Prop where
  (hk : HeightBasicProperties → CanonicalHeightAndIterateProperties → HeightAndCanonicalHeightLaws) (frob : HeightBasicProperties → PrimeLogBoundOfVanishingSum) (pow : GenericFilterBasicFacts → ProportionalPowersOfFailedInduction) (lin : EqualPowersOfSmallHeightDerivation) (frobLin : MultiplicativeDependenceDerivation) (linearResult : SmallHeightDependenceReduction) (gp : PrimeIdealAndTranscendenceProperties) (inj : GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → AlgebraicityOfFiniteFiberImages) (heightInj : FiniteFiberBoundsDerivation) (gpLift : PrimeIdealAndTranscendenceProperties → AnalyticImageDimensionBound)
  (trans : GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → IdealConjugationInvariance → PrimeIdealAndTranscendenceProperties → Z.DensePreconnectedPrincipalOpen → GenericDensityAndConjugationInvariance) (heightProps : GenericFilterBasicFacts → HeightBasicProperties → MeasureGrowthDominationAe) (secAux : GenericFilterBasicFacts → GenericAlgebraicLiftPolynomial) (copy : IndependentEmbeddingCopies) (mat : ProductOneForcesAlgebraic) (chart2 : Z.PrincipalOpenAndNormalizationProperties → Z.DensePreconnectedPrincipalOpen → LocalChartsInOpenSets) (ql : QuadraticHeightLaws) (quadLaw : PositiveDefiniteRankGrowthBound)
  (baseAux : BoundedEntireQuotientConstant) (multCompat : HolomorphicFamilyEstimatesDerivation) (hPolyLift : InvariantAffineSectionExists) (proj : SubspaceGeometryProperties) (projAux : ExponentRelationLinearization) (groupData : PrimeIdealAndTranscendenceProperties → BihomogeneousIdealProperties) (groupAux : SpecializationBoundDerivation) (embedAux : GenericFilterBasicFacts → CanonicalHeightAndIterateProperties → jacobianBoundUnderEmbedding → DominanceIffAlgebraic → ProjectiveIterateProperties)
  (heightCore : GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → PrimeIdealAndTranscendenceProperties → BihomogeneousIdealProperties → GenericDensityAndConjugationInvariance → ProjectiveIterateProperties → V.AlgebraicDimensionProperties → ProjectiveGenericPointCorrespondence) (etaleAux : GenericFilterBasicFacts → GenericFilterMapOfRationalEvaluation → PrimeIdealAndTranscendenceProperties → BihomogeneousIdealProperties → GenericDensityAndConjugationInvariance → V.AlgebraicDimensionProperties → BiProjectiveGenericPointCorrespondence)
structure ThetaDerivations : Prop where
  (coneAux : BasicFactsFromThetaImage) (face : ThetaHeightLawsDerivation) (embeddingData2 : QuadraticPotentialDerivation) (coneBound : ToricLogApproxDerivation) (faceRat : RiemannFormDerivation) (extensionAux2 : ProductImageClosedDerivation) (relativeAlgebraicClosure : ClosureRationalityDerivation) (projBound : TorsionClosureDerivation) (inverseAux : GaloisConjugateSetupDerivation) (inv : AnalyticLiftDerivation) (faceBound : HeightParallelogramDerivation)
  (ld : LocalMeasureDensityDerivation) (volumeData : EquidistributionExistenceDerivation) (supp : FullSupportDerivation) (chartBound : LocalChartDerivation) (chartAux2 : DifferenceChartDerivation) (supportAux : DifferenceIdealDerivation) (levelData7 : DegreeGrowthDerivation) (supportBound : DifferenceDimensionDerivation) (rationalBound : LinearSubspaceDerivation) (rationalAux : LatticeSpannedDerivation) (projFace : AlgebraicTranslateDerivation) (groupLawAux : SmallPointCosetDerivation)
  (injAux : ToricFiberClosureDerivation) (finj : ProjectionSmallnessDerivation) (fiberData : IndependentConjugatesDerivation) (vert : MultiplicativeRelationDerivation) (coneData : OrbitLogBoundDerivation) (coneHeight : LogBoundedMeasureDerivation) (faceInjection : NormDominationTransferDerivation) (sectionAux : MonomialLogBoundDerivation) (sec : ExpCoordinateFinitenessDerivation) (cls : OrbitStructureDerivation) (classAux : OpenFiberDensityDerivation)
  (tor : PreperiodicityTransferDerivation) (torAux : GenericStructureDerivation) (torsionStep : CosetCoveringDerivation) (res : ValuationSpecializationProperties2) (pair : BoundedModelPairsDerivation) (pairAux : ReductionDegreeDerivation) (finalStep3 : PairCriterionDerivation) (gamma : FinalStatementDerivation)
theorem main_conclusions_of_auxiliary_implications (G : HeightAndDynamicsFacts) (a : AuxiliaryLemmaBundle) (b : ThetaDerivations) : smallHeightMultiplicativeDependence ∧ DifferenceTriplesUnderConjugation ∧ SmallPointsCoveredByCosets ∧ AllSetupsSatisfyTarget := by
  have hk := a.hk G.hNeZero60 G.hh
  have frobLin := a.frobLin G.dot_killing_invariant G.hNeZero60 hk (a.lin G.dot_killing_invariant G.hNeZero60 hk (a.frob G.hNeZero60) (a.pow G.dot_killing_invariant))
  have gp := a.gp
  have inj := a.inj G.dot_killing_invariant G.dom
  have gpLift := a.gpLift gp
  have trans := a.trans G.dot_killing_invariant G.dom G.domainData gp G.conn
  have chart2 := a.chart2 G.existence2 G.conn
  have groupData := a.groupData gp
  have groupAux := a.groupAux gp groupData
  have embedAux := a.embedAux G.dot_killing_invariant G.hh G.rightEmbeddedSubgroup G.dominance_iff_algebraic
  have heightCore := a.heightCore G.dot_killing_invariant G.dom gp groupData trans embedAux G.dim
  have coneAux := b.coneAux G.cone
  have face := b.face G.hNeZero60 hk G.cone
  have embeddingData2 := b.embeddingData2 G.ratData G.coneInput G.structProps2 coneAux
  have coneBound := b.coneBound G.ratData G.coneInput G.structProps2 G.cone coneAux
  have relativeAlgebraicClosure := b.relativeAlgebraicClosure coneAux (b.extensionAux2 G.lieBound G.factDim coneAux)
  have projBound := b.projBound G.cone a.hPolyLift coneAux face embeddingData2 relativeAlgebraicClosure
  have inverseAux := b.inverseAux G.domainData gp coneAux projBound
  have inv := b.inv G.rootData6 coneAux
  have faceBound := b.faceBound G.hNeZero60 G.hh hk (a.heightInj G.dot_killing_invariant G.hNeZero60 G.ht G.rightEmbeddedSubgroup G.dominance_iff_algebraic hk gp inj) coneAux face relativeAlgebraicClosure
  have ld := b.ld G.ratData G.scaledMixedDiscriminant G.chain G.chainAux G.mixedMongeAmpereMeasure G.localData6 G.glue a.ql embeddingData2
  have volumeData := b.volumeData G.spanGrowth G.mu G.one G.chainAux G.mixedMongeAmpereMeasure
  have supp := b.supp G.dot_killing_invariant G.domainData G.rightEmbeddedSubgroup G.nonemptyBases G.spanGrowth G.volumeAux G.jac gp chart2 a.quadLaw coneAux inverseAux inv ld
  have chartBound := b.chartBound G.dot_killing_invariant chart2 coneAux inv
  have chartAux2 := b.chartAux2 G.rootData6 coneAux chartBound
  have supportBound := b.supportBound G.dot_killing_invariant G.domainData G.rightEmbeddedSubgroup G.nonemptyBases G.spanGrowth G.fin G.volumeAux hk gp volumeData inverseAux faceBound (b.supportAux G.dot_killing_invariant G.dom G.dominance_iff_algebraic gp inj gpLift trans coneAux relativeAlgebraicClosure chartAux2) (b.levelData7 G.dot_killing_invariant gp gpLift a.quadLaw ld chartAux2)
  have groupLawAux := b.groupLawAux hk gp heightCore relativeAlgebraicClosure supportBound (b.rationalBound G.dot_killing_invariant G.rootData6 gpLift coneAux chartBound) (b.rationalAux G.rat G.dim G.rootData6 G.factDim coneAux)
    (b.projFace G.hh hk G.sectionBound3 G.cone a.proj face embeddingData2 (b.faceRat G.ratData coneAux embeddingData2) faceBound)
  have injAux := b.injAux G.dot_killing_invariant G.dom inj heightCore coneAux relativeAlgebraicClosure
  have finj := b.finj G.dot_killing_invariant G.rightEmbeddedSubgroup G.dominance_iff_algebraic G.fin hk gp face
  have vert := b.vert gp frobLin a.copy a.mat (b.fiberData G.dot_killing_invariant G.dom G.hNeZero60 G.free hk gp coneAux face finj)
  have coneHeight := b.coneHeight G.dot_killing_invariant G.domainData G.hNeZero60 G.hh hk gp G.cone (a.heightProps G.dot_killing_invariant G.hNeZero60) coneAux (b.coneData G.dot_killing_invariant G.domainData G.symmetryExt G.cone trans heightCore coneAux coneBound)
  have sectionAux := b.sectionAux G.dot_killing_invariant G.rightEmbeddedSubgroup G.dominance_iff_algebraic hk gp volumeData injAux coneHeight (b.faceInjection G.dot_killing_invariant G.dom G.rightEmbeddedSubgroup G.dominance_iff_algebraic G.jetRows hk gp trans heightCore coneAux face volumeData supp injAux)
  have sec := b.sec G.dot_killing_invariant G.dom G.structProps2 (a.secAux G.dot_killing_invariant) (a.multCompat a.baseAux) heightCore coneAux coneBound sectionAux
  have torsionStep := b.torsionStep G.dot_killing_invariant G.symmetryExt G.rk G.pre G.dim G.rootData6 G.cone hk gp a.projAux heightCore coneAux (b.cls G.cone coneAux) (b.classAux G.dot_killing_invariant G.dom G.cone heightCore coneAux)
    (b.tor G.dot_killing_invariant G.hNeZero60 G.hh G.galoisTransport3 hk G.cone heightCore face finj) (b.torAux G.dot_killing_invariant G.dom hk gp heightCore coneAux face groupLawAux injAux vert sec)
  have pair := b.pair groupData embedAux b.res
  exact ⟨a.linearResult frobLin, projBound, torsionStep, b.gamma G.dot_killing_invariant G.dom G.modelAux G.modelBound G.fiberPoly hk embedAux heightCore b.res pair (b.pairAux G.mod G.cs gp groupAux embedAux b.res pair)
    (b.finalStep3 G.symmetryExt hk gp groupData groupAux embedAux heightCore (a.etaleAux G.dot_killing_invariant G.dom gp groupData trans G.dim) torsionStep)⟩
end Bound2.T
