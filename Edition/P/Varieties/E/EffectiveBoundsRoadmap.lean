/- Reading edition
Defines definability statements for sections, approaches and projections, bundles the
imported foundations and search results, and records the roadmap of implications assembled
into the combined explicit bounds.
-/

import P.Varieties.E.EffectiveFinitenessStatementsPart2

noncomputable section

open MvPolynomial Complexes.FirstOrder3 SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E ProjectiveVarieties2.B

namespace ProjectiveVarieties2.C

def SectionDefinability : Prop := ForAllBoundedPolynomialSystems fun Γ _ _ _ _ G => ∀ n d m e, bigN Γ n → bigN Γ d → bigN Γ m → bigN Γ e →
  (IsFormula Γ fun z => IsPrimeToDegree (e z) (G z)) ∧ IsFormula Γ fun z => HasSeparatingSections (n z) (d z) (m z) (e z) (G z)

def ApproachDefinability : Prop := ForBoundedPolynomialFamilies fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), bigN Γ E →
  bigN Γ b → bigN Γ p → Vec2 Γ y → Vec2 Γ τ → IsFormula Γ fun a => HasBoundedLinearApproach (E a) (b a) (y a) (τ a)

def ProjectionDefinability : Prop := ForAllBoundedSystemData fun Γ D k => ∀ (p : Γ.α → ℕ) (τ : ∀ z, Fin (p z) → ℂ), bigN Γ p → Vec2 Γ τ →
  IsFormula Γ fun z => HasBoundedProjection (D z).n (k z) (D z).G (D z).y (τ z)

structure CoreFoundations : Prop extends ImportedFoundations, ArithmeticToolkit where
  conductorInput : LinearNormalizationExists
  conductor : JacobianConductorProperty
  isSmooth_iff_imported : SmoothnessJacobianCriterion
  recursionAux : CanonicalFormCriterion
  jacobianInput : EffectiveProjectiveNullstellensatz
  gridAux : BoundedRightInverse
  gridInput : SmallIdealGenerators
  valuationInput : ComputableMonotoneMajorant
  directionAux : RationalExpressionHeightBound
  baseExport : chartIntegralityStatement
  areaExport : GenericPointBaseChange
  periodExport : GenericPointExistence
  fieldData5 : ExistsHypersurfaceModel
  secondExport : SemilinearAutomorphismUnique
  uniformBound4 : ExistsGenericFrame
  patchCompatibility : PointHeightBoundsAndGeneralType
  traceDual : SmoothHypersurfaces2.TraceDualDenominatorBounds
  hull : SmoothHypersurfaces2.BoundedUnramifiedGaloisClosure
  level : UniformPoints2.GeneralPosition2.Bounded2
  maps : UniformPoints2.GeneralPosition2.FiniteGeneralTypeEmbeddings

structure SearchFoundations : Prop extends DefinabilityToolkit where
  searchInput : CoefficientLaws
  searchAux : PolynomialClosureLaws
  jointSearchAux : SmoothnessDataDefinable

structure ProofRoadmap : Prop where
  gauge : CoreFoundations → HasFrameWitness
  asympRestrict : CoreFoundations → HasFrameWitness → SectionsImplyGeneralType
  foundation : CoreFoundations → ValuativeHomogeneousLift
  asympLift : CoreFoundations → HasFrameWitness → ValuativeHomogeneousLift → GeneralTypeYieldsSections
  baseTheory : CoreFoundations → PrimeIffPrimeToDegree
  branchA : SearchFoundations → SectionDefinability
  branchB : SearchFoundations → ApproachDefinability
  branchC : SearchFoundations → ProjectionDefinability
  branchCombine : SearchFoundations → SectionDefinability → ApproachDefinability → ProjectionDefinability → UniformOverData FiltrationYieldsApproach
  auxBound2 : CoreFoundations → LogDerivativeDecomposition → EventuallyBoundedApproach
  auxHeight3 : CoreFoundations → ApproachBaseChangeIff
  auxDegree : CoreFoundations → NonarchimedeanProductBound
  auxSize : CoreFoundations → EventuallyBoundedProjection
  auxCount : CoreFoundations → ProjectionHeightModel
  auxFinite : CoreFoundations → IntegralModelWitnesses
  completeness : CoreFoundations → IntegralLogTensorExpansion → SectionsImplyGeneralType → PrimeIffPrimeToDegree → EventuallyBoundedApproach → ApproachBaseChangeIff → EventuallyBoundedProjection → IntegralModelWitnesses → E.HasEventualBound FiltrationYieldsApproach
  combine5 : CoreFoundations → GeneralTypeYieldsSections → PrimeIffPrimeToDegree → ApproachBaseChangeIff → ApproachHeightBound → ProjectionHeightModel → IntegralModelWitnesses → UniformlyBounded2 FiltrationYieldsApproach → IntegralModelHeightRelation
  joint : CoreFoundations → NormalizedIntegralGenerators
  jointInput2 : CoreFoundations → IntegralModelHeightRelation → NormalizedIntegralGenerators → BoundedRelationWithSupport
  finiteness2 : CoreFoundations → BoundedRelationWithSupport → BirationalClassCount
  tailBound2 : CoreFoundations → AutomorphismCountBound
  explicitConst : CoreFoundations → BoundedRamificationFieldCount
  explicitBound : CoreFoundations → FamilyCountByFields
  effective : CoreFoundations → BoundedRelationWithSupport → BirationalClassCount → AutomorphismCountBound → BoundedRamificationFieldCount → FamilyCountByFields → MainTheorems.ComputableFinitenessBound
  inst : CoreFoundations → MainTheorems.ModelImpliesDerivationGenerated

theorem combine_explicit_coordinate_bounds (o : CoreFoundations) (f : SearchFoundations) (q : ProofRoadmap) (equation4 : E.ComputableFormRepresentationBound) (hGrowthExport : IntegralLogTensorExpansion) (hCoordInput : LogDerivativeDecomposition)
    (hBoundAux10 : ApproachHeightBound) : MainTheorems.ComputableFinitenessBound :=
  have hGauge := q.gauge o
  have hCoordEstimate3 := q.asympRestrict o hGauge
  have hCoordAux9 := q.foundation o
  have hCoordDerived := q.asympLift o hGauge hCoordAux9
  have hCoordCondition2 := q.baseTheory o
  have hFormData := q.branchA f
  have hFormCondition2 := q.branchB f
  have hFormAux5 := q.branchC f
  have hFormInputs := q.branchCombine f hFormData hFormCondition2 hFormAux5
  have hCoordInputBound := q.auxBound2 o hCoordInput
  have hCoordControl := q.auxHeight3 o
  have hCoordConstraint := q.auxSize o
  have hCoordReduction := q.auxCount o
  have hCoordSpec4 := q.auxFinite o
  have hRepresentationInputs := q.completeness o hGrowthExport hCoordEstimate3 hCoordCondition2 hCoordInputBound hCoordControl hCoordConstraint hCoordSpec4
  have hRepresentationBound2 := equation4 _ hFormInputs hRepresentationInputs
  have hCombinedBound3 := q.combine5 o hCoordDerived hCoordCondition2 hCoordControl hBoundAux10 hCoordReduction hCoordSpec4 hRepresentationBound2
  have hEstimateAux11 := q.joint o
  have hExplicitEstimate := q.jointInput2 o hCombinedBound3 hEstimateAux11
  have hDerivedEstimate3 := q.finiteness2 o hExplicitEstimate
  have hEffectiveData := q.tailBound2 o
  have hEffectiveCondition := q.explicitConst o
  have hEffectiveAux := q.explicitBound o
  have hEffective2 := q.effective o hExplicitEstimate hDerivedEstimate3 hEffectiveData hEffectiveCondition hEffectiveAux
  hEffective2

end ProjectiveVarieties2.C
