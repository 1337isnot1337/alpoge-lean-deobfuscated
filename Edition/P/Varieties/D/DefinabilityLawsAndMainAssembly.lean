/- Reading edition
Packages closure laws for definable sets, polynomial families and form operations, defines
the derived definability statements, and assembles them into the main effective theorem.
-/

import P.Varieties.C.ComputableHeightBoundsForFormModels
import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.T.TranscendenceAndHeightInputs
import P.Hypersurfaces.F.FormulaClosureAndEffectiveFormResults

noncomputable section

open MvPolynomial Complexes.FirstOrder3 SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta

namespace ProjectiveVarieties2.E

abbrev IsSizeBounded2 (Γ : EncodedContext) (Z : Γ.α → Set ℂ) : Prop := DefinableSetFamily Γ fun a => {u : Unit → ℂ | u () ∈ Z a}

abbrev HasScaledHomogeneousFamily (Γ : EncodedContext) {J V : Γ.α → Type} [∀ a, NatCoded (J a)] [∀ a, NatCoded (V a)] (G : ∀ a, J a → MvPolynomial (V a) ℂ) : Prop :=
  IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => G z.1 z.2

def ForAllBoundedPolynomialSystems (Φ : ∀ (Γ : EncodedContext) (J : Γ.α → Type) [∀ a, NatCoded (J a)] [∀ a, Fintype (J a)] (N : Γ.α → ℕ)
    (_ : ∀ a, J a → Poly2 (N a) ℂ), Prop) : Prop := ForBoundedPolynomialFamilies fun Γ J _ _ => ∀ N G, bigN Γ N → HasScaledHomogeneousFamily Γ G → Φ Γ J N G

def CoefficientLaws : Prop := (ForBoundedPolynomialFamilies fun Γ V _ _ => (∀ y : ∀ a, V a → ℂ, Vec2 Γ y → IsSizeBounded2 Γ fun a => rangeWithZero (y a)) ∧
    ∀ Z (q : ∀ a, MvPolynomial (V a) ℂ) b, IsSizeBounded2 Γ Z → IsDefinablePolynomialFamily Γ q → bigN Γ b → (IsFormula Γ fun a => ∀ α, (q a).coeff α ∈ Z a) ∧
      (IsFormula Γ fun a => HasBoundedDegreeCoeffsIn (Z a) (b a) (q a)) ∧ (IsFormula Γ fun a => (q a).IsHomogeneous (b a)) ∧ IsFormula Γ fun a => q a = 0) ∧
  (ForAllBoundedPolynomialSystems fun Γ _ _ _ _ H => ∀ Z b f, IsSizeBounded2 Γ Z → bigN Γ b → IsDefinablePolynomialFamily Γ f → IsFormula Γ fun a => HasBoundedIdealRepresentation (Z a) (b a) (H a) (f a)) ∧
  ForBoundedPolynomialFamilies fun Γ J _ _ => ∀ (N b : Γ.α → ℕ) (P : ∀ a, (J a → Poly2 (N a) ℂ) → Prop), bigN Γ N → bigN Γ b →
    (∀ Δ σ (q : ∀ z, J (σ z) → Poly2 (N (σ z)) ℂ), HomogeneousSelfMap Γ Δ σ → HasScaledHomogeneousFamily Δ q → IsFormula Δ fun z => P (σ z) (q z)) →
      IsFormula Γ fun a => ∃ q, (∀ j, (q j).totalDegree ≤ b a) ∧ P a q

def PolynomialClosureLaws : Prop := (ForBoundedPolynomialFamilies fun Γ V _ _ => (∀ i : ∀ a, V a, Datum2 Γ i → IsDefinablePolynomialFamily Γ fun a => X (i a)) ∧
    (∀ t, AdmissibleSubspaceSequence Γ t → IsDefinablePolynomialFamily Γ fun a => (C (t a) : MvPolynomial (V a) ℂ)) ∧ (∀ f g : ∀ a, MvPolynomial (V a) ℂ, IsDefinablePolynomialFamily Γ f → IsDefinablePolynomialFamily Γ g →
      (IsDefinablePolynomialFamily Γ fun a => f a + g a) ∧ (IsDefinablePolynomialFamily Γ fun a => f a * g a) ∧ (IsDefinablePolynomialFamily Γ fun a => f a - g a) ∧
        (∀ k, bigN Γ k → IsDefinablePolynomialFamily Γ fun a => f a ^ k a) ∧ ∀ x, Vec2 Γ x → AdmissibleSubspaceSequence Γ fun a => eval (x a) (f a)) ∧
    (∀ (p : Γ.α → ℕ) (M : ∀ a, Fin (p a) × Fin (p a) → MvPolynomial (V a) ℂ), bigN Γ p → HasScaledHomogeneousFamily Γ M →
      IsDefinablePolynomialFamily Γ fun a => (Matrix.of fun i j => M a (i, j)).det) ∧
    ∀ (J : Γ.α → Type) [∀ a, NatCoded (J a)] [∀ a, Fintype (J a)] (G : ∀ a, J a → MvPolynomial (V a) ℂ), IsPrimrecBoundedIndex Γ J → HasScaledHomogeneousFamily Γ G →
      (IsDefinablePolynomialFamily Γ fun a => ∑ j, G a j) ∧ (IsDefinablePolynomialFamily Γ fun a => ∏ j, G a j) ∧ (∀ f, IsDefinablePolynomialFamily Γ f → IsDefinablePolynomialFamily Γ fun a => aeval (G a) (f a)) ∧
      ∀ (J' : Γ.α → Type) [∀ a, NatCoded (J' a)] (G' : ∀ a, J' a → MvPolynomial (V a) ℂ), HasScaledHomogeneousFamily Γ G' →
        HasScaledHomogeneousFamily Γ fun a => Sum.elim (G a) (G' a)) ∧
  ForAllBoundedPolynomialSystems fun Γ _ _ _ _ G => (DefinableSetFamily Γ fun a => {x | CoordinateFamily (G a) x}) ∧ ∀ c, bigN Γ c → HasScaledHomogeneousFamily Γ fun a => withJacobianMinors (c a) (G a)

def FormOperationLaws : Prop := ∀ (Γ : EncodedContext) (s N : Γ.α → ℕ), bigN Γ s → bigN Γ N →
  (∀ G : ∀ a, Fin (s a + 1) → Poly2 (N a) ℂ, HasScaledHomogeneousFamily Γ G → IsDefinablePolynomialFamily Γ fun a => determinantForm (G a)) ∧ ∀ F : ∀ a, MultiForm (s a) (N a) ℂ, IsDefinablePolynomialFamily Γ F →
    (∀ g : ∀ a, Matrix (Fin (N a)) (Fin (N a)) ℂ, (Vec2 Γ fun a (u : Fin (N a) × Fin (N a)) => g a u.1 u.2) →
      (IsDefinablePolynomialFamily Γ fun a => linearSubst4 (g a) (F a)) ∧ IsDefinablePolynomialFamily Γ fun a => matrixAction2 (g a) (F a)) ∧
    (∀ z, Vec2 Γ z → IsDefinablePolynomialFamily Γ fun a => specializeForm (F a) (z a)) ∧ IsFormula Γ fun a => ∀ Y, matrixAction2 Y (F a) = 0 → Y = 0

def AdaptedKernelDefinable : Prop := ForAllBoundedPolynomialSystems fun Γ _ _ _ _ G => ∀ n a b e, bigN Γ n → bigN Γ a → bigN Γ b → bigN Γ e →
  IsFormula Γ fun z => HasTangentPluckerForms (n z) (a z) (b z) (e z) (G z)

def SmoothnessDataDefinable : Prop := ForAllBoundedPolynomialSystems fun Γ _ _ _ _ G => ∀ c d e, bigN Γ c → bigN Γ d → bigN Γ e →
  (IsFormula Γ fun z => JacobianMinorLocalGeneration (c z) (d z) (e z) (G z)) ∧ IsFormula Γ fun z => LinearlyNormalAndGenerated (d z) (e z) (G z)

def LocalChartDefinable : Prop := ForAllBoundedPolynomialSystems fun Γ _ _ _ _ G => ∀ Z n a b e e', IsSizeBounded2 Γ Z → bigN Γ n → bigN Γ a → bigN Γ b → bigN Γ e → bigN Γ e' →
  IsFormula Γ fun z => ∃ γ, IsEffectiveCanonicalCertificate (Z z) (n z) (a z) (b z) (e z) (e' z) (G z) γ

def RationalCertificateDefinable : Prop := ForBoundedPolynomialFamilies fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), bigN Γ E →
  bigN Γ b → bigN Γ p → Vec2 Γ y → Vec2 Γ τ → IsFormula Γ fun a => HasBoundedFrameData (E a) (b a) (y a) (τ a)

def ForAllBoundedSystemData (Φ : ∀ (Γ : EncodedContext) (_ : Γ.α → SystemData3) (_ : Γ.α → ℕ), Prop) : Prop := ∀ (Γ : EncodedContext) (D : Γ.α → SystemData3) (k : Γ.α → ℕ),
  (bigN Γ fun z => (D z).s) → (bigN Γ fun z => (D z).N) → (bigN Γ fun z => (D z).n) → (bigN Γ fun z => (D z).d) →
  (bigN Γ fun z => (D z).a) → (bigN Γ fun z => (D z).b) → (bigN Γ fun z => (D z).e) → (bigN Γ fun z => (D z).T) → bigN Γ k →
  (HasScaledHomogeneousFamily Γ fun z => (D z).G) → (Vec2 Γ fun z => (D z).y) →
  (Vec2 Γ fun z (u : Fin (D z).N × Fin (D z).N) => (D z).g u.1 u.2) → Φ Γ D k

def UniformOverData (P : SystemData3 → ℕ → ℕ → Prop) : Prop := ForAllBoundedSystemData fun Γ D k => ∀ E, bigN Γ E → IsFormula Γ fun z => P (D z) (k z) (E z)

def GeometricPointDefinable : Prop := ForAllBoundedSystemData fun Γ D k => IsFormula Γ fun z => (D z).UniformBoundStatement4 (k z)

def CanonicalDataDefinable : Prop := ForAllBoundedSystemData fun Γ D k => IsFormula Γ fun z => HasIntegralGoodData (rangeWithZero (D z).y) (k z) (D z).e (determinantForm (D z).G)

def LabelSymmetryDefinable : Prop := ForAllBoundedSystemData fun Γ D k => ∀ (p : Γ.α → ℕ) (τ : ∀ z, Fin (p z) → ℂ), bigN Γ p → Vec2 Γ τ →
  IsFormula Γ fun z => HasBoundedCoordinateChange (k z) (determinantForm (D z).G) (D z).y (τ z)

def ComputableFormRepresentationBound : Prop := ∀ P, UniformOverData P → HasEventualBound P → UniformlyBounded2 P

def ArithmeticInputs : Prop := (∀ a, 0 < a → ExistsInvariantFormMetric a 0) ∧ SmoothCanonicalClassExists ∧ ProjectiveVarieties2.UniformFrameExistence ∧ JacobianDataOfFrames

structure ArithmeticToolkit : Prop where
  addClosure : ArithmeticComputability2
  interpolationInput : WordPolynomialBounds
  sized : Sized2
  transfer : HeightTransfer2
  valuationCriterion : DiagonalAbsoluteValueBounds
  diagonalRestriction : DiagonalRestrictionOfValuations
  heightBound19 : HeightScaleEstimates
  hNullstellensatz2 : UniformIdealPowerBound
  latticeBound2 : AnnihilatedElementSizeBound
  basisCoordinateBound : LatticeBasisCoordinateBound2
  galoisDescent : GaloisMatrixDescentBound
  localApproximation : LocalMatrixApproximationBound
  heightCounting : BoundedHeightCounting

structure DefinabilityToolkit : Prop extends GaloisBasis where
  log : JacobianOrPowerRatioBasis
  hUniformBound23 : UniformComputableBound
  more : FormulaClosureProperties
  denominatorInput : BoundedValueFormulas
  valuationInput2 : IndependenceAndDerivativeFormulas
  specializationInput : DiagonalRestrictionFormulas2
  extensionSearchResults : BoundedJacobianDataFormulas

structure EffectiveFormIngredients : Prop where
  conductorInput : DirectionsIncluded → ArithmeticToolkit → LinearNormalizationExists
  conductorAux : DirectionsIncluded → ArithmeticToolkit → JacobianConductorCriterion
  conductor : DirectionsIncluded → ArithmeticToolkit → LinearNormalizationExists → JacobianConductorCriterion → JacobianConductorProperty
  level : DirectionsIncluded → ArithmeticToolkit → JacobianConductorProperty → CanonicalFormExistence
  isSmooth_iff_imported : DirectionsIncluded → ArithmeticToolkit → SmoothnessJacobianCriterion
  recursionInput : DirectionsIncluded → ArithmeticToolkit → LinearNormalityCriterion
  recursionAux : DirectionsIncluded → ArithmeticToolkit → CanonicalFormCriterion
  recursiveConclusion : DirectionsIncluded → ArithmeticToolkit → Irred2 → CanonicalFormExistence → SmoothnessJacobianCriterion → LinearNormalityCriterion → CanonicalFormCriterion → EffectiveDataCriterion
  jacobianInput : DirectionsIncluded → ArithmeticToolkit → LinearNormalizationExists → EffectiveProjectiveNullstellensatz
  extensionInput : DirectionsIncluded → ArithmeticToolkit → GoodDataTransferAndReduction
  descentInput : DirectionsIncluded → ArithmeticToolkit → CertificateDescentToModel
  recursionSupplement : DirectionsIncluded → ArithmeticToolkit → EventualCertificatesExist
  searchInput : DefinabilityToolkit → CoefficientLaws
  searchAux : DefinabilityToolkit → PolynomialClosureLaws
  searchStep : DefinabilityToolkit → PolynomialClosureLaws → FormOperationLaws
  jointSearchInput : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → AdaptedKernelDefinable
  jointSearchAux : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → SmoothnessDataDefinable
  combineSearch : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → FormOperationLaws → AdaptedKernelDefinable → SmoothnessDataDefinable → GeometricPointDefinable
  searchStepInput : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → FormOperationLaws → CanonicalDataDefinable
  searchPair : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → LocalChartDefinable
  searchStepAux : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → FormOperationLaws → LabelSymmetryDefinable
  searchCondition : DefinabilityToolkit → RationalCertificateDefinable
  search : DefinabilityToolkit → ComputableFormRepresentationBound
  initialSearchResult : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → FormOperationLaws → UniformOverData StabilizerEntriesBounded
  recursiveSearchResult : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → GeometricPointDefinable → LocalChartDefinable → UniformOverData CertificateFromGeometricPoint
  extensionSearchResults : DefinabilityToolkit → GeometricPointDefinable → CanonicalDataDefinable → LabelSymmetryDefinable → UniformOverData BoundedJacobianCase ∧ (RationalCertificateDefinable → UniformOverData BoundedFrameCase)
  valuationInput : DirectionsIncluded → ArithmeticToolkit → ComputableMonotoneMajorant
  tensorValuationConsequence : DirectionsIncluded → ArithmeticToolkit → ExtendsToDualBasis → EventualFrameDataExists
  valuationAux : DirectionsIncluded → ArithmeticToolkit → FrameDataEmbeddingInvariant
  directionInput2 : DirectionsIncluded → ArithmeticToolkit → NonarchFrameBound
  directionAux : DirectionsIncluded → ArithmeticToolkit → RationalExpressionHeightBound
  initialComplete : DirectionsIncluded → ArithmeticToolkit → HasEventualBound StabilizerEntriesBounded
  recursiveComplete : DirectionsIncluded → ArithmeticToolkit → EffectiveDataCriterion → EventualCertificatesExist → HasEventualBound CertificateFromGeometricPoint
  extensionComplete : DirectionsIncluded → ArithmeticToolkit → EffectiveDataCriterion → GoodDataTransferAndReduction → ArithmeticInputs → HasEventualBound BoundedJacobianCase
  tensorComplete : DirectionsIncluded → ArithmeticToolkit → EffectiveDataCriterion → GoodDataTransferAndReduction → EventualFrameDataExists → FrameDataEmbeddingInvariant → logTensorOfPotentialGoodReduction → HasEventualBound BoundedFrameCase
  gridInput : DirectionsIncluded → ArithmeticToolkit → SmallIdealGenerators
  gridAux : DirectionsIncluded → ArithmeticToolkit → SmallIdealGenerators → BoundedRightInverse
  exists_bounded_coeffs_det_ne_zero : DirectionsIncluded → ArithmeticToolkit → ExtendedGridPoint
  integralJacobianEncoding : DirectionsIncluded → ArithmeticToolkit → EffectiveProjectiveNullstellensatz → BoundedRightInverse → ExtendedGridPoint → IntegralJacobianEncoding
  polynomialHeightBound2 : DirectionsIncluded → ArithmeticToolkit → FieldModelFromSymmetry
  formSizeBoundOverExtension : DirectionsIncluded → ArithmeticToolkit → EffectiveDataCriterion → IntegralJacobianEncoding → FieldModelFromSymmetry → JacobianParameterHeightBound → UniformlyBounded2 BoundedJacobianCase → FormSizeBoundOverExtension
  tensorFormSizeBound : DirectionsIncluded → ArithmeticToolkit → ComputableMonotoneMajorant → EffectiveDataCriterion → IntegralJacobianEncoding → FieldModelFromSymmetry → FrameDataEmbeddingInvariant → FrameHeightBound2 → UniformlyBounded2 BoundedFrameCase → PositiveShiftFieldModel
  comparisonInput2 : DirectionsIncluded → ArithmeticToolkit → StabilizerJordanDecomposition → TransversalityMatrixInvertible
  comparisonBound : DirectionsIncluded → ArithmeticToolkit → IntegralSpanCharacterization → TransversalityMatrixInvertible → GoodModelImpliesReduction
  initialDescent : DirectionsIncluded → ArithmeticToolkit → UniformlyBounded2 StabilizerEntriesBounded → StabilizerEntryHeightBound
  recursiveDescent : DirectionsIncluded → ArithmeticToolkit → EffectiveDataCriterion → UniformlyBounded2 CertificateFromGeometricPoint → IntegralModelCertificates
  combineDescent : DirectionsIncluded → ArithmeticToolkit → CertificateDescentToModel → IntegralModelCertificates → ShallowRatioOverExtensions
  derive2 : DirectionsIncluded → ArithmeticToolkit → CertificateDescentToModel → IntegralModelCertificates → ControlledApproxBound
  descentAux : DirectionsIncluded → ArithmeticToolkit → CoefficientSizeTransport
  descentConclusion : DirectionsIncluded → ArithmeticToolkit → StabilizerEntryHeightBound → ShallowRatioOverExtensions → CoefficientSizeTransport → ReducedFormExists
  combineAuxiliaryBounds : DirectionsIncluded → ArithmeticToolkit → GoodModelControlledApprox → ControlledMoveIntegrality → ControlledApproxBound → IntegralConjugatorBound
  gridConsequence : DirectionsIncluded → ArithmeticToolkit → SmallIdealGenerators → ConjugatorDenominatorClearing2
  tensorDescent : DirectionsIncluded → ArithmeticToolkit → ComputableMonotoneMajorant → CoefficientSizeTransport → ReducedFormExists → IntegralConjugatorBound → ConjugatorDenominatorClearing2 → IntegralReducedFormExists
  baseFormSizeBoundZero : DirectionsIncluded → ArithmeticToolkit → GoodModelImpliesReduction → FormSizeBoundOverExtension → ReducedFormExists → FormSizeBoundOverBase fun b _ _ => b = 0
  baseFormSizeBoundPos : DirectionsIncluded → ArithmeticToolkit → ComputableMonotoneMajorant → GoodModelImpliesReduction → CoefficientSizeTransport → PositiveShiftFieldModel → IntegralReducedFormExists → FormSizeBoundOverBase fun b r σ => 0 < b ∧ r ≤ σ
  formBoundInput : DirectionsIncluded → ArithmeticToolkit → GoodModelOutsideSet
  boundOfFormSize : DirectionsIncluded → ArithmeticToolkit → GoodModelOutsideSet → ∀ ok, (∀ b r, Monotone (ok b r)) → FormSizeBoundOverBase ok → BoundedHeightGenerators ok
  effectiveHeightInput : DirectionsIncluded → ArithmeticToolkit → BoundedHeightIdealCount
  effective_height_results : DirectionsIncluded → ArithmeticToolkit → BoundedHeightIdealCount → ((BoundedHeightGenerators fun b _ _ => b = 0) → EffectiveCase2.Torsion2) ∧ ((BoundedHeightGenerators fun b r σ => 0 < b ∧ r ≤ σ) → EffectiveCase2.ComputableModelFiniteness)

theorem effective_case_main (o : DirectionsIncluded) (e : ArithmeticToolkit) (f : DefinabilityToolkit) (q : EffectiveFormIngredients) (hIrred8 : Irred2) (hProjective : StabilizerJordanDecomposition)
    (hEffective : IntegralSpanCharacterization) (comparisonInput4 : ArithmeticInputs) (hExtensionAux4 : JacobianParameterHeightBound) : EffectiveCase2.Torsion2 :=
  have hConductorInput := q.conductorInput o e
  have hConductorAux := q.conductorAux o e
  have hConductor := q.conductor o e hConductorInput hConductorAux
  have hLevel4 := q.level o e hConductor
  have hLevelAux3 := q.isSmooth_iff_imported o e
  have hArithmeticData := q.recursionInput o e
  have hArithmeticAux := q.recursionAux o e
  have hLevelBound4 := q.recursiveConclusion o e hIrred8 hLevel4 hLevelAux3 hArithmeticData hArithmeticAux
  have hConductorData := q.jacobianInput o e hConductorInput
  have hHeightInput2 := q.extensionInput o e
  have hHeightAux8 := q.descentInput o e
  have hHeightData := q.recursionSupplement o e
  have hPhaseInput := q.searchInput f
  have hPhaseData := q.searchAux f
  have hPhaseAux := q.searchStep f hPhaseData
  have hPhaseReduction := q.jointSearchInput f hPhaseInput hPhaseData
  have hPhaseComparison := q.jointSearchAux f hPhaseInput hPhaseData
  have hRationalPhase := q.combineSearch f hPhaseInput hPhaseData hPhaseAux hPhaseReduction hPhaseComparison
  have hPhaseBound := q.searchStepInput f hPhaseInput hPhaseData hPhaseAux
  have hPhaseEstimate := q.searchPair f hPhaseInput hPhaseData
  have hOrderInput := q.searchStepAux f hPhaseInput hPhaseData hPhaseAux
  have hSearch := q.search f
  have hSearchAux := q.initialSearchResult f hPhaseInput hPhaseData hPhaseAux
  have hPhaseResult := q.recursiveSearchResult f hPhaseInput hPhaseData hRationalPhase hPhaseEstimate
  have hExtensionSearch := q.extensionSearchResults f hRationalPhase hPhaseBound hOrderInput
  have hInitialComplete := q.initialComplete o e
  have hRecursiveComplete := q.recursiveComplete o e hLevelBound4 hHeightData
  have hInitialResult := hSearch _ hSearchAux hInitialComplete
  have hRecursiveResult := hSearch _ hPhaseResult hRecursiveComplete
  have hGridInput := q.gridInput o e
  have hGridAux := q.gridAux o e hGridInput
  have hSpanData2 := q.exists_bounded_coeffs_det_ne_zero o e
  have hJacobianEncoding := q.integralJacobianEncoding o e hConductorData hGridAux hSpanData2
  have hPolynomialHeight := q.polynomialHeightBound2 o e
  have hComparisonInput := q.comparisonInput2 o e hProjective
  have hComparisonBound := q.comparisonBound o e hEffective hComparisonInput
  have hInitialDescent := q.initialDescent o e hInitialResult
  have hRecursiveDescent := q.recursiveDescent o e hLevelBound4 hRecursiveResult
  have hCombinedDescent := q.combineDescent o e hHeightAux8 hRecursiveDescent
  have hDescentAux2 := q.descentAux o e
  have hDescentConclusion := q.descentConclusion o e hInitialDescent hCombinedDescent hDescentAux2
  have hFormBoundInput := q.formBoundInput o e
  have hBoundOfFormSize := q.boundOfFormSize o e hFormBoundInput
  have hHeightInput3 := q.effectiveHeightInput o e
  have hHeightResults := q.effective_height_results o e hHeightInput3
  have hExtensionComplete := q.extensionComplete o e hLevelBound4 hHeightInput2 comparisonInput4
  have hExtensionResult := hSearch _ hExtensionSearch.1 hExtensionComplete
  have hExtensionFormSize := q.formSizeBoundOverExtension o e hLevelBound4 hJacobianEncoding hPolynomialHeight hExtensionAux4 hExtensionResult
  have hBaseFormSizeZero := q.baseFormSizeBoundZero o e hComparisonBound hExtensionFormSize hDescentConclusion
  hHeightResults.1 (hBoundOfFormSize _ (fun _ _ _ _ _ h => h) hBaseFormSizeZero)

theorem common_condition_of_inputs (o : DirectionsIncluded) (e : ArithmeticToolkit) (f : DefinabilityToolkit) (q : EffectiveFormIngredients) (hIrred8 : Irred2) (hProjective : StabilizerJordanDecomposition)
    (hEffective : IntegralSpanCharacterization) (hValuationExtension : ExtendsToDualBasis) (hFormBound3 : logTensorOfPotentialGoodReduction) (hSectionData : GoodModelControlledApprox) (hSectionCondition : ControlledMoveIntegrality)
    (hTensorAux2 : FrameHeightBound2) : EffectiveCase2.ComputableModelFiniteness :=
  have hConductorInput := q.conductorInput o e
  have hConductorAux := q.conductorAux o e
  have hConductor := q.conductor o e hConductorInput hConductorAux
  have hLevel4 := q.level o e hConductor
  have hLevelAux3 := q.isSmooth_iff_imported o e
  have hArithmeticData := q.recursionInput o e
  have hArithmeticAux := q.recursionAux o e
  have hLevelBound4 := q.recursiveConclusion o e hIrred8 hLevel4 hLevelAux3 hArithmeticData hArithmeticAux
  have hConductorData := q.jacobianInput o e hConductorInput
  have hHeightInput2 := q.extensionInput o e
  have hHeightAux8 := q.descentInput o e
  have hHeightData := q.recursionSupplement o e
  have hPhaseInput := q.searchInput f
  have hPhaseData := q.searchAux f
  have hPhaseAux := q.searchStep f hPhaseData
  have hPhaseReduction := q.jointSearchInput f hPhaseInput hPhaseData
  have hPhaseComparison := q.jointSearchAux f hPhaseInput hPhaseData
  have hRationalPhase := q.combineSearch f hPhaseInput hPhaseData hPhaseAux hPhaseReduction hPhaseComparison
  have hPhaseBound := q.searchStepInput f hPhaseInput hPhaseData hPhaseAux
  have hPhaseEstimate := q.searchPair f hPhaseInput hPhaseData
  have hOrderInput := q.searchStepAux f hPhaseInput hPhaseData hPhaseAux
  have hSearch := q.search f
  have hSearchAux := q.initialSearchResult f hPhaseInput hPhaseData hPhaseAux
  have hPhaseResult := q.recursiveSearchResult f hPhaseInput hPhaseData hRationalPhase hPhaseEstimate
  have hExtensionSearch := q.extensionSearchResults f hRationalPhase hPhaseBound hOrderInput
  have hInitialComplete := q.initialComplete o e
  have hRecursiveComplete := q.recursiveComplete o e hLevelBound4 hHeightData
  have hInitialResult := hSearch _ hSearchAux hInitialComplete
  have hRecursiveResult := hSearch _ hPhaseResult hRecursiveComplete
  have hGridInput := q.gridInput o e
  have hGridAux := q.gridAux o e hGridInput
  have hSpanData2 := q.exists_bounded_coeffs_det_ne_zero o e
  have hJacobianEncoding := q.integralJacobianEncoding o e hConductorData hGridAux hSpanData2
  have hPolynomialHeight := q.polynomialHeightBound2 o e
  have hComparisonInput := q.comparisonInput2 o e hProjective
  have hComparisonBound := q.comparisonBound o e hEffective hComparisonInput
  have hInitialDescent := q.initialDescent o e hInitialResult
  have hRecursiveDescent := q.recursiveDescent o e hLevelBound4 hRecursiveResult
  have hCombinedDescent := q.combineDescent o e hHeightAux8 hRecursiveDescent
  have hDescentAux2 := q.descentAux o e
  have hDescentConclusion := q.descentConclusion o e hInitialDescent hCombinedDescent hDescentAux2
  have hFormBoundInput := q.formBoundInput o e
  have hBoundOfFormSize := q.boundOfFormSize o e hFormBoundInput
  have hHeightInput3 := q.effectiveHeightInput o e
  have hHeightResults := q.effective_height_results o e hHeightInput3
  have hSearchCondition := q.searchCondition f
  have hValuationInput := q.valuationInput o e
  have hTensorValuation := q.tensorValuationConsequence o e hValuationExtension
  have hValuationAux5 := q.valuationAux o e
  have hTensorComplete := q.tensorComplete o e hLevelBound4 hHeightInput2 hTensorValuation hValuationAux5 hFormBound3
  have hTensorResult := hSearch _ (hExtensionSearch.2 hSearchCondition) hTensorComplete
  have hTensorFormSize := q.tensorFormSizeBound o e hValuationInput hLevelBound4 hJacobianEncoding hPolynomialHeight hValuationAux5 hTensorAux2 hTensorResult
  have hDerived7 := q.derive2 o e hHeightAux8 hRecursiveDescent
  have hAuxiliaryBounds := q.combineAuxiliaryBounds o e hSectionData hSectionCondition hDerived7
  have hGridConsequence := q.gridConsequence o e hGridInput
  have hTensorDescent := q.tensorDescent o e hValuationInput hDescentAux2 hDescentConclusion hAuxiliaryBounds hGridConsequence
  have hBaseFormSizePos := q.baseFormSizeBoundPos o e hValuationInput hComparisonBound hDescentAux2 hTensorFormSize hTensorDescent
  hHeightResults.2 (hBoundOfFormSize _ (fun _ _ _ _ l h => ⟨h.1, h.2.trans l⟩) hBaseFormSizePos)

end ProjectiveVarieties2.E
