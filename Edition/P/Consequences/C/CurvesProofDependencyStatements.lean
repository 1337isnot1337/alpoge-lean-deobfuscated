/- Reading edition
Defines key propositions about places, descent to smaller number fields, point counts, and
algebraic power series, then records the implication statements linking them across the
proof.
-/

module
public import P.Consequences.C.CurveModelHeightAndPointConditions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

def PlaceResidueProperties : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K],
  (∀ O : points2 F K, ∃ φ : O.1 →+* F, (∀ f : O.1, φ f = residueValue O f) ∧ (∀ c : F, residueValue O (algebraMap F K c) = c) ∧
    ∀ f, residueValue O f ≠ 0 → f⁻¹ ∈ O.1) ∧
  ∀ t : K, Transcendental F t → FiniteDimensional F⟮t⟯ K → ∀ c : F,
    {O : points2 F K | residueValue O t = c}.encard ≤ (2 * finrank F⟮t⟯ K : ℕ)

def NumberFieldDescentModel (G : ℕ → ℕ) : Prop := ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F]
  [Algebra F₀ F] [Field K] [Algebra F K] (P : F₀[X][X]) (t y : K) (g : ℕ), IsCurveFunctionField F K → DegreeLe2 P g →
    importedIsModel (P.map (mapRingHom (algebraMap F₀ F))) t y →
      ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F₀ K₀) (t₀ y₀ : K₀) (B : Set (points2 F K)), IsCurveFunctionField F₀ K₀ ∧
        importedIsModel P t₀ y₀ ∧ genus2 F₀ K₀ = genus2 F K ∧ B.encard ≤ G g ∧
        (∀ (P' : F₀[X][X]) (t' y' : K₀), importedIsModel P' t' y' →
          ∃ t'' y'' : K, importedIsModel (P'.map (mapRingHom (algebraMap F₀ F))) t'' y'') ∧
        ∀ O ∉ B, ∀ a b : F₀, algebraMap F₀ F a = residueValue O t → algebraMap F₀ F b = residueValue O y →
          ∃ valuationRing4 : points2 F₀ K₀, residueValue valuationRing4 t₀ = a ∧ residueValue valuationRing4 y₀ = b

def PointCountAndGenusBound (G : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (P : k[X][X])
  (t y : K) (n : ℕ), IsCurveFunctionField k K → importedIsModel P t y → DegreeLe2 P n →
    (P.IsPrimitive → {p : k × k | P.evalEval p.1 p.2 = 0}.encard ≤ (points2 k K).encard + G n) ∧ genus2 k K ≤ G n

def AlgebraicPowerSeriesProperties (G : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [CharZero L] (g : ℕ),
  let A : ℕ → PowerSeries L → Prop := fun n f => ∃ W : L[X][X], W ≠ 0 ∧ DegreeLe2 W n ∧
    W.eval₂ (Polynomial.coeToPowerSeries.ringHom) f = 0
  (∀ f, A g f → PowerSeries.X ^ (g + 1) ∣ f → f = 0) ∧ (∀ f, A g f → A (G g) (PowerSeries.derivativeFun f)) ∧
    ∀ (n : ℕ) (a : Fin n → PowerSeries L) (W : Polynomial (MvPolynomial (Fin n) L)) (f : PowerSeries L), n ≤ g →
      (∀ i, A g (a i)) → W.natDegree ≤ g → (∀ j, (W.coeff j).totalDegree ≤ g) →
      W.map (MvPolynomial.aeval a : MvPolynomial (Fin n) L →ₐ[L] PowerSeries L).toRingHom ≠ 0 →
      W.eval₂ (MvPolynomial.aeval a : MvPolynomial (Fin n) L →ₐ[L] PowerSeries L).toRingHom f = 0 → A (G g) f

def BoundedDifferentialModelAssembly : Prop := RegularDualBasisExistence → DifferentialBasisProperties → Constructions3 modelDegreeBound
def PoleHeightBoundAssembly : Prop := PlaceResidueProperties → ∀ G G', Lift G G' → FunctionArithmeticAndValueBounds G'
def SmoothBasisBounds : Prop := GrowthClosureProperties → TwoChartIntegralBasisExistence → TraceDualCriterion → DifferentialBasisProperties → ∀ G G', IteratedLift 1 G G' → FunctionArithmeticAndValueBounds G → SizedBasisExistence G'
def LocalUnitBoundAssembly : Prop := PlaceResidueProperties → DifferentialBasisProperties → ∀ G G', Lift G G' → FunctionArithmeticAndValueBounds G → LocalAuxiliaryFunctionBounds G'
def ValuationLiftFromPlaces : Prop := PlaceResidueProperties → CompatibleSpecializationExistence
def AlgebraicPowerSeriesAssembly : Prop := ∀ G G', Lift G G' → AlgebraicPowerSeriesProperties G'
def EvaluationVanishingAssembly : Prop := VanishingHankelPadeExistence → TensorValuationExtension.AlgebraicLogDerivativeControl → DifferentialBasisProperties → TaylorHomAndHankelProperties → PlaceResidueProperties →
  ∀ G G', Lift G G' → FunctionArithmeticAndValueBounds G → AlgebraicPowerSeriesProperties G → SpecializedFormsCommonZero G'
def PoleBoundConsequenceAssembly : Prop := PlaceResidueProperties → ∀ G G', Lift G G' → FunctionArithmeticAndValueBounds G → SpecializedFormCoefficientHeight G'
def PadeEliminationAssembly : Prop := IndependentCurveCopiesExistence → CurveCopiesEmbedding → CompatibleSpecializationExistence → CurveBaseChangeWithDerivations → KernelLocalDataExistence → KernelMatrixRepresentation →
  CompatibleKernelExpansionExistence → KernelDeterminantCongruence → TaylorHomAndHankelProperties → SumIntDetClosure → PolynomialRestrictionExtension → HankelDetRestrictionBound →
    ∀ G G', Lift G G' → FunctionArithmeticAndValueBounds G → SimultaneousPadeBound G → SubstitutedFormRestrictions G'
def AverageHeightBoundAssembly : Prop := PlaceResidueProperties → CompatibleSpecializationExistence → PolynomialBoundProperties → ∀ G G', Lift G G' → FunctionArithmeticAndValueBounds G → PointSelectionWithErrorBound G'
def IndependentEvaluationAssembly : Prop := GrowthClosureProperties → PlaceResidueProperties → IndependentCurveCopiesExistence → CompatibleSpecializationExistence → TaylorHomAndHankelProperties → DifferentialBasisProperties → IndependentEvaluationDetNonzero →
  EvaluationRatioDerivativeProperties → SumIntDetClosure → PolynomialRestrictionExtension → PolynomialBoundProperties → ∀ G G', IteratedLift 1 G G' → FunctionArithmeticAndValueBounds G → LocalAuxiliaryFunctionBounds G →
    SpecializedFormsCommonZero G → SpecializedFormCoefficientHeight G → SubstitutedFormRestrictions G → WeightedCoordinatePowerBound G → AuxiliaryRatioHeightBounds G'
def BoundedModelConsequenceAssembly : Prop := PlaceResidueProperties → DifferentialBasisProperties → Constructions3 modelDegreeBound → ∀ G G', Lift G G' → BoundedModelFromRatios G'
def LargeHeightPlaceCountAssembly : Prop := PlaceResidueProperties → DifferentialBasisProperties → ∀ G G', Lift G G' → FunctionArithmeticAndValueBounds G → SizedBasisExistence G → LocalAuxiliaryFunctionBounds G →
  PointSelectionWithErrorBound G → LargeHeightPointCountBound G'
def SmallHeightPlaceAssembly : Prop := PlaceResidueProperties → DifferentialBasisProperties → IndependentCurveCopiesExistence → ∀ G G', Lift G G' → FunctionArithmeticAndValueBounds G → SizedBasisExistence G →
  PointSelectionWithErrorBound G → AuxiliaryRatioHeightBounds G → BoundedModelFromRatios G → SmallModelAndPointExistence G'
def NumberFieldDescentAssembly : Prop := PlaceResidueProperties → CurveModelSpecializationDichotomy → GenusPreservedBySpecialization → BirationalModelSpecialization → ∀ G G', Lift G G' → NumberFieldDescentModel G'
def PointCountFromTraceDual : Prop := TraceDualCriterion → ∀ G G', Lift G G' → PointCountAndGenusBound G'
def ModelHeightBounds : Prop := HasPlaneModelOfBoundedDegree modelDegreeBound → ∀ G G', Lift G G' → LargeHeightPointCountBound G → SmallModelAndPointExistence G →
  UnrestrictedDenseHeightBound G → BoundedModelOfManyPoints G'
def ExplicitCurvePointBoundReduction : Prop := PlaceResidueProperties → HasPlaneModelOfBoundedDegree modelDegreeBound → NumberFieldHeightFacts → ∀ G G', Lift G G' →
  DiscriminantAndHeightCountBound G → NumberFieldDescentModel G → LargeHeightPointCountBound G → SmallModelAndPointExistence G → BoundedDegreeDenseHeightBound G → UniformPointCountBound G'
def UniformCountAssembly : Prop := ∀ G G', Lift G G' → PointCountAndGenusBound G → UniformPointCountBound G → UniformAffineZeroCountBound G'

end ArithmeticResults.Curves2
