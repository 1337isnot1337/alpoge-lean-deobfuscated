/- Reading edition
States that models over function fields are either defined over algebraic coefficients or
yield independent log forms, packages reduction implications, and combines them to get
finiteness and height bounds.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Hypersurfaces.H.HypersurfaceReductionAssembly

noncomputable section

open MvPolynomial Metric ArithmeticCore ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Hyperbolic2

namespace ProjectiveVarieties2

def AlgebraicOrIndependentLogForms (a b : ℕ) : Prop := ∀ (N n d M s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (x : Fin M → K) (g : Fin s → MvPolynomial (Fin M) k) (I : Ideal (MvPolynomial (Fin N) K)), x ≠ 0 →
  (∀ l, (g l).IsHomogeneous e) → importedIsModel n d a b I → IsLinearlyNormal I →
  (∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → Log2.OffBoundary2 g e x O → GoodReduction2 n d a b O I) →
    (∃ (h : GL (Fin N) (AlgebraicClosure K)) (G : Set (MvPolynomial (Fin N) (AlgebraicClosure K))),
      (∀ f ∈ G, ∀ α, IsAlgebraic k (f.coeff α)) ∧
        ∀ f, f ∈ move h (I.map (map (algebraMap K (AlgebraicClosure K)))) ↔ IsSaturated2 (Ideal.span G) f) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios2 k p m (fun i => ImportedLogarithmicSpecialAck.power2 k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ O) → Log2.IsLogOn2 g e x O (ImportedLogarithmicSpecialAck.power2 k m τ (f i))

def LogWeightLocalEstimates : Prop := ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (p : ℕ)
  (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) (U : Set (ComplexVec p)) (Φ : ComplexVec p → A →ₐ[k] ℂ) (g : ComplexVec p → ℂ)
  (V : ComplexVec p → Matrix (Fin p) (Fin p) ℂ), 0 < p → IsAdmissibleWeight δ W → IsOpen U →
  (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) → AnalyticOnNhd ℂ g U →
  (∀ y ∈ U, g y ≠ 0 ∧ (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (restrictToVar j) = ∑ i, V y j i * Φ y (δ i a)) →
    IsExpBounded2 U (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) ∧
      ∀ y ∈ U, ∃ r > 0, ∃ c > 0, isViscosityMongeAmpereBound (ball y r) c fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)

structure ReductionImplications : Prop where
  logWeightEstimates : leviFormCalculus → LogWeightLocalEstimates
  companionInput : ExistsDominatingTranscendenceBasisRatios → EvaluationBoundOfDomination → SmoothHypersurfaces2.AnalyticPeriodChartExistence → LogWeightLocalEstimates → SmoothHypersurfaces2.ImportedBelow → SmoothHypersurfaces2.CommonModelForValuationBounds → SimultaneousValuationBound
  primaryReduction : ExistsPeriodRepresentationWithDenominator → polynomialGrowthRepresentation → PolynomialGrowthRationality
  quantitative_companion : FormLaws → NiceFormInvariance → GoodModelLaws → ModelGivesSmoothReduction → IdealFromAlternatingForm → SmoothCanonicalClassExists → UniformFrameExistence → SmoothHypersurfaces2.weightedSimplex →
    ∀ a b, 0 < a → ExistsInvariantFormMetric a b → AlgebraicOrIndependentLogForms a b

theorem main_results_of_explicit_bounds {a b : ℕ} (ha : 0 < a) (hm : ExistsInvariantFormMetric a b) (f : SmoothHypersurfaces2.FrameImplications) (y : SmoothHypersurfaces2.ReductionImplications) (z : SmoothHypersurfaces2.ArithBounds)
    (hProfileG : polynomialGrowthRepresentation) (diskBound3 : SmoothHypersurfaces2.OperatorModel.SchwarzDiskBound) (l : EquationLawImplications) (m : FrameImplications) (t : ValuationModelImplications) (x : ReductionImplications) :
    (EquivalentFormFiniteness a b ∧ Szpiro2 a b) ∧ AlgebraicOrIndependentLogForms a b :=
  have hReg := y.reg z.evaluation f.latticeInput
  have ev := y.right_terminal_step z.exists_local_sheets_of_covering z.pointwiseInput z.slopeOneCover z.right_terminal_condition f.latticeInput
  have be := y.below z.pointwise_conclusion z.terminal_consequence (y.independence z.penultimate_consequence)
  have hInst : SmoothHypersurfaces2.ValuationLogChartInputs := ⟨y.first_component z.compactness, y.valuationResult z.uniformizer_step,
    y.frameHeightBound z.projective_height_bound hReg y.boundaryHeightBound, y.preservingFields z.smoothModelMonomial f.latticeInput,
    y.companionInput z.noetherNormalization z.common_pointwise_consequence ev (y.logWeightEstimates z.base20) be y.uniform_bounds_of_system_bounds⟩
  have hStep := x.companionInput z.noetherNormalization z.common_pointwise_consequence ev (x.logWeightEstimates z.base20) be y.uniform_bounds_of_system_bounds
  have hTerm := x.primaryReduction z.slopeOneCover hProfileG
  have k := formLaws_of_implications f l m
  have hTow := k.toEquationLaws
  have mm := t.pointData2 hTow
  have cl := t.closure k.field
  have fl := t.pointCriterion k mm cl
  have st := t.diagonal_equalizer_stable k fl (t.separationCriterion k (t.sep hTow t.derivationBase mm (t.ratio hTow t.derivationBase (t.constant hTow))
    (t.deriveConclusion hTow t.derivationBase t.derive (t.equationLaws hTow) (t.baseReduction t.derivationBase))) cl fl) (t.generators9 k.linearSubst4)
    (t.stabilizer3 k.linearSubst4) (t.stabilizer4 k.linearSubst4)
  ⟨main_bounds_of_form_metric ha hm f hInst diskBound3 hStep hTerm l m t,
    x.quantitative_companion k (m.combineInputs k (m.leftInput k) (m.rightInput k)) fl (t.stabilizerReduction k st (t.stabilizerInput k (m.tangentInput k)))
      (t.stabilizerProperty k st) (chart_cover_of_implications f hTerm l m) (uniform_frame_exists f hInst diskBound3 hStep l m) hReg a b ha hm⟩

end ProjectiveVarieties2
