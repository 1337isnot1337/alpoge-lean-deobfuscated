/- Reading edition
Defines the propositional interfaces of a height and volume argument, including
interpolation, local integrality, archimedean mass, normalization, plane presentation and
good reduction, plus the implication chain assembling them into a local weight bound.
-/

import P.SurfaceInequalities.E.EvaluationDeterminantsAndRelativeVolume
import P.SurfaceInequalities.B.BaseChangeDegreeAndLocalErrorBounds
import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

set_option linter.unusedVariables false

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s : ℕ} (b : Fin s → k)

def CoordinateFamily (N w : ℕ) (φ : K) : Prop := ∀ Q, EnumeratesPlacesWithValues X b N Q → v (Q.val φ) * (⨅ l, v (Q.val X.x - b l)) ^ w ≤ 1

def PairwisePolynomialBound (p : k[X]) (m : ℕ) (a A : ℝ) : Prop := ∀ i j, j ≠ i → a * taylorGaussNorm v p (b i) (v (b i - b j)) ≤
  A * (∏ l ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l))) ^ m

def DisjointSupport (r R : ℝ) : Prop := 0 < r ∧ ∀ i j, j ≠ i → r ≤ v (b i - b j) ∧ v (b i - b j) ≤ R

end

section

variable {E K : Type} [Field E] [NumberField E] [Algebra E Qbar] [Field K] [Algebra Qbar K] (A : Set K)
  (X : Frame Qbar K) (m : ℕ)

structure NormalizedBasisData {N : ℕ} (f : Fin N → K) (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E)
    (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E) : Prop where
  mem : ∀ j, f j ∈ A
  basis : LinearIndependent Qbar f ∧ Submodule.span Qbar (.range f) = X.R m 0
  inf : ∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : Qbar →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) →
    embeddingMass σ m (∑ j, up (γ v i j) • f j) X.x ≤ 1
  fin : ∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue Qbar ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
    LiesOverAbsoluteValue V v' → ∃ c ∈ V, ∃ u ∈ A, ∑ j, up (γ' v i j) • f j = c * (X.D u / u) ^ m
  unit : {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite

variable (E) in
def VolumeBoundedBy (h : ℝ) : Prop := ∀ (N : ℕ) (f : Fin N → K) (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) γ',
  NormalizedBasisData A X m f γ γ' → determinantNorm γ γ' ≤ h

def IsGeneratingCurveEmbedding (C : SmoothCurveData E) (j : C.field →+* K) : Prop :=
  (∀ a : E, j (algebraMap E _ a) = algebraMap Qbar K (up a)) ∧ adjoin Qbar (Set.range j) = ⊤

end

def ForAllEvaluationData (N₀ N w : ℕ) (p : ∀ (K : Type) [Field K] [Algebra Qbar K] (_ : Frame Qbar K) (s : ℕ),
    (Fin s → Qbar) → Prop) : Prop :=
  ForallBranchFrame fun K _ _ X s b => indexWeight X + s ≤ N₀ → w * N₀ ^ 2 + N₀ ≤ N → 0 < w → p K X s b

def ForallGeneratingCurveEmbeddings (p : ∀ (E K : Type) [Field E] [NumberField E] [Algebra E Qbar] [Field K] [Algebra Qbar K]
    (C : SmoothCurveData E), (C.field →+* K) → Prop) : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Algebra E Qbar]
  [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K] (C : SmoothCurveData E) (j : C.field →+* K), IsGeneratingCurveEmbedding C j → p E K C j

def ExtendedGridPoint : Prop := ∀ N₀ N w, ForAllEvaluationData N₀ N w fun K _ _ X _ b => {Q | EnumeratesPlacesWithValues X b N Q}.Finite ∧
  ∀ (r : ℕ) (f : Fin r → K), LinearIndependent Qbar f → (∀ j, f j ∈ X.R w 0) → ∃ Q : Fin r → Place5 Qbar K,
    (∀ j, EnumeratesPlacesWithValues X b N (Q j) ∧ (Q j).val X.x ∉ Set.range b) ∧ (Matrix.of fun i j => (Q j).val (f i)).det ≠ 0

def Estimates9 : Prop := ∀ (E P : Type) [Field E] [Finite P] (v : AbsoluteValue E ℝ) (r : ℕ) (a : Fin r → P → E),
  (∃ Q : Fin r → P, (Matrix.of fun i j => a i (Q j)).det ≠ 0) → ∃ γ : Matrix (Fin r) (Fin r) E,
    v γ.det * ⨆ Q : Fin r → P, v (Matrix.of fun i j => a i (Q j)).det = 1 ∧ ∀ i y, v (∑ j, γ i j * a j y) ≤ 1

def ProgressionInterpolationBound : Prop := ∀ (v : AbsoluteValue Qbar ℝ) (p : Qbar[X]) (c e : Qbar) (N : ℕ) (Λ : Finset ℕ) (t : ℝ), e ≠ 0 →
  (∀ l ∈ Λ, l ≤ N ∧ v (p.eval (c + l * e)) ≤ t) → p.natDegree < Λ.card →
    (IsNonarchimedean v → v N.factorial ^ N * taylorGaussNorm v p c (v e) ≤ t) ∧
      ((∀ j : ℕ, v j = j) → taylorGaussNorm v p c (v e) ≤ (N + 1) ^ (N + 1) * t)

def BranchTaylorCoeffBounds : Prop := ∀ N₀ N w, ∃ A : ℝ, ForAllEvaluationData N₀ N w fun _ _ _ X _ b => ∀ (v : AbsoluteValue Qbar ℝ), ∀ φ ∈ X.R w 0,
  CoordinateFamily v X b N w φ → ∀ i, 0 < i → i ≤ N₀ →
    (IsNonarchimedean v → PairwisePolynomialBound v b (translateWitt X ((φ * exists_conjugating X b ^ w) ^ i)) (w * i) (v N.factorial ^ N) 1) ∧
      ((∀ j : ℕ, v j = j) → PairwisePolynomialBound v b (translateWitt X ((φ * exists_conjugating X b ^ w) ^ i)) (w * i) 1 A)

def NonarchIntegralityNearBranch : Prop := ∀ N₀ N w, ForAllEvaluationData N₀ N w fun K _ _ X _ b => ∀ (v : AbsoluteValue Qbar ℝ), IsNonarchimedean v →
  ∀ φ ∈ X.R w 0, CoordinateFamily v X b N w φ → ∀ V, LiesOverAbsoluteValue V v →
    ∃ i, (N.factorial : K) ^ (N + 1) * φ * (X.x - algebraMap Qbar K (b i)) ^ w ∈ V

def LocalCharacterization : Prop := ForallBranchFrame fun _ _ _ X _ b => ∀ w i : ℕ, 0 < w → 0 < i → ∀ φ ∈ X.R w 0, ∀ l,
  (translateWitt X ((φ * exists_conjugating X b ^ w) ^ i)).eval (b l) = 0

def ComplexNearestPointEstimate : Prop := ∀ (s m : ℕ) (b : Fin s → ℂ) (p : ℂ[X]) (A r R : ℝ) (T : ℂ) (i : Fin s), 2 ≤ s → 0 < m →
  DisjointSupport (fun z : ℂ => ‖z‖) b r R → p.natDegree ≤ (s - 2) * m → p.eval (b i) = 0 → PairwisePolynomialBound (fun z : ℂ => ‖z‖) b p m 1 A →
  (∀ l, ‖T - b i‖ ≤ ‖T - b l‖) → ‖p.eval T‖ ≤ (s * m + 1) * 2 ^ (s * m) * A *
    (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m * min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))

def ArchimedeanPointwiseBound : Prop := ∀ N₀ N w, ∃ A : ℝ, ForAllEvaluationData N₀ N w fun K _ _ X _ b => ∀ (χ : K →+* ℂ) (r R : ℝ), ∀ φ ∈ X.R w 0,
  CoordinateFamily (fun a => ‖χ (algebraMap Qbar K a)‖) X b N w φ → DisjointSupport (fun a => ‖χ (algebraMap Qbar K a)‖) b r R →
    ∃ i, ∀ ρ, ρ = ‖χ (X.x - algebraMap Qbar K (b i))‖ →
      0 < ρ ∧ ‖χ φ‖ * ρ ^ w ≤ A * min 1 (min (ρ / r) (R / ρ)) ^ (1 / N₀ : ℝ)

def ComplexAnnularIntegralBound : Prop := ∀ δ > (0 : ℝ), ∃ A : ℝ, ∀ (c : ℂ) (r R : ℝ), 0 < r → r ≤ R →
  ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2) ≤ ENNReal.ofReal (A * (R / r) ^ δ)

def ArchimedeanMassBound : Prop := ∀ N₀ N w, ∀ δ > (0 : ℝ), ∃ A : ℝ, ForAllEvaluationData N₀ N w fun K _ _ X _ b => ∀ (σ : Qbar →+* ℂ) (r R : ℝ),
  ∀ φ ∈ X.R w 0, CoordinateFamily (fun a => ‖σ a‖) X b N w φ → DisjointSupport (fun a => ‖σ a‖) b r R → ∀ q : ℚ,
    |(q : ℝ)| * (A * (R / r) ^ δ) ≤ 1 → embeddingMass σ w ((q : Qbar) • φ) X.x ≤ 1

def FiniteSetDefinedOverExtension : Prop := ForallCurveData fun F K _ _ _ _ _ _ C => ∀ S : Finset K, ∃ Z : Finset Qbar,
  ForallNumberField fun E _ _ _ => (∀ a ∈ Z, IsInBaseField E a) → ∀ φ ∈ S, C.IsDefinedOver E φ

def BranchSeparationHeightBound : Prop := ∀ N₀ : ℕ, ∃ A : ℝ, ForallNumberField fun E _ _ _ => ∀ s ≤ N₀, ∀ b : Fin s → E, Function.Injective b →
  ∃ r R : InfinitePlace E → ℝ, (∀ v, r v ≤ R v ∧ DisjointSupport v b (r v) (R v)) ∧
    ∑ v, v.mult * Real.log (R v / r v) ≤ finrank ℚ E * (A * (ht (fun i => up (b i)) + 1))

def PlaceNormalizedBasesExist : Prop := ∀ N₀ N w, ForAllEvaluationData N₀ N w fun K _ _ X _ b => ∀ (r : ℕ) (f : Fin r → K),
  LinearIndependent Qbar f → (∀ j, f j ∈ X.R w 0) → ∃ Z : Finset Qbar, ForallNumberField fun E _ _ _ => (∀ a ∈ Z, IsInBaseField E a) →
    (∀ T : Ext E, {v | evaluationDetSup (T.fin v) X b N w f ≠ 1}.Finite) ∧
    ∀ v : AbsoluteValue E ℝ, ∃ γ : Matrix (Fin r) (Fin r) E, ∀ v' : AbsoluteValue Qbar ℝ, (∀ a, v' (up a) = v a) →
      v γ.det * evaluationDetSup v' X b N w f = 1 ∧ ∀ i, CoordinateFamily v' X b N w (∑ j, up (γ i j) • f j)

def VolumeUpperBound : Prop := ∀ N₀ N w r : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → ∃ A : ℝ,
  ForallCurveData fun F K _ _ _ _ _ _ C => ∀ (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (f : Fin r → K),
  SectionPairData C X b N₀ → LinearIndependent Qbar f → Submodule.span Qbar (.range f) = X.R w 0 → ∃ Z : Finset Qbar,
    ForallNumberField fun E _ _ _ => IsInBaseField F ≤ IsInBaseField E → (∀ a ∈ Z, IsInBaseField E a) → ∀ T : Ext E,
      ∃ (γ : InfinitePlace E → Matrix (Fin r) (Fin r) E) (γ' : _), NormalizedBasisData {y | C.IsDefinedOver E y} X w f γ γ' ∧
        T.total_layout_size_le (fun v => -Real.log (evaluationDetSup v X b N w f)) ≤ determinantNorm γ γ' + finrank ℚ E * (ε * ht b + A)

def SectionPairDataExists : Prop := ForallCurveData fun _ K _ _ _ _ _ _ C =>
  ∃ (X : Frame Qbar K) (s N₀ : ℕ) (b : Fin s → Qbar), SectionPairData C X b N₀

def EmbeddingMassBaseChange : Prop := ForallGeneratingCurveEmbeddings fun E _ _ _ _ _ _ C j => ∀ (σ : Qbar →+* ℂ) (m : ℕ) (φ t : C.field),
  embeddingMass σ m (j φ) (j t) = embeddingMass (σ.comp (algebraMap E Qbar)) m φ t

def MassImpliesTraceIntegralBound : Prop := ForallGeneratingCurveEmbeddings fun E K _ _ _ _ _ C j => ∀ (F : Type) [Field F] [Algebra F Qbar] (n : ℕ)
  (P : GaloisEquivariantPlaneModel F K n) (X : Frame Qbar K) (σ : Qbar →+* ℂ) (m : ℕ), (∀ y, P.IsDefinedOver F y → y ∈ Set.range j) → P.IsDefinedOver F X.x →
  ∀ φ ∈ Set.range j, embeddingMass σ m φ X.x ≤ 1 → (2 ≤ m → HasUnitTraceIntegralBound P X σ m φ) ∧ (0 < m → HasUnitTraceIntegralBound P X σ (m * 2) (φ ^ 2))

def GlobalVolumeInequality : Prop := ForallCurveData fun F K _ _ _ _ _ _ P => ∀ (X : Frame Qbar K) (s N₀ m : ℕ) (b : Fin s → Qbar),
  SectionPairData P X b N₀ → 0 < m → ∃ B : ℝ, ForallNumberField fun E _ _ _ => ∀ (C : SmoothCurveData E) (j : C.field →+* K), IsGeneratingCurveEmbedding C j →
    (∀ y, P.IsDefinedOver F y → y ∈ Set.range j) → VolumeBoundedBy E (Set.range j) X m (finrank ℚ E * B)

def CurveFrameVolumeBoundEquivalence : Prop := ForallGeneratingCurveEmbeddings fun E K _ _ _ _ _ C j => ∀ (X : Frame Qbar K) (m : ℕ) (h : ℝ), X.x ∈ Set.range j →
  0 < m → (DeterminantHeightBound C m h ↔ VolumeBoundedBy E (Set.range j) X m h)

def PlanePresentationExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F),
  ∃ (n : ℕ) (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F), IsBoundedPlanePresentation n z G

def Base : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (n : ℕ) (z : Fin 2 → C.field)
  (G : MvPolynomial (Fin 2) F), IsBoundedPlanePresentation n z G → ∃ (K : Type) (_ : Field K) (_ : Algebra F Qbar) (_ : Algebra Qbar K)
    (_ : IsCurveFunctionField Qbar K) (j : C.field →+* K) (P : GaloisEquivariantPlaneModel F K n), IsGeneratingCurveEmbedding C j ∧ genus2 Qbar K = C.genus2 ∧
      finrank ℚ F * P.H ≤ coefficientHeightSum3 G ∧ 0 ≤ P.H ∧ ∀ y, P.IsDefinedOver F y ↔ y ∈ Set.range j

def GoodModelGivesGoodSplit : Prop := ForallGeneratingCurveEmbeddings fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneModel F K n) (X : Frame Qbar K)
  (l : FinitePlace F) (ν : ℕ), 2 ≤ genus2 Qbar K → (∀ y, P.IsDefinedOver F y ↔ y ∈ Set.range j) → P.IsDefinedOver F X.x →
    HasBoundedNodalModel C (l.maximalIdeal.valuation F).valuationSubring ν → ExistsAdaptedRationalGenerators P X (genus2 Qbar K) l ν

def PresentationPreservedUnderBaseChange : Prop := ForallGeneratingCurveEmbeddings fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneModel F K n),
  (∀ y, P.IsDefinedOver F y ↔ y ∈ Set.range j) → ForallNumberField fun E _ _ _ => ∀ [Algebra F E] (C' : SmoothCurveData E) (p : C'.X ⟶ C.X),
    (∀ a : F, up (algebraMap F E a) = up a) → IsBaseChange2 p →
      ∃ j' : C'.field →+* K, IsGeneratingCurveEmbedding C' j' ∧ ∀ y, P.IsDefinedOver E y ↔ y ∈ Set.range j'

def FrameHeightBounds : Prop := ∀ N₀ g : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ForallGeneratingCurveEmbeddings fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneModel F K n)
  (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (V : ℝ), (∀ y, P.IsDefinedOver F y ↔ y ∈ Set.range j) → SectionPairData P X b N₀ →
    BogomolovMiyaokaYauTheory.HodgeIndexProperty X b g ((N₀ + 1) ^ 2) V → ∀ h ∈ uniformCurveBounds C 1, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

def ExtendedGridPointOfBoxEstimates : Prop := FunctionFieldInputs → Val.BoxEstimates → ExtendedGridPoint
def DetNormalizationStep : Prop := Estimates9
def ProgressionInterpolationStep : Prop := ProgressionInterpolationBound
def BranchTaylorBoundStep : Prop := FunctionFieldInputs → Val.BoxEstimates → PointNewtonRelation → ProgressionInterpolationBound → BranchTaylorCoeffBounds
def NonarchIntegralityStep : Prop := Val.BoxEstimates → Val.IntegralityFromGaussBound → BranchTaylorCoeffBounds → NonarchIntegralityNearBranch
def ResidueDegreesOfPrerequisites : Prop := FunctionFieldInputs → Val.BoxEstimates → LocalCharacterization
def NearestPointEstimate : Prop := ComplexNearestPointEstimate
def ArchimedeanPointwiseStep : Prop := Val.BoxEstimates → BranchTaylorCoeffBounds → LocalCharacterization → ComplexNearestPointEstimate → ArchimedeanPointwiseBound
def AnnularIntegralEstimate : Prop := ComplexAnnularIntegralBound
def ArchimedeanMassStep : Prop := Val.BoxEstimates → ArchimedeanPointwiseBound → ComplexAnnularIntegralBound → ArchimedeanMassBound
def FiniteFieldModelStep : Prop := FiniteSetDefinedOverExtension
def BranchSeparationStep : Prop := PlaceProperties → BranchSeparationHeightBound
def PlaceNormalizationStep : Prop := FunctionFieldInputs → PointNewtonRelation → ExtendedGridPoint → Estimates9 → PlaceNormalizedBasesExist
def ValuationGradientStep : Prop := PlaceProperties → NonarchIntegralityNearBranch → ArchimedeanMassBound → FiniteSetDefinedOverExtension → BranchSeparationHeightBound → PlaceNormalizedBasesExist → VolumeUpperBound
def SectionPairExistsStep : Prop := FunctionFieldInputs → RationalityFacts → SectionPairDataExists
def EmbeddingMassBaseChangeStep : Prop := Scheme.SchemeInputs → EmbeddingMassBaseChange
def TraceIntegralBoundStep : Prop := FunctionFieldInputs → Scheme.SchemeInputs → Scheme.TranscendentalDerivationPluriforms → Scheme.MassBoundGivesUnitTrace → EmbeddingMassBaseChange → MassImpliesTraceIntegralBound
def GlobalVolumeStep : Prop := FunctionFieldInputs → PlaceProperties → FrameFacts → DeterminantEvaluationBound → ExtendedGridPoint → MassImpliesTraceIntegralBound → GlobalVolumeInequality
def VolumeBoundEquivalenceOfSchemeInputs : Prop := FunctionFieldInputs → PlaceProperties → Scheme.SchemeInputs → Scheme.TranscendentalDerivationPluriforms → Scheme.GaloisDescentProperties → Scheme.PluriformMembershipTransfer →
  Scheme.PluriformSpaceDimensions → Scheme.ValuationExtensionExists2 → Scheme.PluriformParameterChange → EmbeddingMassBaseChange → CurveFrameVolumeBoundEquivalence
def PlanePresentationStep2 : Prop := Scheme.SchemeInputs → PlanePresentationExists
def BaseOfSchemeInputs : Prop := Scheme.SchemeInputs → Scheme.TranscendentalDerivationPluriforms → Scheme.GaloisDescentProperties → Scheme.PluriformSpaceDimensions → Scheme.PlanePresentationHeightModel →
  Scheme.ExistsCompatibleCommonFrame → Base
def GoodSplitStep : Prop := FunctionFieldInputs → Scheme.SchemeInputs → Scheme.TranscendentalDerivationPluriforms → Scheme.EtaleAtlasExistence → Scheme.LocalChartsGiveModelData → GoodModelGivesGoodSplit
def BaseChangeOfSchemeAndPlaceFacts : Prop := Scheme.SchemeInputs → PlaceProperties → PresentationPreservedUnderBaseChange
def FrameHeightStep : Prop := SmoothCurveData.CurveBaseChangeProperties2 → PlaceProperties → VolumeUpperBound → CurveFrameVolumeBoundEquivalence → PresentationPreservedUnderBaseChange → FrameHeightBounds
def DegreeBoundsStep : Prop := FunctionFieldInputs → SmoothCurveData.CurveBaseChangeProperties2 → PlaceProperties → VolumeUpperBound → SectionPairDataExists → GlobalVolumeInequality → CurveFrameVolumeBoundEquivalence →
  PlanePresentationExists → Base → PresentationPreservedUnderBaseChange → DegreeBoundsNonemptyAndBoundedBelow
def LocalWeightBoundStep : Prop := PlaceProperties → Scheme.GoodReductionHasModel → MassImpliesTraceIntegralBound → CurveFrameVolumeBoundEquivalence → Base → GoodModelGivesGoodSplit → PresentationPreservedUnderBaseChange →
  FrameHeightBounds → DegreeBoundsNonemptyAndBoundedBelow → (∀ g, 2 ≤ g → SmoothCurveData.UniformPlanePresentationBound g) → RelativeVolumeBound → DegreeDifferenceLocalWeightBound

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
