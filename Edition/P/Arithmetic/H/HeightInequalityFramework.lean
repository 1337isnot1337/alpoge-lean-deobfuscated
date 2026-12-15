/- Reading edition
Defines local coefficient bounds, heights, slope axioms, twist comparisons, and
nonnegativity statements for copy families, plus implication steps linking them toward a
recurrence threshold reduction.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Height

open Module Conjugation
open scoped NNReal Classical

set_option linter.unusedVariables false

section CMFieldProperties2
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def localCotangentNorm {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (x : Place5 Ω F) : ℝ≥0 :=
  b (x.val (M.gen X (M.sp x) * X.D x.uniformizer5))

structure LocalCoefficientBound (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (x : Place5 Ω F) (μ : ℝ≥0) : Prop where
  upper : ∀ n ≥ (1 : ℤ), ∀ j : ℕ, ∀ q ∈ X.R n 0, x.OrderAtLeast3 (j - n * X.K x) q →
    b (differentialCoeff X n x.uniformizer5 x j q) * μ ^ (n + j) ≤ gaussSupNorm X n b q
  unit : ∃ s ∈ X.R 3 0, gaussSupNorm X 3 b s ≤ 1 ∧ b (differentialCoeff X 3 x.uniformizer5 x 0 s) * μ ^ 3 = 1

def HasPointHeight {t : Ω} (C : WeightedCopyFamily L F t) (x : Place5 Ω F) (h : ℝ) : Prop :=
  ∃ μ : NormalizedPlace L t → ℝ≥0, (∀ b, LocalCoefficientBound C.X b.1 x (μ b)) ∧ IsAdmissiblePlaceFunction (fun b => size2 (μ b)) ∧ h = mean2 fun b => size2 (μ b)

def vanishingSpaceDegree {t : Ω} (C : WeightedCopyFamily L F t) (n : ℤ) (E : Divisor2 Ω F) : ℝ := avgLogCovolume (C.ν n) (C.X.R n (-E))

end CMFieldProperties2

def JetCoefficientNormBound : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ x : Place5 Ω F, ∀ n ≥ (1 : ℤ), ∀ j : ℕ,
  ∀ q ∈ X.R n 0, x.OrderAtLeast3 (j - n * X.K x) q → b (differentialCoeff X n x.uniformizer5 x j q) * localCotangentNorm M X b x ^ (n + j) ≤ gaussSupNorm X n b q

def CubicSectionUnitExists : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L), S.IsStableDegreeData → ∀ β : S.ComponentPlace,
  ∃ y ∈ S.gluedDifferentials 3 0, y β.1 ≠ 0 ∧ β.2.order3 (y β.1 * S.gen β ^ 3) = 0

def LocalUnitSectionExists : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ x : Place5 Ω F,
  ∃ s ∈ X.R 3 0, gaussSupNorm X 3 b s ≤ 1 ∧ b (differentialCoeff X 3 x.uniformizer5 x 0 s) * localCotangentNorm M X b x ^ 3 = 1

def LinearFormDegreeBounds : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : NormalizedPlace L t → V → ℝ≥0) (W : Submodule Ω V) (l : V →ₗ[Ω] Ω)
    (φ : NormalizedPlace L t → ℝ≥0), HasGaloisOrthonormalBasis ν W → (∃ v ∈ W, l v ≠ 0) → (∀ b, φ b ≠ 0) →
    ((∀ b, (∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) ∧ ∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) →
      IsAdmissiblePlaceFunction fun b => size2 (φ b)) ∧
    (IsAdmissiblePlaceFunction (fun b => size2 (φ b)) →
      ((∀ b, ∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) →
        avgLogCovolume ν W - avgLogCovolume ν (W ⊓ LinearMap.ker l) ≤ mean2 fun b => size2 (φ b)) ∧
      ((∀ b, ∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) →
        (mean2 fun b => size2 (φ b)) ≤ avgLogCovolume ν W - avgLogCovolume ν (W ⊓ LinearMap.ker l)))

def SlopeBoundAxioms : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : NormalizedPlace L t → V → ℝ≥0) (W : Submodule Ω V) (a : ℝ), HasGaloisOrthonormalBasis ν W →
    avgLogCovolume ν (⊥ : Submodule Ω V) = 0 ∧ (∀ a', a ≤ a' → IsSlopeBounded ν W a → IsSlopeBounded ν W a') ∧
    (∀ W' ≤ W, finrank Ω W = finrank Ω W' + 1 → IsSlopeBounded ν W' a → -a ≤ avgLogCovolume ν W - avgLogCovolume ν W' → IsSlopeBounded ν W a) ∧
    ∀ v ∈ W, v ≠ 0 → IsSlopeBounded ν (Ω ∙ v) (-vectorDegree ν v)

def LocalHeightsExist : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ x, ∃ h, HasPointHeight C x h

def JetStepHeightBound : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ x h, HasPointHeight C x h → ∀ n ≥ (2 : ℤ), ∀ j : ℕ,
  C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ C.X.R n (-Finsupp.single x (j : ℤ)) →
    vanishingSpaceDegree C n (Finsupp.single x (j : ℤ)) - vanishingSpaceDegree C n (Finsupp.single x ((j : ℤ) + 1)) ≤ (n + j) * h

def PointHeightIncrementBound : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ x h, HasPointHeight C x h → ∀ E ≥ (0 : Divisor2 Ω F),
  ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * h - c ≤ vanishingSpaceDegree C n E - vanishingSpaceDegree C n (E + Finsupp.single x 1)

def NonpositiveHeightBound : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ x h, HasPointHeight C x h → h ≤ 0 →
  C.twelveLambdaSubMeanDelta ≤ 4 * genus2 Ω F * (genus2 Ω F - 1) * h

def EffectiveDivisorHeightBound : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ η : ℝ, (∀ x h, HasPointHeight C x h → η ≤ h) →
  ∀ E ≥ (0 : Divisor2 Ω F), ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * E.indexWeight * η - c ≤ vanishingSpaceDegree C n 0 - vanishingSpaceDegree C n E ∧
    (0 ≤ η → ∀ a ≥ c, IsSlopeBounded (C.ν n) (C.X.R n (-E)) a → IsSlopeBounded (C.ν n) (C.X.R n 0) a)

def SectionTwistComparison : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 →
  ∃ E ≥ (0 : Divisor2 Ω F), E.indexWeight = c * (2 * genus2 Ω F - 2) ∧ ∀ n ≥ (2 : ℤ),
    vanishingSpaceDegree C n 0 + (2 * n - 1) * (genus2 Ω F - 1) * vectorDegree (C.ν c) s ≤ vanishingSpaceDegree C (c + n) E ∧
    ∀ a, IsSlopeBounded (C.ν n) (C.X.R n 0) a → IsSlopeBounded (C.ν (c + n)) (C.X.R (c + n) (-E)) (a - vectorDegree (C.ν c) s)

def GlobalVolumeInequality : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ η : ℝ, (∀ x h, HasPointHeight C x h → η ≤ h) →
  ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 → (2 * genus2 Ω F - 2) * (vectorDegree (C.ν c) s + c * η) ≤ c * C.twelveLambdaSubMeanDelta

def IsShortOffDiagonal : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∃ s ∈ C.X.R c 0, s ≠ 0 ∧
  C.la + c * (c - 1) / 2 * C.twelveLambdaSubMeanDelta ≤ (2 * c - 1) * (genus2 Ω F - 1) * (vectorDegree (C.ν c) s + 1)

def HeightNonnegativity : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => 0 ≤ C.twelveLambdaSubMeanDelta ∧ ∀ x h, HasPointHeight C x h → 0 ≤ h

def SlopeSublinearGrowth : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C =>
  ∀ ε > (0 : ℝ), ∃ c, ∀ n ≥ (2 : ℤ), IsSlopeBounded (C.ν n) (C.X.R n 0) (ε * n + c)

def JetCoeffBoundStep : Prop := FunctionFieldInputs → ModelProperties → Approximation3 → LaurentExpansionAxioms → DerivationLiftAxioms → DerivationPoleBounds → JetCoefficientNormBound
def CubicSectionStep : Prop := FunctionFieldInputs → ModelProperties → CubicSectionUnitExists
def LocalUnitSectionStep : Prop := FunctionFieldInputs → ModelProperties → Approximation3 → LaurentExpansionAxioms → ResidueAndSpecializationProperties → CubicSectionUnitExists → LocalUnitSectionExists
def LinearFormDegreeBoundCriterion : Prop := NormMeanDegreeAxioms → LinearFormDegreeBounds
def SlopeBoundAxiomsStep : Prop := NormMeanDegreeAxioms → SlopeBoundAxioms
def LocalHeightsExistStep : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → SplitModelsExist → MainResults → LaurentExpansionAxioms → JetCoefficientNormBound → LocalUnitSectionExists →
  LinearFormDegreeBounds → LocalHeightsExist
def JetStepHeightBoundStep : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → MainResults → LaurentExpansionAxioms → LinearFormDegreeBounds → JetStepHeightBound
def PointHeightIncrementCriterion : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → MainResults → LaurentExpansionAxioms → LinearFormDegreeBounds → PointHeightIncrementBound
def NonpositiveHeightStep : Prop := FunctionFieldInputs → MainResults → DeltaQuadraticGrowth → SlopeBoundAxioms → JetStepHeightBound → NonpositiveHeightBound
def GradedFlagStatement : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → MainResults → SlopeBoundAxioms → LocalHeightsExist → PointHeightIncrementBound → EffectiveDivisorHeightBound
def SectionTwistStep : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → MainResults → SlopeBoundAxioms → SectionTwistComparison
def GlobalVolumeStep : Prop := DeltaQuadraticGrowth → EffectiveDivisorHeightBound → SectionTwistComparison → GlobalVolumeInequality
def ShortOffDiagonalStep : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → MainResults → DeltaQuadraticGrowth → IsShortOffDiagonal
def HeightNonnegativityStep : Prop := NonpositiveHeightBound → GlobalVolumeInequality → IsShortOffDiagonal → HeightNonnegativity
def SlopeSublinearGrowthStep : Prop := NormMeanDegreeAxioms → MainResults → SlopeBoundAxioms → EffectiveDivisorHeightBound → SectionTwistComparison → IsShortOffDiagonal → HeightNonnegativity → SlopeSublinearGrowth
def HeightPositivityCriterion : Prop := NormMeanDegreeAxioms → DeltaQuadraticGrowth → GlobalVolumeInequality → HeightNonnegativity → SlopeSublinearGrowth → HeightGrowthBounds

end ArithmeticCore.ValuedFunctionFields.Height
