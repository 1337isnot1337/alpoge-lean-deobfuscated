/- Reading edition
Defines reductions from sextic and number field height estimates to bounds on rational
distances from twenty marked points, allowing an exceptional line or circle.
-/

module
public import P.Consequences.P.PlanarRationalDistanceSetBounds
public import P.Consequences.P.PolynomialHeightAndGapEstimateInputs
public import P.Consequences.C.ConjugateInterpolationAndDistanceGeometry

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain Module Polynomial StatementData ArithmeticCore.V.Vojta AuxiliaryLemmas

def IsComplexLineOrCircle (Γ : Set ℂ) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = complexLine a b c) ∨
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def BoundedDistancesOffLineOrCircle (b : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ) : Prop :=
  BoundedDistancesTo b S p ∨ ∃ Γ, IsComplexLineOrCircle Γ ∧ (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧
    BoundedDistancesTo b (S \ Γ) p

def bilinearFormValue {K : Type} [Field K] (α β γ δ z w : K) : K := α * (z * w) + β * z + γ * w + δ

def SexticSquareValueHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℚ[X]), f.Separable → f.natDegree = 6 → (∀ k, RatHeightBound g (f.coeff k)) →
    ∀ x y : ℚ, f.eval x = y ^ 2 → RatHeightBound (G g) x

def RootHeightBoundReduction : Prop :=
  ∀ G G', Lift G G' → RootHeightBound3 → RationalCastHeightComparison → UniformHomogeneousRadicalBound G → SexticSquareValueHeightBound G'

def RealPointBoundOfFiveNonrealPoints (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), HasRationalComplexDistances S → 0 ∈ S → 1 ∈ S → ∀ w : Fin 5 → ℂ,
    Function.Injective w → (∀ j, w j ∈ S ∧ (w j).im ≠ 0 ∧ BoundedRationalDistance g (w j) 0 ∧
      BoundedRationalDistance g (w j) 1) → ∀ z ∈ S, z.im = 0 → BoundedRationalDistance (G g) z 0 ∧ BoundedRationalDistance (G g) z 1

def RealPointBoundReduction : Prop := ∀ G G', Lift G G' → SexticSquareValueHeightBound G → RealPointBoundOfFiveNonrealPoints G'

def TwoAnchorDistanceBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (u₀ u₁ z o : ℂ), u₀ ≠ u₁ → BoundedRationalDistance g u₀ u₁ → BoundedRationalDistance g z u₀ →
    BoundedRationalDistance g z u₁ → BoundedRationalDistance g o u₀ → BoundedRationalDistance g o u₁ → (∃ t : ℚ, dist z o = t) →
      BoundedRationalDistance (G g) z o

def TwoAnchorDistanceReduction : Prop := ∀ G G', Lift G G' → TwoAnchorDistanceBound G'

def ComplexLineDistanceBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), HasRationalComplexDistances S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    FivePointDistancePropagation 2 g (G g) S (complexLine a b c)

def LineBoundFromRealAxis : Prop := ∀ G G', Lift G G' → RealPointBoundOfFiveNonrealPoints G → ComplexLineDistanceBound G'

def ComplexCircleDistanceBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), HasRationalComplexDistances S → ∀ (c : ℂ) (r : ℝ), 0 < r →
    FivePointDistancePropagation 3 g (G g) S (Metric.sphere c r)

def CircleBoundFromLine : Prop :=
  ∀ G G', Lift G G' → TwoAnchorDistanceBound G → ComplexLineDistanceBound G → ComplexCircleDistanceBound G'

def LogHeightLeSumCoordinateHeights2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (x : ι → F),
    Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i)

open scoped Classical in
def ConjugatePointHeightInequality (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (M : ℕ) (p : Fin M → F)
    (A B : F[X]), M ≤ g → (∀ i, ht (p i) ≤ g) → PolynomialHeightBound g A → PolynomialHeightBound g B →
      (∀ i, linearFirstEval A B (p i) (τ (p i)) = 0) → ∀ z : F,
        (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) → z ∉ pointsAndConjugates τ p →
          linearFirstEval A B z (τ z) ≠ 0 →
          rootSetPrimeSum (pointsAndConjugates τ p) z ≤ ht z + ht (τ z) +
            ((∑ i, ht (z - p i)) + ht (linearFirstEval A B z (τ z))) / 2 +
              ∑ ρ ∈ pointsAndConjugates τ p \ Finset.univ.image p, ht (z - ρ) + G g

def ConjugatePointHeightReduction : Prop := ∀ G G', Lift G G' → BoundedNonunitPrimeSupport → ConjugatePointHeightInequality G'

def LinearPolynomialPairHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (g n : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), n ≤ g → A.natDegree ≤ n →
    B.natDegree ≤ n → PolynomialHeightBound g A → PolynomialHeightBound g B → ∀ z w : F,
      ht (linearFirstEval A B z w) ≤ ht z + n * ht w + G g

def PolynomialPairHeightReduction : Prop :=
  ∀ G G', Lift G G' → LogHeightLeSumCoordinateHeights2 → BivariateFamilyHeightBound → LinearPolynomialPairHeightBound G'

def BoundedFieldHeightEstimate (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], NumberFieldBound g F → FiniteRootSetGapBound F G g

def HeightBoundOffConjugateRelation2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 20 → F)
    (A B : F[X]), NumberFieldBound g F → HasRationalSquareNormDifferences τ T → Function.Injective p → (∀ i, p i ∈ T) →
      (∀ i, ht (p i) ≤ g) → A.natDegree ≤ 10 → B.natDegree ≤ 10 → PolynomialHeightBound g A →
      PolynomialHeightBound g B → (∀ i, linearFirstEval A B (p i) (τ (p i)) = 0) →
        ∀ z ∈ T, linearFirstEval A B z (τ z) ≠ 0 → ht z ≤ G g

def OffCurveHeightReduction : Prop :=
  ∀ G G', Lift G G' → BoundedFieldHeightEstimate G → ConjugatePointHeightInequality G → LinearPolynomialPairHeightBound G →
    HeightBoundOffConjugateRelation2 G'

def TwentyPointInterpolationBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (x y : Fin 20 → F), (∀ i, ht (x i) ≤ g) →
    (∀ i, ht (y i) ≤ g) → ∃ A B : F[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ 10 ∧ B.natDegree ≤ 10 ∧
      PolynomialHeightBound (G g) A ∧ PolynomialHeightBound (G g) B ∧ ∀ i, linearFirstEval A B (x i) (y i) = 0

def TwentyPointInterpolationReduction : Prop := ∀ G G', Lift G G' → LinearSystemSolutionHeightBound2 → TwentyPointInterpolationBound G'

def RationalFunctionHeightLowerBound2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), PolynomialHeightBound g A →
    PolynomialHeightBound g B → IsCoprime A B → ∀ w : F, A.eval w ≠ 0 →
      (max A.natDegree B.natDegree : ℕ) * ht w ≤ ht (B.eval w / A.eval w) + G g

def RationalFunctionHeightLowerBoundReduction : Prop :=
  ∀ G G', Lift G G' → BivariateFamilyHeightBound → BoundedDegreeBezoutSolutions G → RationalFunctionHeightLowerBound2 G'

def BilinearExceptionalHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 20 → F),
    NumberFieldBound g F → HasRationalSquareNormDifferences τ T → Function.Injective p → (∀ i, p i ∈ T) →
      (∀ i, ht (p i) ≤ g) → (∀ z ∈ T, ht z ≤ G g) ∨ ∃ α β γ δ : F,
        (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) ∧
        (∃ e : Fin 3 ↪ Fin 20, ∀ k, bilinearFormValue α β γ δ (p (e k)) (τ (p (e k))) = 0) ∧
          ∀ z ∈ T, bilinearFormValue α β γ δ z (τ z) ≠ 0 → ht z ≤ G g

def BilinearExceptionalHeightReduction : Prop :=
  ∀ G G', Lift G G' → RootHeightBound3 → TwentyPointInterpolationBound G → HeightBoundOffConjugateRelation2 G →
    RationalFunctionHeightLowerBound2 G → MonicDivisorHeightBound G → PolynomialQuotientHeightBound G → BilinearExceptionalHeightBound G'

def NormalizedFieldRealization (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (w : ℂ), HasRationalComplexDistances S → 0 ∈ S → 1 ∈ S → w ∈ S →
    w.im ≠ 0 → BoundedRationalDistance g w 0 → BoundedRationalDistance g w 1 →
      ∃ (F : Type) (_ : Field F) (_ : NumberField F) (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
        NumberFieldBound (G g) F ∧ (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) ∧ S ⊆ Set.range φ ∧
          ∀ x, BoundedRationalDistance g (φ x) 0 → BoundedRationalDistance g (φ x) 1 → ht x ≤ G g

def NormalizedFieldRealizationReduction : Prop := ∀ G G', Lift G G' → RationalCastHeightComparison → NormalizedFieldRealization G'

def RationalDistanceFromFieldHeights : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
    (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) → ∀ (b : ℕ) (x y : F), ht x ≤ b → ht y ≤ b →
      (∃ t : ℚ, dist (φ x) (φ y) = t) → BoundedRationalDistance (3 ^ (2 * b + 1)) (φ x) (φ y)

def FieldHeightToDistanceReduction : Prop := RationalCastHeightComparison → RationalDistanceFromFieldHeights

def BilinearZerosOnLineOrCircle : Prop :=
  ∀ α β γ δ u₀ u₁ : ℂ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) → u₀ ≠ u₁ →
    bilinearFormValue α β γ δ u₀ (starRingEnd ℂ u₀) = 0 → bilinearFormValue α β γ δ u₁ (starRingEnd ℂ u₁) = 0 →
      ∃ Γ, IsComplexLineOrCircle Γ ∧ ∀ u, bilinearFormValue α β γ δ u (starRingEnd ℂ u) = 0 → u ∈ Γ

def NormalizedComplexDistanceBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), HasRationalComplexDistances S → BoundedPointConfiguration g S p →
    p 0 = 0 → p 1 = 1 → (p 2).im ≠ 0 → BoundedDistancesOffLineOrCircle (G g) S p

def NormalizedComplexDistanceReduction : Prop :=
  ∀ G G', Lift G G' → RationalDistanceFromFieldHeights → BilinearZerosOnLineOrCircle → NormalizedFieldRealization G →
    BilinearExceptionalHeightBound G → NormalizedComplexDistanceBound G'

def ComplexExceptionalDistanceBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), HasRationalComplexDistances S → BoundedPointConfiguration g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} → BoundedDistancesOffLineOrCircle (G g) S p

def ComplexDistanceNormalization : Prop := ∀ G G', Lift G G' → NormalizedComplexDistanceBound G → ComplexExceptionalDistanceBound G'

def ComplexFourExceptionDichotomy (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), HasRationalComplexDistances S → BoundedPointConfiguration g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} →
      (∃ Γ, IsComplexLineOrCircle Γ ∧ (S \ Γ).encard ≤ 4) ∨ BoundedDistancesTo (G g) S p

def ComplexFourExceptionReduction : Prop :=
  ∀ G G', Lift G G' → TwoAnchorDistanceBound G → ComplexLineDistanceBound G → ComplexCircleDistanceBound G →
    ComplexExceptionalDistanceBound G → ComplexFourExceptionDichotomy G'

def ComplexBoundedExceptionDichotomy (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), HasRationalComplexDistances S → BoundedPointConfiguration g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} →
      (∃ Γ, IsComplexLineOrCircle Γ ∧ (S \ Γ).encard ≤ 4 ∧ BoundedDistancesTo (G g) (S \ Γ) p) ∨
        BoundedDistancesTo (G g) S p

def ComplexBoundedExceptionReduction : Prop :=
  ∀ G G', Lift G G' → TwoAnchorDistanceBound G → ComplexLineDistanceBound G → ComplexCircleDistanceBound G →
    ComplexExceptionalDistanceBound G → ComplexBoundedExceptionDichotomy G'

def BoundedExceptionPlaneTransfer : Prop := ∀ G, ComplexBoundedExceptionDichotomy G → BoundedOutliersOrBoundedDistances G

def LineAndCirclePlaneTransfer : Prop :=
  ∀ G, (ComplexLineDistanceBound G → LineDistancePropagation G) ∧ (ComplexCircleDistanceBound G → CircleDistancePropagation G)

def ExceptionalDistancePlaneTransfer : Prop :=
  ∀ G, (ComplexExceptionalDistanceBound G → DistancesBoundedOffLineOrCircle G) ∧
    (ComplexFourExceptionDichotomy G → FewOutliersOrBoundedDistances G)

def CardinalityFromBoundedDistances : Prop := ∀ G G', Lift G G' → FewOutliersOrBoundedDistances G → FewOutliersOrBoundedCardinality G'

def PlaneCardinalityBoundReduction : Prop :=
  ∀ G G', Lift G G' → FewOutliersOrBoundedCardinality G → BoundedDegreeVanishingPolynomial G'

def PlaneCardinalityCorollaryReduction : Prop :=
  ∀ G G', Lift G G' → FewOutliersOrBoundedCardinality G → UniformPorosityBound G'

end ArithmeticResults.HomogeneousMap
