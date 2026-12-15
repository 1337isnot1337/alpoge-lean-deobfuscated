/- Reading edition
Defines estimates for paired differences whose products are squares and reductions through
conjugate coordinates to exceptional bounds for four rational distances.
-/

module
public import P.Consequences.P.PlanarRationalDistanceSetBounds
public import P.Consequences.P.PolynomialHeightAndGapEstimateInputs
public import P.Consequences.R.RationalDistanceHeightAndOutlierReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField Module StatementData ArithmeticCore.V.Vojta AuxiliaryLemmas

def TwoVariableHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (p q : Finset F), NumberFieldBound g F →
    p.Nonempty → q.Nonempty → (0 : F) ∉ p → (0 : F) ∉ q → p.card ≤ g → q.card ≤ g →
    (∀ a ∈ p, ht a ≤ g) → (∀ a ∈ q, ht a ≤ g) → ∀ z ∉ p, ∀ w ∉ q, Exceptional2 (G g) ![z, w] ∨
      ((p.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht z +
        ((q.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht w ≤ pairTruncCount p q z w + G g

open scoped Classical in
def SquareProductPrimeSumBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F), 1 ≤ M → M ≤ g →
    Function.Injective p → Function.Injective q → (∀ i, ht (p i) ≤ g) → (∀ i, ht (q i) ≤ g) →
      ∀ z w : F, (∀ i, z ≠ p i) → (∀ i, w ≠ q i) → (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
        pairTruncCount (Finset.univ.image p) (Finset.univ.image q) z w ≤
          ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + G g

def SquareProductBoundFromPrimeSupport : Prop := ∀ G G', Lift G G' → BoundedNonunitPrimeSupport → SquareProductPrimeSumBound G'

def ConjugateSquareHeightDichotomy (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    NumberFieldBound g F → Function.Injective p → (∀ i, p i ≠ 0) → (∀ i, ht (p i) ≤ g) → ∀ z : F,
      (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) →
        Exceptional2 (G g) ![z, τ z] ∨ ht z ≤ G g

def ConjugateHeightFromProductBounds : Prop :=
  ∀ G G', Lift G G' → TwoVariableHeightBound G → SquareProductPrimeSumBound G → ConjugateSquareHeightDichotomy G'

def ConjugateExceptionalDescent (G : ℕ → ℕ) : Prop :=
  ∀ (g c : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (j : F), finrank ℚ F = 2 →
    j ^ 2 = -1 → τ j = -j → c ≤ g → ∀ x y : ℚ,
      Exceptional2 g ![(x : F) + c + j * y, (x : F) + c - j * y] → Exceptional2 (G g) ![x, y]

def ExceptionalDescentReduction : Prop :=
  ∀ G G', Lift G G' → RationalCastHeightComparison → BivariateSubstitutionBound G → RationalCurveZeroExceptionalBound G →
    ConjugateExceptionalDescent G'

def RationalFourPointReduction : Prop :=
  ∀ G G', Lift G G' → RationalCastHeightComparison → ConjugateSquareHeightDichotomy G → ConjugateExceptionalDescent G →
    RationalFourPointExceptionalBound G'

def RealFourPointAndSquareReduction : Prop :=
  ∀ B, RationalFourPointExceptionalBound B → RealFourPointExceptionalBound B ∧ UnitSquareExceptionalBound (B 1)

end ArithmeticResults.HomogeneousMap
