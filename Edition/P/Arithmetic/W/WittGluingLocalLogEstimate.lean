/- Reading edition
Defines a growth condition bounding the negative local logarithmic sum for solutions of
bounded polynomial systems satisfying Witt gluing and specified local estimates.
-/

module
public import P.Arithmetic.W.WittPolynomialHeightBoundStatements
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open MvPolynomial NumberField Module StatementData
open ArithmeticCore.HeightElimination (onePlusLogAbsDiscriminant)
open ArithmeticCore.V.Vojta (Good Bounded2)

def IsWittGluingLogBound (G : ℕ → ℕ) : Prop :=
  Good G ∧ ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι)
    (β : φ → ι) (s : ℕ), 0 < s → Fintype.card ι ≤ s → Fintype.card ζ ≤ s → Fintype.card φ ≤ s →
    (∀ q ∈ S, Bounded2 s q) → WittGluingCondition (Ideal.span S) z β s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), onePlusLogAbsDiscriminant F ≤ J / G s →
        VanishesOnIdeal3 (Ideal.span S) t → (∀ f i, ht (t (z f i)) ≤ s * J) → (∀ f, ht (t (β f)) ≤ s * J) →
        (∀ f, t (β f) ≠ 0) →
        (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (J / G s)) →
        negativeLocalLogSum (fun f => t (β f)) a b < J / s

end ArithmeticCore.FrobeniusProjectiveFiltration
