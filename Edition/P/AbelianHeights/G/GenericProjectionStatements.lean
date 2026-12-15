/- Reading edition
Defines elimination loci and central projections and states the propositions that a
generic linear projection is injective on such loci, together with reductions linking
these statements.
-/

module
public import P.AbelianHeights.G.GenericLinearProjectionCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def eliminationLocus (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) : Set (ι → ℂ) :=
  {x | (∀ i, nestedEval (E i) (fun j => eval x (coord j)) (x i) = 0) ∧
    eval (fun j => eval x (coord j)) N = 0}

def centralProjection [Fintype ι] (b : Fin d → ι → ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) : Fin d → ℂ :=
  fun j => -(∑ i, b j i * (x i - p i)) / (x i₀ - p i₀)

def PrimeEliminationStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PrimitiveElementPresentation ι d), P.IsPrime → 𝒢.IsGenericProjection P h →
    ∀ g : MvPolynomial ι ℂ, g ∉ P → ∃ N : MvPolynomial (Fin d) ℂ, N ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval x g = 0 → eval (𝒢.coordProjection2 x) N = 0

def ProjectionRelationStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ (p : ι → ℂ) (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ eliminationLocus coord E N, x i₀ ≠ p i₀ → eval (centralProjection b p i₀ x) R = 0

def GenericInjectivityCriterion : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (S : Set (ι → ℂ)) (p : ι → ℂ), IsClosed S →
    (∀ (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ S, x i₀ ≠ p i₀ → eval (centralProjection b p i₀ x) R = 0) →
    ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ S, (∀ j, eval x (linearProjectionCoordinates a j) = eval p (linearProjectionCoordinates a j)) →
      x = p

def GenericFiberSingletonStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ p : ι → ℂ, ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ eliminationLocus coord E N,
      (∀ j, eval x (linearProjectionCoordinates a j) = eval p (linearProjectionCoordinates a j)) → x = p

def GenericFiberReduction : Prop :=
  GenericInjectivityCriterion → ProjectionRelationStatement →
    GenericFiberSingletonStatement

def EliminationToMainReduction : Prop :=
  PrimeEliminationStatement → GenericFiberSingletonStatement → GenericFiberAvoidsOtherZeros

end ArithmeticCore.AbelianHeights2
