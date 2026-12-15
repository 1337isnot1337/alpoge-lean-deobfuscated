import RationalAbc.Elimination.ComplementTranslation
import RationalAbc.Elimination.WeightedRemainder
import RationalAbc.Elimination.PolynomialDependence
import RationalAbc.Elimination.SubspaceReduction
import RationalAbc.Elimination.Support

/-!
# The shift used in polynomial elimination

Project 11, P.M90124. Original mathematics by Alpöge–Anonymous–Claude.
The outer variables are indexed by φ, embedded in the original σ.
A complementary shift fixes the remaining variables. Attach a fresh
univariate parameter to each shifted polynomial. The first goal is a
relation with nonzero leading coefficient involving only the remaining
variables. The determinant step then forces an ideal power. Its exponent
counts the low-weight outer monomials.
-/

open MvPolynomial Finsupp
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M90124 · lines 48–50
def parameterShift {σ φ K : Type} [Field K] (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (Q : MvPolynomial σ K) : MvPolynomial φ (Polynomial (MvPolynomial σ K)) :=
  C Polynomial.X * MvPolynomial.map Polynomial.C (τ Q)

-- Project 11 · P.M90124 · lines 52–60
structure EliminationData {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ) : Prop where
  shift : ComplementShift w f τ
  fg : U.FG
  weightBound : ∀ Q ∈ U, NaturalWeightBound w Q γ
  lt : γ < g
  box : ∀ v, a v * w (f v) = g
  hasWitness : ∃ R ∈ Ideal.span (U : Set (MvPolynomial σ K)), R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ

-- Project 11 · P.M90124 · lines 62–68
def LeadingCoefficientRelation : Prop :=
  ∀ (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ), EliminationData w f τ U a γ g →
    ∃ f₀ ∈ U, ∃ (h : φ → MvPolynomial σ K) (M : Polynomial (MvPolynomial σ K)),
      (∀ v, h v ∈ U) ∧ M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      C M ∈ Ideal.span (insert (parameterShift τ f₀) (Set.range fun v => X v ^ a v + parameterShift τ (h v)))

-- Project 11 · P.M90124 · lines 70–76
def DeterminantIdealPower : Prop :=
  ∀ (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g δ : ℕ) (J : Ideal (MvPolynomial σ K)), EliminationData w f τ U a γ g → δ < g →
    (∀ Q ∈ U, ∀ β, weight (w ∘ f) β ≤ δ → (τ Q).coeff β ∈ J) →
    ∃ R, R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ ∧ R ∈ J ^ {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard ∧
      NaturalWeightBound w R (γ * ∏ v, a v)

-- Project 11 · P.M90124 · line 97
def LeadingCoefficientReduction : Prop := PolynomialDependence → SubspaceReduction → LeadingCoefficientRelation

-- Project 11 · P.M90124 · line 98
def DeterminantReduction : Prop := UniqueBoxRemainder → WeightedRemainderBound → DivisorPreservesSupport → LeadingCoefficientRelation → DeterminantIdealPower

end RationalAbcReading.Elimination
