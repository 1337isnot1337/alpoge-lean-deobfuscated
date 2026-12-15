/- Reading edition
Defines Frobenius character products, ramified places, ray congruence conditions and ideal
quotients by relative norms, together with reciprocity and quotient cardinality
statements.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def arithmeticFrobeniusOrOne (p : Ideal (𝓞 K)) : Gal(M/K) :=
  if h : ∃ σ : Gal(M/K), ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧
      IsArithFrobAt (𝓞 K) σ Q then h.choose else 1

def frobeniusCharacterProduct (ψ : Gal(M/K) →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  ((UniqueFactorizationMonoid.normalizedFactors I).map fun p => (ψ (arithmeticFrobeniusOrOne K M p) : ℂ)).prod

def isRamifiedPrime (p : Ideal (𝓞 K)) : Prop :=
  ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧ Q.inertia Gal(M/K) ≠ ⊥

def complexifiedRealPlaces : Finset {v : InfinitePlace K // v.IsReal} :=
  Finset.univ.filter fun v => ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v.1 ∧ w.IsComplex

def satisfiesRayCondition (m : Ideal (𝓞 K)) (a : 𝓞 K) : Prop :=
  a ≠ 0 ∧ a - 1 ∈ m ∧ ∀ v ∈ complexifiedRealPlaces K M, 0 < embedding_of_isReal v.2 (a : K)

def rayNormRelation (m I J : Ideal (𝓞 K)) : Prop :=
  ∃ (a b : 𝓞 K) (A B : Ideal (𝓞 M)), satisfiesRayCondition K M m a ∧ satisfiesRayCondition K M m b ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧
    IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 M))) ∧ IsCoprime B (m.map (algebraMap (𝓞 K) (𝓞 M))) ∧
    Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I = Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J

def CoprimeNonzeroIdeal (m : Ideal (𝓞 K)) : Type _ := {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ IsCoprime I m}

def rayNormQuotientCard (m : Ideal (𝓞 K)) : ℕ :=
  Nat.card (Quot fun I J : CoprimeNonzeroIdeal K m => rayNormRelation K M m I.1 J.1)

def principalIdealReciprocity (ψ : Gal(M/K) →* ℂˣ) : Prop :=
  ∃ m : Ideal (𝓞 K), m ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m ≤ p ↔ isRamifiedPrime K M p)) ∧
    ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m →
      frobeniusCharacterProduct K M ψ (Ideal.span {a}) = ∏ v ∈ complexifiedRealPlaces K M, complexSign (embedding_of_isReal v.2 (a : K))

def cyclicRayNormLowerBound : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M],
    IsCyclic Gal(M/K) → ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧
      (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ isRamifiedPrime K M p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → Module.finrank K M ≤ rayNormQuotientCard K M m

def rayNormUpperBound : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (m : Ideal (𝓞 K)), m ≠ ⊥ → rayNormQuotientCard K M m ≤ Module.finrank K M

end

end RayNormReciprocity

end Deduction2
