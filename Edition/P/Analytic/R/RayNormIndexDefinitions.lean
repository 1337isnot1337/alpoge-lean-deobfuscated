/- Reading edition
Defines local congruence and norm subgroups, positivity conditions, S-units, prime counts,
and the existence of ideal class representatives supported on prescribed primes.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def localCongruenceSubgroup (p : Ideal (𝓞 K)) (k : ℕ) : Subgroup Kˣ :=
  Subgroup.closure {a | ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (a : K) * (y : K) = (x : K) ∧ x - y ∈ p ^ k}

def normSubgroup : Subgroup Kˣ := (Units.map (Algebra.norm K : M →* K)).range

def localUnitNormIndex (p : Ideal (𝓞 K)) (k : ℕ) : ℕ := (localCongruenceSubgroup K p k ⊔ normSubgroup K M).index

def positiveAtComplexifiedPlaces : Subgroup Kˣ :=
  Subgroup.closure {a | ∀ v ∈ complexifiedRealPlaces K M, 0 < embedding_of_isReal v.2 (a : K)}

def sUnitSubgroup (S : Finset (Ideal (𝓞 K))) : Subgroup Kˣ :=
  ⨅ (q : Ideal (𝓞 K)) (_ : q.IsMaximal ∧ q ∉ S), localCongruenceSubgroup K q 0

def rayNormSubgroup (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) : Subgroup Kˣ :=
  positiveAtComplexifiedPlaces K M ⊓ ⨅ p ∈ S, (localCongruenceSubgroup K p (k p) ⊔ normSubgroup K M)

def primesAboveCount (p : Ideal (𝓞 K)) : ℕ :=
  Nat.card {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}

def HasSupportedIdealRepresentatives (F : Type) [Field F] [NumberField F] (P : Ideal (𝓞 F) → Prop) : Prop :=
  ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ∃ (J : Ideal (𝓞 F)) (a b : 𝓞 F), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
    Ideal.span {a} * I = Ideal.span {b} * J ∧ ∀ Q : Ideal (𝓞 F), Q.IsMaximal → J ≤ Q → P Q

def primeMultiplicity (m p : Ideal (𝓞 K)) : ℕ :=
  Multiset.count p (UniqueFactorizationMonoid.normalizedFactors m)

def primeSupport (m : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors m).toFinset

end

end NormIndex

end RayNormReciprocity

end Deduction2
