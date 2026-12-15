/- Reading edition
Defines n-th power and local congruence subgroups of units, their joint Kummer subgroup,
ideals avoiding a prime set, ray class representation maps, and Kummer-generated
extensions.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable (K : Type) [Field K] [NumberField K]

def nthPowerSubgroup (n : ℕ) : Subgroup Kˣ := (powMonoidHom n : Kˣ →* Kˣ).range

def localCongruenceInter (S : Finset (Ideal (𝓞 K))) (k : ℕ) : Subgroup Kˣ :=
  ⨅ p ∈ S, RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k

def kummerSubgroup (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) : Subgroup Kˣ :=
  nthPowerSubgroup K n ⊔ localCongruenceInter K S k ⊔ RayNormReciprocity.NormIndex.sUnitSubgroup K S

def SupportedOnPrimes (S : Finset (Ideal (𝓞 K))) (J : Ideal (𝓞 K)) : Prop :=
  ∀ Q : Ideal (𝓞 K), Q.IsMaximal → J ≤ Q → Q ∈ S

def AvoidsPrimes (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) : Prop :=
  ∀ p ∈ S, ¬ I ≤ p

def IsRayClassRepresentation (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (ρ : Ideal (𝓞 K) → Kˣ ⧸ kummerSubgroup K n S k) :
    Prop :=
  ∀ (I J : Ideal (𝓞 K)) (a b : 𝓞 K) (u : Kˣ), I ≠ ⊥ → J ≠ ⊥ → a ≠ 0 → SupportedOnPrimes K S J →
    Ideal.span {a} * I = Ideal.span {b} * J → (u : K) * (a : K) = (b : K) →
      ρ I = (u : Kˣ ⧸ kummerSubgroup K n S k)

def IsKummerGenerated (n : ℕ) (L : Type) [Field L] [NumberField L] [Algebra K L] (G : Set Kˣ) : Prop :=
  (∀ u ∈ G, ∃ α : L, α ^ n = algebraMap K L u) ∧
    ∀ σ : Gal(L/K), (∀ α : L, (∃ u ∈ G, α ^ n = algebraMap K L u) → σ α = α) → σ = 1

end

end Deduction2.ZetaDivisibility.CoverStatement
