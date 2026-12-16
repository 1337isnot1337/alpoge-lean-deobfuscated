/- Reading edition
Defines bounded-norm prime counts, unramified primes admitting a specified arithmetic
Frobenius and the generalized Riemann hypothesis for regularized Hecke L-series.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses

namespace Deduction2

section Primes

open NumberField IsDedekindDomain Filter Topology

noncomputable section

def primeIdealCount {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : ℕ :=
  {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.ncard

def frobeniusPrimes {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (σ : Gal(L/K)) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
    Q.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q}

end

end Primes

section Line

open NumberField NumberField.InfinitePlace IsDedekindDomain Filter Topology
open scoped nonZeroDivisors

noncomputable section

open scoped Classical in
def HeckeCharacter.satisfiesGRH {K : Type*} [Field K] [NumberField K] (c : HeckeCharacter K) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.IsPrincipalCharacter then s - 1 else 1) * c.lSeries s) ∧
    ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

def heckeGRH : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : HeckeCharacter K), c.satisfiesGRH

end

end Line

end Deduction2
