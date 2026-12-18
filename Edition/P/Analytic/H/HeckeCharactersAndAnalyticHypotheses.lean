/- Reading edition
Define Hecke characters with a finite set of real sign
places, their L-series and archimedean factors. Specify
the six analytic inputs used in the Chebotarev argument.
-/

import Mathlib

namespace Deduction2

open NumberField NumberField.InfinitePlace Complex

def dirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
    χ.LFunction s = 0 → s.re = 1 / 2

def internalERH : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2

noncomputable def complexSign (x : ℝ) : ℂ := if 0 < x then 1 else -1

structure HeckeCharacter (K : Type*) [Field K] [NumberField K] where
  toFun : Ideal (𝓞 K) → ℂ
  modulus : Ideal (𝓞 K)
  realSignPlaces : Finset {v : InfinitePlace K // v.IsReal}
  modulus_ne_bot : modulus ≠ ⊥
  map_top : toFun ⊤ = 1
  map_mul : ∀ I J : Ideal (𝓞 K), toFun (I * J) = toFun I * toFun J
  norm_le_one : ∀ I : Ideal (𝓞 K), ‖toFun I‖ ≤ 1
  eq_zero_iff : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → (toFun I = 0 ↔ ¬ IsCoprime I modulus)
  map_span : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ modulus →
    toFun (Ideal.span {a}) = ∏ v ∈ realSignPlaces, complexSign (embedding_of_isReal v.2 (a : K))

namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

def IsPrincipalCharacter (c : HeckeCharacter K) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I = 1

noncomputable def coeff (c : HeckeCharacter K) (n : ℕ) : ℂ :=
  ∑ᶠ (I : Ideal (𝓞 K)) (_ : Ideal.absNorm I = n), c.toFun I

noncomputable def lSeries (c : HeckeCharacter K) (s : ℂ) : ℂ :=
  LSeries c.coeff s

noncomputable def heckeGammaFactor (c : HeckeCharacter K) (s : ℂ) : ℂ :=
  Gammaℝ s ^ (nrRealPlaces K - c.realSignPlaces.card) * Gammaℝ (s + 1) ^ c.realSignPlaces.card *
    Gammaℂ s ^ nrComplexPlaces K

end HeckeCharacter

def heckeAnalyticContinuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : HeckeCharacter K),
    (∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
      (∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.heckeGammaFactor s * c.lSeries s) ∧
      (¬ c.IsPrincipalCharacter → ξ 1 = 0 ∧ ξ 0 = 0)) ∧
    (∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.lSeries s) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B)

def dedekindZetaFunctionalEquation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s

def completedHeckeGrowthBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : HeckeCharacter K) (ξ : ℂ → ℂ), Differentiable ℂ ξ →
    (∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.heckeGammaFactor s * c.lSeries s) →
    ∃ C : ℝ, ∀ s : ℂ, ‖ξ s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))

open scoped Classical in
def galoisCharacterRealization : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ), ∃ c : HeckeCharacter K,
    (∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] (σ : Gal(L/K)), IsArithFrobAt (𝓞 K) σ Q →
      c.toFun (Q.under (𝓞 K)) =
        if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then (ψ σ : ℂ) else 0) ∧
    ∀ (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K)),
      φ.comp (algebraMap K L) = v.1.embedding → ComplexEmbedding.IsConj φ τ →
      (v ∈ c.realSignPlaces ↔ ψ τ ≠ 1)

structure ChebotarevAnalyticInputs : Prop where
  dirichletZeros : dirichletGRH
  dedekindZeros : internalERH
  zetaFunctionalEquation : dedekindZetaFunctionalEquation
  heckeContinuation : heckeAnalyticContinuation
  order : completedHeckeGrowthBound
  galoisRealization : galoisCharacterRealization

end Deduction2
