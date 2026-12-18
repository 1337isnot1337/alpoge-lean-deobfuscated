/- Reading edition
Defines ray-class Hecke characters with real-place sign data, their L-series and gamma
factors, and states analytic continuation with growth bounds and the Dedekind zeta
functional equation as propositions.
-/

module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

@[expose] public section

namespace ZetaTheory

open NumberField NumberField.InfinitePlace Complex

noncomputable def signPosNeg (x : ℝ) : ℂ := if 0 < x then 1 else -1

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
    toFun (Ideal.span {a}) = ∏ v ∈ realSignPlaces, signPosNeg (embedding_of_isReal v.2 (a : K))

namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

def IsPrincipalCharacter (c : HeckeCharacter K) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I = 1

noncomputable def coeff (c : HeckeCharacter K) (n : ℕ) : ℂ :=
  ∑ᶠ (I : Ideal (𝓞 K)) (_ : Ideal.absNorm I = n), c.toFun I

noncomputable def lFunction (c : HeckeCharacter K) (s : ℂ) : ℂ :=
  LSeries c.coeff s

noncomputable def archimedeanGammaFactor2 (c : HeckeCharacter K) (s : ℂ) : ℂ :=
  Gammaℝ s ^ (nrRealPlaces K - c.realSignPlaces.card) * Gammaℝ (s + 1) ^ c.realSignPlaces.card *
    Gammaℂ s ^ nrComplexPlaces K

end HeckeCharacter

def heckeAnalyticContinuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : HeckeCharacter K),
    (∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
      (∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.archimedeanGammaFactor2 s * c.lFunction s) ∧
      (¬ c.IsPrincipalCharacter → ξ 1 = 0 ∧ ξ 0 = 0)) ∧
    (∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.lFunction s) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B)

def dedekindZetaFunctionalEquation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s

end ZetaTheory
