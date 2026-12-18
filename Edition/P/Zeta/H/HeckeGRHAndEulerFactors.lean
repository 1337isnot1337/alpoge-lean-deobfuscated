/- Reading edition
Defines the generalized Riemann hypothesis for Hecke characters, finite-order characters
on coprime ideals, GRH for all number fields, and functions given by finite products of
Euler-type factors.
-/

module

public import P.Zeta.H.HeckeCharacterLFunctions

@[expose] public section

namespace ZetaTheory

open NumberField

namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
def SatisfiesGeneralizedRiemannHypothesis (c : HeckeCharacter K) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.IsPrincipalCharacter then s - 1 else 1) * c.lFunction s) ∧
    ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

def hasOrderDividing (c : HeckeCharacter K) (n : ℕ) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1

end HeckeCharacter

def heckeGRH : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : HeckeCharacter K), c.SatisfiesGeneralizedRiemannHypothesis

namespace PairingBounds.PairingBoxLowerBound

def isFiniteEulerProduct (E : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℂ) (b : Fin n → ℕ) (e : Fin n → ℤ), (∀ i, ‖a i‖ ≤ 1 ∧ 2 ≤ b i) ∧
    ∀ s : ℂ, E s = ∏ i, (1 - a i * (b i : ℂ) ^ (-s)) ^ e i

end PairingBounds.PairingBoxLowerBound

end ZetaTheory
