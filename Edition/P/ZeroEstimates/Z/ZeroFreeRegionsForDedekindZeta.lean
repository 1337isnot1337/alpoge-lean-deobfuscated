/- Reading edition
Defines, for a number field K and σ0, existence of a holomorphic continuation of
(s−1)ζ_K(s) nonvanishing on Re s > σ0, and states this for σ0 = 1/2 for all number fields.
-/

module

public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

namespace ZeroEstimates

open NumberField

def hasZeroFreeHalfPlane (K : Type*) [Field K] [NumberField K] (σ₀ : ℝ) : Prop :=
  ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {s : ℂ | σ₀ < s.re} ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, σ₀ < s.re → Z s ≠ 0

def dedekindZeroFreeRightOfHalf : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], hasZeroFreeHalfPlane K (1 / 2)

end ZeroEstimates
