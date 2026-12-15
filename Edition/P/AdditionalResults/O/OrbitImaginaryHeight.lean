/- Reading edition
Defines the orbit height of a point in the upper half plane as the supremum of imaginary
parts over its SL(2, ℤ) orbit.
-/

module

public import Mathlib.NumberTheory.Modular

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace ModularInvariant

def orbitHeight (τ : ℍ) : ℝ := ⨆ γ : SL(2, ℤ), (γ • τ).im

end ModularInvariant
