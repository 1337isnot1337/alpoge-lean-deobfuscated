/- Reading edition
Defines the finite set of triples (a, b, d) with ad = m and 0 ≤ b < d, and their action τ
↦ (aτ + b)/d on the upper half plane.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

@[expose] public section

open UpperHalfPlane

noncomputable section

namespace ModularInvariant

def heckeReps (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  m.divisorsAntidiagonal.biUnion fun ad ↦ (Finset.range ad.2).image fun b ↦ (ad.1, b, ad.2)

def heckeAct (x : ℕ × ℕ × ℕ) (τ : ℍ) : ℍ :=
  ofComplex (((x.1 : ℂ) * τ + x.2.1) / x.2.2)

end ModularInvariant
