/- Reading edition
Defines the level-m modular polynomial at τ as the product of X − j(x·τ) over all Hecke
representatives x.
-/

module

public import P.AdditionalResults.H.HeckeRepresentativesOfLevelM
public import P.AdditionalResults.M.ModularJInvariantDefinition
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

noncomputable section

namespace ModularInvariant

def modularPoly (m : ℕ) (τ : ℍ) : ℂ[X] :=
  ∏ x ∈ heckeReps m, (X - C (jInvariant (heckeAct x τ)))

end ModularInvariant
