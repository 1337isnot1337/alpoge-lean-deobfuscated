/- Reading edition
Defines the algebraic integer in the ring of integers of a number field obtained by
forming an integer linear combination of elements of an integral basis.
-/

module
public import Mathlib
public import P.ZeroEstimates.I.IntegralBasisHouseBounds

@[expose] public section

open NumberField
open scoped BigOperators Classical

noncomputable section

namespace ZeroEstimates.Field

variable {L : Type*} [Field L] [NumberField L] {κ : Type*} [Fintype κ] [DecidableEq κ]

def basisLinearCombination2 (ω : Module.Basis κ ℤ (𝓞 L)) (y : κ → ℤ) : 𝓞 L :=
  ∑ j, y j • ω j

end ZeroEstimates.Field
