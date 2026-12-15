/- Reading edition
Defines a linear evaluation map sending coordinate tuples modulo m to families of modular
residues by pairing coordinates against ring homomorphisms evaluated on an integral basis.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : Type} [Fintype T] {m : ℕ}

def evalBasisCoords (b : Module.Basis D ℤ O) (ρ : T → O →+* ZMod m) (x : D → ZMod m) : T → ZMod m :=
  fun τ => ∑ j, x j * ρ τ (b j)

end ZeroEstimates.Field
