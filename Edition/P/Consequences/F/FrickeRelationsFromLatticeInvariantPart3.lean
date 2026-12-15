/- Reading edition
Derives the quadratic and cubic Fricke relations from equality of the lattice and modular
j-invariants using the nonzero lattice discriminant.
-/

module
public import P.Consequences.L.LatticeInvariantsAsEisensteinPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane

theorem fricke_relations_of_lattice_j (hL : latticeJEqJ) : frickeRelations := by
  intro p _ v τ
  rw [← hL τ]
  have hd := latticeDisc_ne_zero τ
  have hD : 1728 * latticeDiscriminant τ = latticeC4 τ ^ 3 - latticeC6 τ ^ 2 := by
    rw [latticeDiscriminant]
    ring
  simp only [frickeFunction, latticeJ]
  constructor
  · field_simp
    linear_combination (latticeC4 τ ^ 2 * torsionWeierstrassP p v τ ^ 2) * hD
  · field_simp
    linear_combination (latticeC4 τ ^ 3 * latticeC6 τ * torsionWeierstrassP p v τ ^ 3) * hD

end ArithmeticResults
