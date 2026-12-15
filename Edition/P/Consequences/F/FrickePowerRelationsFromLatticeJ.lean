/- Reading edition
Derives the square and cube relations among the three Fricke functions from the lattice
discriminant identity and agreement of the two j-invariants.
-/

module
public import P.Consequences.M.MatrixAgreementAndModularLifting
public import P.Consequences.L.LatticeInvariantsAsEisensteinPart2
public import P.Consequences.F.FrickeAndKroneckerPropertyStatements

@[expose] public section

namespace ArithmeticResults.recursiveStep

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

end ArithmeticResults.recursiveStep
