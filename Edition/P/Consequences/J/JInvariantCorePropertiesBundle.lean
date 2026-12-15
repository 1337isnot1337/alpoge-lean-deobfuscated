/- Reading edition
Bundles the j-invariant orbit surjectivity, ramification orders, logarithmic growth, and
lattice comparison into a four-part summary theorem, and extends it with the integral
q-expansion and stabilizer cardinality.
-/

module
public import P.Consequences.M.ModularJSurjectivityAndOrbits
public import P.Consequences.J.JInvariantRamificationOrders
public import P.Consequences.L.LatticeAndModularJEquality
public import P.Consequences.J.JInvariantIntegralQExpansion
public import P.Consequences.M.ModularStabilizerCardinalityByJ

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem j_invariant_core_properties : jSurjectiveOrbits ∧ jRamificationOrder ∧ jLogGrowth ∧ latticeJEqJ :=
  ⟨j_surjective_and_orbits, j_ramification_order, log_norm_j_near_two_pi_im, lattice_j_eq_modular_j⟩

theorem j_invariant_full_properties :
    jSurjectiveOrbits ∧ jRamificationOrder ∧ jLogGrowth ∧ latticeJEqJ ∧ jIntegralExpansion ∧ stabilizerCard :=
  ⟨j_surjective_and_orbits, j_ramification_order, log_norm_j_near_two_pi_im, lattice_j_eq_modular_j, j_integral_expansion,
    stabilizer_card_by_j⟩

end ArithmeticResults
