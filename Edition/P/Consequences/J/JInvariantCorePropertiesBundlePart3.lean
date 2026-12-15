/- Reading edition
Bundles the j-invariant orbit surjectivity, ramification orders, logarithmic growth, and
lattice comparison into a four-part summary theorem, and extends it with the integral
q-expansion and stabilizer cardinality.
-/

module
public import P.Consequences.M.ModularJSurjectivityAndOrbitsPart3
public import P.Consequences.J.JInvariantRamificationOrdersPart3
public import P.Consequences.L.LatticeAndModularJEqualityPart3
public import P.Consequences.J.JInvariantIntegralQExpansionPart3
public import P.Consequences.M.ModularStabilizerCardinalityByJPart3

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
