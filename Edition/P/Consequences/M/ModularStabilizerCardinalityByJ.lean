/- Reading edition
Computes the cardinality of the SL2(ℤ) stabilizer of an upper half-plane point as six,
four or two according to its j-invariant.
-/

module
public import P.Consequences.M.ModularJSurjectivityAndOrbits
public import P.Consequences.M.ModularJAtEllipticFixedPoints
public import P.Consequences.M.ModularStabilizerConjugationInvariance
public import P.Consequences.M.ModularStabilizerOfI
public import P.Consequences.M.ModularStabilizerOfRho
public import P.Consequences.G.GenericJStabilizerHasOrderTwo

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem stabilizer_card_by_j : stabilizerCard := by
  intro τ
  split_ifs with h₀ h₁
  · obtain ⟨g, hg⟩ := (j_surjective_and_orbits.2 UpperHalfPlane.ρ τ).1 (modular_j_rho_eq_zero.trans h₀.symm)
    subst hg
    rw [stabilizer_card_smul_eq, card_stabilizer_rho]
  · obtain ⟨g, hg⟩ := (j_surjective_and_orbits.2 UpperHalfPlane.I τ).1 (modular_j_I_eq_1728.trans h₁.symm)
    subst hg
    rw [stabilizer_card_smul_eq, card_stabilizer_i]
  · exact card_stabilizer_eq_two_of_generic_j h₀ h₁

end ArithmeticResults
