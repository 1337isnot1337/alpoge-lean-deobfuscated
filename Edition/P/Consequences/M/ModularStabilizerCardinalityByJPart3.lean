/- Reading edition
Computes the cardinality of the SL2(ℤ) stabilizer of an upper half-plane point as six,
four or two according to its j-invariant.
-/

module
public import P.Consequences.M.ModularJSurjectivityAndOrbitsPart3
public import P.Consequences.M.ModularJAtEllipticFixedPointsPart3
public import P.Consequences.M.ModularStabilizerConjugationInvariancePart3
public import P.Consequences.M.ModularStabilizerOfIPart3
public import P.Consequences.M.ModularStabilizerOfRhoPart3
public import P.Consequences.G.GenericJStabilizerHasOrderTwoPart3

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
