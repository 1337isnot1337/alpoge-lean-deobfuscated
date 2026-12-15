/- Reading edition
Shows that two upper half-plane points with equal modular j-values lie in the same orbit
under the action of SL2(ℤ).
-/

module
public import P.Consequences.S.ScaledLatticeEisensteinInvariantsPart2
public import P.Consequences.P.PeriodLatticeUniquenessFromInvariantsPart2
public import P.Consequences.E.EqualJInvariantEisensteinScalingPart2
public import P.Consequences.H.HomotheticLatticesGiveModularOrbitsPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem exists_sl2_smul_of_modular_j_eq {τ₁ τ₂ : ℍ} (h : modularJ τ₁ = modularJ τ₂) :
    ∃ g : SL(2, ℤ), g • τ₁ = τ₂ := by
  obtain ⟨μ, hμ, h₄, h₆⟩ := eisenstein_scaling_of_modularJ_eq h
  have hν : μ⁻¹ ≠ 0 := inv_ne_zero hμ
  refine exists_smul_eq_of_scaled_lattice_eq hν (lattice_eq_of_invariants_eq ?_ ?_)
  · rw [scaled_lattice_g2_eq_eisenstein, scaled_lattice_g2_eq_eisenstein, h₄]
    field_simp
  · rw [scaled_lattice_g3_eq_eisenstein, scaled_lattice_g3_eq_eisenstein, h₆]
    field_simp

end ArithmeticResults
