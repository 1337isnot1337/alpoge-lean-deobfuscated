/- Reading edition
Identifies the lattice j-invariant with the modular j-function by expressing lattice
invariants and the discriminant through normalized Eisenstein series.
-/

module
public import P.Consequences.S.ScaledLatticeEisensteinInvariantsPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem scaled_period_pair_one (τ : ℍ) : scaledPeriodPair4 τ 1 one_ne_zero = periodPairOf τ := by
  unfold scaledPeriodPair4 periodPairOf
  congr 1
  exact one_mul _

private theorem lattice_c4_eq_eisenstein (τ : ℍ) :
    latticeC4 τ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ := by
  rw [latticeC4, ← scaled_period_pair_one, scaled_lattice_g2_eq_eisenstein]
  field_simp

private theorem lattice_c6_eq_eisenstein (τ : ℍ) :
    latticeC6 τ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ := by
  rw [latticeC6, ← scaled_period_pair_one, scaled_lattice_g3_eq_eisenstein]
  field_simp

private theorem lattice_discriminant_eq_modular (τ : ℍ) :
    latticeDiscriminant τ = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [latticeDiscriminant, lattice_c4_eq_eisenstein, lattice_c6_eq_eisenstein,
    ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem lattice_j_eq_modular_j : latticeJEqJ := by
  intro τ
  have hπ : (2 * (π : ℂ)) ^ 12 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_ne_zero))
  rw [latticeJ, lattice_discriminant_eq_modular, lattice_c4_eq_eisenstein, modularJ, mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ hπ

end ArithmeticResults
