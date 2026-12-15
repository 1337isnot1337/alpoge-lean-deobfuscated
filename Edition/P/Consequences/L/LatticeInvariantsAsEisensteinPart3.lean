/- Reading edition
Expresses lattice c4, c6 and discriminant for the period pair (1,τ) as (2π)^k multiples of
E4, E6 and the modular discriminant, deducing the discriminant never vanishes.
-/

module
public import P.Consequences.S.ShiftedQExpansionsAndTorsionSeriesPart3
public import P.Consequences.S.ScaledLatticeEisensteinInvariantsPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Complex Real

theorem periodPairOf_eq (τ : ℍ) : periodPairOf τ = scaledPeriodPair4 τ 1 one_ne_zero := by
  simp [periodPairOf, scaledPeriodPair4]

theorem latticeC4_eq_E4 (τ : ℍ) : latticeC4 τ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ := by
  rw [latticeC4, periodPairOf_eq, scaled_lattice_g2_eq_eisenstein]
  ring

theorem latticeC6_eq_E6 (τ : ℍ) : latticeC6 τ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ := by
  rw [latticeC6, periodPairOf_eq, scaled_lattice_g3_eq_eisenstein]
  ring

theorem latticeDisc_eq_discriminant (τ : ℍ) :
    latticeDiscriminant τ = (2 * (π : ℂ)) ^ 12 * ModularForm.discriminant τ := by
  rw [latticeDiscriminant, latticeC4_eq_E4, latticeC6_eq_E6, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

theorem latticeDisc_ne_zero (τ : ℍ) : latticeDiscriminant τ ≠ 0 := by
  rw [latticeDisc_eq_discriminant]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pi_ne_zero)))
    (ModularForm.discriminant_ne_zero τ)

end ArithmeticResults
