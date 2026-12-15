/- Reading edition
Shows the lattice discriminant (E4³ − E6²)/1728 at any point of the upper half plane is
nonzero, assuming the Weierstrass ℘ fibre description.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.W.WeierstrassHalfPeriodsAndDiscriminant

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

theorem lattice_discriminant_ne_zero (hF : WeierstrassPFiberDescription) (τ : ℍ) : latticeDiscriminant τ ≠ 0 := by
  have h : latticeDiscriminant τ = latticeDiscriminant2 (periodPairOf τ) := by
    simp only [latticeDiscriminant, latticeC4, latticeC6, latticeDiscriminant2]
    ring
  rw [h]
  exact (discriminant_and_zeros_of_wp_fibers hF (periodPairOf τ)).1

end ArithmeticResults
