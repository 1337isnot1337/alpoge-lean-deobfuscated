/- Reading edition
Produces a computable constant c such that every nonzero form of bounded size satisfying
the model condition over a field where c is nonzero has some selection with nonsingular
determinant.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.T.TransversalityViaNilpotentAndDiagonalActions

set_option autoImplicit false
namespace ProjectiveVarieties2.E
theorem exists_nonsingular_minor_uniform : DirectionsIncluded → ArithmeticToolkit → StabilizerJordanDecomposition → TransversalityMatrixInvertible := by
  intro o e hj
  have c := fun {f g : ℕ → ℕ} => (e.addClosure f g).2
  have i : Computable fun σ : ℕ => σ := Computable.id
  have q := (c i i).2.1
  refine ⟨_, (c (c (c i (c i q).2.1).1 (c (c i i).2.2.2 (c q i).2.2.1).2.1).1 i).2.2.2, fun σ => ⟨Nat.factorial_pos _, fun s N n d a b k _ F l h ha hd =>
    Estimates28.exists_det_ne_zero_of_model o.toFormLaws o.pointCriterion o.separationCriterion hj F (fun m p u z => h ?_) ha hd⟩⟩
  obtain ⟨t, ht⟩ := Nat.dvd_factorial p (u.trans (Estimates28.discriminant_estimates_le_bound l hd))
  exact (congrArg Nat.cast ht).trans (by rw [Nat.cast_mul, z, zero_mul])
end ProjectiveVarieties2.E
