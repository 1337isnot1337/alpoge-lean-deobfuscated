/- Reading edition
Computes the zeroth Witt coordinate under matrix substitution and derives the substitution
formula for Frobenius lifts of individual polynomial variables.
-/

module
public import P.Arithmetic.W.WittSubstitutionAndScalarRestrictionPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem witt_matrix_subst_coeff_zero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι × Fin d) :
    wittLinearSubstitution p K ι d n c ((wittVariables p (fun _ : ι × Fin d => n) K l).coeff 0) =
      ∑ a : Fin d, C ((c l.2 a).coeff 0) * (wittVariables p (fun _ : ι × Fin d => n) K (l.1, a)).coeff 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ m : ι × Fin d, (wittVariables p (fun _ : ι × Fin d => 0) K m).coeff 0 = 0 := fun m => by
      simp [wittVariables]
    simp [h0]
  · have hX : (wittVariables p (fun _ : ι × Fin d => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : CoordIndex fun _ : ι × Fin d => n) := by
      simp [wittVariables, hn]
      try rfl
    rw [hX, wittLinearSubstitution, ev]
    erw [aeval_X]
    change WittVector.constantCoeff (∑ a : Fin d, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]

theorem witt_matrix_subst_frobenius_lift_X : SubstFrobeniusLift := by
  intro p _ K _ _ ι _ _ d n c q
  have hb : ∀ m : ι × Fin d, wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) K (X m) =
      (wittVariables p (fun _ : ι × Fin d => n) K m).coeff 0 ^ p ^ (n - 1) := fun m => by
    rw [wittFrobeniusSubstitution, aeval_X]
  rw [hb, map_pow, witt_matrix_subst_coeff_zero, sum_pow_char_pow, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hb, mul_pow, wittFrobeniusSubstitution, aeval_C, algebraMap_eq, map_pow]

end ArithmeticCore
