/- Reading edition
Proves that a half period plus a p-torsion point is never a lattice point for odd primes
p, by showing 1/2 + v/p has denominator different from one.
-/

module
public import P.Consequences.D.DerivativeLowerBoundStepStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof

namespace ShiftedTorsionNotInLattice

lemma half_add_div_den_ne_one {p : ℕ} (hp : p % 2 = 1) (v : ℕ) :
    ((1 / 2 + v / p : ℚ)).den ≠ 1 := by
  intro h
  have hp0 : (p : ℚ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  have e := Rat.coe_int_num_of_den_eq_one h
  set n := (1 / 2 + v / p : ℚ).num
  have e2 : (2 * p * n : ℚ) = p + 2 * v := by
    rw [e]; field_simp
  have hTwoPN : (2 * p * n : ℤ) = p + 2 * v := by exact_mod_cast e2
  have hTwoPNMul : 2 * ((p : ℤ) * n) = p + 2 * v := by rw [← hTwoPN]; ring
  generalize (p : ℤ) * n = k at hTwoPNMul
  omega

end ShiftedTorsionNotInLattice

open ShiftedTorsionNotInLattice in
theorem shifted_torsion_not_mem_lattice : ShiftedTorsionNotInLattice := by
  intro p hprime Λ a hp3
  have hp : p % 2 = 1 := by
    rcases hprime.out.eq_two_or_odd with h | h
    · omega
    · exact h
  have hp0 : (p : ℂ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  constructor
  · intro hmem
    have e : halfPeriodAddTorsionLift Λ ![1, 0] a =
        (((1 / 2 + (a 0).val / p : ℚ)) : ℂ) * Λ.ω₁ + (((a 1).val / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp only [halfPeriodAddTorsionLift, torsionLift]
      push_cast
      simp [ZMod.val_one]
      field_simp
      ring
    rw [e, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hmem
    exact half_add_div_den_ne_one hp _ hmem.1
  · intro hmem
    have e : halfPeriodAddTorsionLift Λ ![0, 1] a =
        ((((a 0).val / p : ℚ)) : ℂ) * Λ.ω₁ + ((1 / 2 + (a 1).val / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp only [halfPeriodAddTorsionLift, torsionLift]
      push_cast
      simp [ZMod.val_one]
      field_simp
      ring
    rw [e, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hmem
    exact half_add_div_den_ne_one hp _ hmem.2

end ArithmeticResults.EllipticTorsionTheory.AuxiliaryLowerBoundProof
