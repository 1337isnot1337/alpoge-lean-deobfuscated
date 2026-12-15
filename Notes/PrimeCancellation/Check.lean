import Notes.PrimeCancellation.Proof
import P.Arithmetic.F.FactorialDenominatorsForIntegralSolutions
import Lean

open ArithmeticCore.Specialization12 PrimeCancellation Matrix

example : (type_of% @PrimeCancellation.source) = (type_of% @integral_solution_bound_of_lift) := rfl

/-- The equation 6u + 10v = b over the integers. -/
def sixTen : Matrix (Fin 1) (Fin 2) ℤ := !![6, 10]

-- From a solution for 14 to a solution for 2, using the kernel vector (20, -12).
example : sixTen *ᵥ ![-1, 2] = ![14] ∧ sixTen *ᵥ ![20, -12] = 0 ∧
    ![-1, 2] - ![20, -12] = (7 : ℤ) • ![-3, 2] ∧ sixTen *ᵥ ![-3, 2] = ![2] := by decide

theorem sixTen_solvable (b : Fin 1 → ℤ) : (∃ x, sixTen *ᵥ x = b) ↔ 2 ∣ b 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨3 * x 0 + 5 * x 1, by simp [sixTen, mulVec, dotProduct, Fin.sum_univ_two]; ring⟩
  · rintro ⟨t, ht⟩
    refine ⟨![2 * t, -t], funext fun i => ?_⟩
    fin_cases i
    simp [sixTen, mulVec, dotProduct, Fin.sum_univ_two, ht]
    ring

-- Only the prime 2 cannot be cancelled, so only the kernel modulo 2 fails to lift.
theorem sixTen_primes {p : ℕ} (hp : p.Prime) : KernelLifts sixTen p ↔ p ≠ 2 := by
  rw [← cancels_iff sixTen (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
    (by exact_mod_cast hp.ne_zero))]
  simp only [Cancels, sixTen_solvable]
  constructor
  · rintro cancel rfl
    exact absurd (cancel (fun _ => 1) (by simp)) (by decide)
  · intro odd b even
    rw [Pi.smul_apply, nsmul_eq_mul] at even
    refine (Int.prime_two.dvd_mul.1 even).resolve_left fun h => odd ?_
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (by exact_mod_cast h)).symm

-- A power of N! may be needed. For 2ᵉ x = 1 · 2ᵃ with N = 2 the exponent a is at least e.
example (e a : ℕ) : (∃ x, !![(2 : ℤ) ^ e] *ᵥ x = Nat.factorial 2 ^ a • ![1]) ↔ e ≤ a := by
  constructor
  · rintro ⟨x, hx⟩
    have := congrFun hx 0
    simp [mulVec, dotProduct] at this
    exact (pow_dvd_pow_iff (by norm_num) (by decide)).1 ⟨x 0, this.symm⟩
  · intro le
    refine ⟨![2 ^ (a - e)], funext fun i => ?_⟩
    fin_cases i
    simp [mulVec, dotProduct, ← pow_add, le]

-- If p is a zero divisor, the lifts can exist while cancellation fails.
example : KernelLifts (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 2 ∧
    ¬ Cancels (0 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 2 := by
  constructor
  · exact fun x _ => ⟨x, by simp, by simp⟩
  · intro cancel
    obtain ⟨x, hx⟩ := cancel ![1] ⟨0, by decide⟩
    simpa using congrFun hx 0

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``cancels_iff, ``factorial_solution, ``PrimeCancellation.lifts,
      ``PrimeCancellation.source, ``sixTen_primes, ``integral_solution_bound_of_lift] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  let steps := [``cancels_iff, ``factorial_solution, ``PrimeCancellation.lifts]
  let deps := (← getConstInfo ``PrimeCancellation.source).getUsedConstantsAsSet
  for step in steps do
    unless deps.contains step do throwError "Missing step {step}"
  for name in steps ++ [``PrimeCancellation.source] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for original in [``exists_solution_of_large_prime_multiple, ``exists_factorial_power_solution,
        ``integral_solution_bound_of_lift] do
      if deps.contains original then throwError "{name} uses {original}"
