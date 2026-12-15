import Notes.PowerTraces.Proof
import P.Arithmetic.T.TracePowerValuationCriterion
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.NormNum.IsSquare
import Lean

open ArithmeticCore.Pipeline.TraceDiscriminantUnit PowerTraces Module

universe u w

example : (type_of% @PowerTraces.source.{u, w}) =
    (type_of% @val_lt_one_of_trace_powers.{u, w}) := rfl

section SquareRootOfThree

variable {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] {r : L}

theorem trace_root (root : r ^ 2 = 3) : Algebra.trace ℚ L r = 0 := by
  have notSquare (b : ℚ) : b ^ 2 ≠ 3 := fun h =>
    (by norm_num : ¬ IsSquare (3 : ℚ)) ⟨b, by rw [← h, sq]⟩
  have min : minpoly ℚ r = Polynomial.X ^ 2 - Polynomial.C 3 :=
    (minpoly.eq_of_irreducible_of_monic
      (X_pow_sub_C_irreducible_of_prime Nat.prime_two notSquare) (by simp [root])
      (Polynomial.monic_X_pow_sub_C 3 two_ne_zero)).symm
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, min,
    Polynomial.nextCoeff_of_natDegree_pos (by simp)]
  simp [Polynomial.coeff_X_pow]

-- The traces of the powers of √3 are 0, 6, 0, 18, 0, 54, …
theorem trace_odd (root : r ^ 2 = 3) (k : ℕ) : Algebra.trace ℚ L (r ^ (2 * k + 1)) = 0 := by
  have : r ^ (2 * k + 1) = (3 ^ k : ℚ) • r := by
    rw [pow_succ, pow_mul, root, Algebra.smul_def]; simp only [map_pow, map_ofNat]
  rw [this, map_smul, trace_root root, smul_zero]

omit [FiniteDimensional ℚ L] in
theorem trace_even (degree : finrank ℚ L = 2) (root : r ^ 2 = 3) (k : ℕ) :
    Algebra.trace ℚ L (r ^ (2 * k)) = 2 * 3 ^ k := by
  have : r ^ (2 * k) = algebraMap ℚ L (3 ^ k) := by rw [pow_mul, root]; simp only [map_pow, map_ofNat]
  rw [this, Algebra.trace_algebraMap, degree, nsmul_eq_mul, Nat.cast_ofNat]

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

-- Every valuation with v(3) < 1 or v(2) < 1 makes all these traces small.
theorem traces_small (degree : finrank ℚ L = 2) (root : r ^ 2 = 3)
    (prime : v 3 < 1 ∨ v 2 < 1) (k : ℕ) (hk : 0 < k) :
    v (algebraMap ℚ L (Algebra.trace ℚ L (r ^ k))) < 1 := by
  have two : v 2 ≤ 1 := by
    rw [← one_add_one_eq_two]; exact v.map_add_le (map_one v).le (map_one v).le
  have three : v 3 ≤ 1 := by
    rw [← two_add_one_eq_three]; exact v.map_add_le two (map_one v).le
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [trace_even degree root]
    simp only [map_mul, map_pow, map_ofNat]
    rcases prime with h | h
    · exact (mul_le_of_le_one_left' two).trans_lt (pow_lt_one₀ zero_le h (by omega))
    · exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le three)).trans_lt h
  · simp [trace_odd root]

-- At 3 the theorem applies, because 1 and 2 are units there.
example (degree : finrank ℚ L = 2) (root : r ^ 2 = 3)
    (three : v 3 < 1) : v r < 1 := by
  refine small_of_traces (F := ℚ) v r (fun k hk hN => ?_) fun k hk _ =>
    traces_small v degree root (.inl three) k hk
  rw [degree] at hN
  interval_cases k
  · simp
  · have := v.map_one_sub_of_lt three
    rwa [show (1 : L) - 3 = -2 by norm_num, Valuation.map_neg] at this

-- At 2 the same traces are small, but √3 is a unit.
example (two : v 2 < 1) (root : r ^ 2 = 3) : v r = 1 := by
  have three : v 3 = 1 := by
    have := v.map_one_add_of_lt two
    rwa [show (1 : L) + 2 = 3 by norm_num] at this
  rw [← root, map_pow] at three
  rcases lt_trichotomy (v r) 1 with h | h | h
  · exact absurd three (pow_lt_one₀ zero_le h two_ne_zero).ne
  · exact h
  · exact absurd three (one_lt_pow₀ h two_ne_zero).ne'

end SquareRootOfThree

-- In degree N, the element 1 shows that the integer N itself has to be a unit.
example {F L Γ : Type*} [Field F] [Field L] [Algebra F L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (small : v (finrank F L : L) < 1) :
    (∀ k, v (algebraMap F L (Algebra.trace F L ((1 : L) ^ k))) < 1) ∧ v 1 = 1 := by
  refine ⟨fun k => ?_, map_one v⟩
  rw [one_pow, ← map_one (algebraMap F L), Algebra.trace_algebraMap]
  simpa using small

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``coefficients_small, ``root_small, ``exists_coefficients, ``small_of_traces,
      ``PowerTraces.source, ``traces_small, ``val_lt_one_of_trace_powers] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [
      (``exists_coefficients, [``MvPolynomial.mul_esymm_eq_sum]),
      (``small_of_traces, [``exists_coefficients, ``coefficients_small, ``root_small]),
      (``PowerTraces.source, [``small_of_traces])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
    if deps.contains ``val_lt_one_of_trace_powers then
      throwError "{name} uses the original conclusion"
