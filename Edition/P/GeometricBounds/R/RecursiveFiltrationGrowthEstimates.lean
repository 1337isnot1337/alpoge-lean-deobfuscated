/- Reading edition
Proves monotonicity and elementary lower bounds for iterated growth, including estimates
for factorials and the genus-dependent constant used in recursive filtrations.
-/

import P.GeometricBounds.E.EffectiveFiltrationPolynomialSystems

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.RecursiveFiltrationConstruction.FiltrationGrowth
open ArithmeticCore.MilnorWood2.Genus2

theorem add_two_sq_le_ex (s : ℕ) : (s + 2) ^ 2 ≤ ex s :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem eight_mul_le_ex (s : ℕ) : 8 * s ≤ ex s := by
  have h : 8 * s ≤ (s + 2) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((s : ℤ) - 2)]
  exact le_trans h (add_two_sq_le_ex s)

theorem two_mul_add_one_le_ex (s : ℕ) : 2 * s + 1 ≤ ex s := by
  have := add_two_sq_le_ex s
  nlinarith

theorem lt_ex (s : ℕ) : s < ex s := by
  have := two_mul_add_one_le_ex s
  omega

theorem sq_le_ex5 (s : ℕ) : s ^ 2 ≤ ex s :=
  le_trans (Nat.pow_le_pow_left (by omega) 2) (add_two_sq_le_ex s)

theorem two_pow_le_ex (s : ℕ) : 2 ^ s ≤ ex s :=
  le_trans (Nat.pow_le_pow_left (by omega) s) (Nat.pow_le_pow_right (by omega) (by omega))

theorem factorial_le_ex (s : ℕ) : s.factorial ≤ ex s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [ex]
  · exact le_trans (Nat.factorial_le_pow s)
      (le_trans (Nat.pow_le_pow_left (by omega) s) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem ex_monotone5 : Monotone ex := fun a b h =>
  le_trans (Nat.pow_le_pow_left (by omega) (a + 2)) (Nat.pow_le_pow_right (by omega) (by omega))

theorem iterate_ex_monotone (n : ℕ) : Monotone ex^[n] := ex_monotone5.iterate n

theorem count_add_le_iterate_ex (n s : ℕ) : n + s ≤ ex^[n] s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have := ih (ex s)
    have := lt_ex s
    omega

theorem iterate_ex_mono_in_count {m n : ℕ} (h : m ≤ n) (s : ℕ) : ex^[m] s ≤ ex^[n] s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact iterate_ex_monotone m (le_trans (Nat.le_add_left s k) (count_add_le_iterate_ex k s))

theorem genus_sq_le_second_iterate (g : ℕ) : (4 * g + 2) ^ 2 ≤ ex^[2] g := by
  have h1 : 4 * g + 2 ≤ ex g := by
    have := add_two_sq_le_ex g
    nlinarith
  calc (4 * g + 2) ^ 2 ≤ ex g ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ ex (ex g) := sq_le_ex5 _
    _ = ex^[2] g := rfl

theorem small_le_fourth_iterate (g : ℕ) : small g ≤ ex^[4] g := by
  have h2 := genus_sq_le_second_iterate g
  have h4 : (4 * g + 2) ^ 4 ≤ ex^[3] g := by
    calc (4 * g + 2) ^ 4 = ((4 * g + 2) ^ 2) ^ 2 := by ring
      _ ≤ (ex^[2] g) ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ ex (ex^[2] g) := sq_le_ex5 _
      _ = ex^[3] g := (Function.iterate_succ_apply' ex 2 g).symm
  calc small g = ((4 * g + 2) ^ 4).factorial := rfl
    _ ≤ (ex^[3] g).factorial := Nat.factorial_le h4
    _ ≤ ex (ex^[3] g) := factorial_le_ex _
    _ = ex^[4] g := (Function.iterate_succ_apply' ex 3 g).symm

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.RecursiveFiltrationConstruction.FiltrationGrowth
