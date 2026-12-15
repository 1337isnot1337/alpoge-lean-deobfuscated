/- Reading edition
Proves periodicity of binomial coefficients in characteristic p and reduces lower indices
divisible by powers of p using integer division of the upper index.
-/

module
public import Mathlib

@[expose] public section

namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem cast_choose_add_prime_pow (m : ℤ) {J n : ℕ} (hn : n < p ^ J) :
    ((Ring.choose (m + (p ^ J : ℕ)) n : ℤ) : K) = ((Ring.choose m n : ℤ) : K) := by
  rw [Ring.add_choose_eq n (Commute.all _ _), Int.cast_sum,
    Finset.sum_eq_single_of_mem (n, 0) (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero n))]
  · simp
  rintro ⟨a, b⟩ hab hCond
  have hab' : a + b = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
  have hb : b ≠ 0 := by rintro rfl; exact hCond (by simp_all)
  obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_pow (n := J) (Fact.out : p.Prime) hb (by omega)
  rw [Int.cast_mul, Ring.choose_natCast, hc]
  simp

theorem cast_choose_add_prime_pow_mul (m : ℤ) {J n : ℕ} (hn : n < p ^ J) (k : ℕ) :
    ((Ring.choose (m + (p ^ J * k : ℕ)) n : ℤ) : K) = ((Ring.choose m n : ℤ) : K) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Nat.cast_add, ← add_assoc, cast_choose_add_prime_pow K p _ hn, ih]

theorem cast_nat_choose_prime_pow_mul (m j i : ℕ) :
    ((m.choose (p ^ j * i) : ℕ) : K) = ((m / p ^ j).choose i : ℕ) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [(CharP.natCast_eq_natCast K p).2 Choose.choose_modEq_choose_mod_mul_choose_div_nat,
      pow_succ', mul_assoc, Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos, ih, Nat.div_div_eq_div_mul]

theorem cast_int_choose_prime_pow_mul (m : ℤ) (j i : ℕ) :
    ((Ring.choose m (p ^ j * i) : ℤ) : K) = ((Ring.choose (m / (p ^ j : ℕ)) i : ℤ) : K) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hi : i < p ^ i := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hn : p ^ j * i < p ^ (j + i) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left hi (pow_pos hp j)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -m ≤ k := ⟨(-m).toNat, Int.self_le_toNat _⟩
  rw [← cast_choose_add_prime_pow_mul K p m hn k, ← cast_choose_add_prime_pow_mul K p (m / (p ^ j : ℕ)) hi k]
  have hQuotAdd : m / ((p ^ j : ℕ) : ℤ) + ((p ^ i * k : ℕ) : ℤ)
      = (m + ((p ^ (j + i) * k : ℕ) : ℤ)) / ((p ^ j : ℕ) : ℤ) := by
    rw [pow_add, mul_assoc, Nat.cast_mul (p ^ j),
      Int.add_mul_ediv_left _ _ (by exact_mod_cast (pow_pos hp j).ne')]
  have h0 : 0 ≤ m + ((p ^ (j + i) * k : ℕ) : ℤ) := by
    have : k ≤ p ^ (j + i) * k := Nat.le_mul_of_pos_left k (pow_pos hp _)
    omega
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hQuotAdd, hN, ← Int.natCast_div, Ring.choose_natCast, Ring.choose_natCast]
  simpa using cast_nat_choose_prime_pow_mul K p N j i

end AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
