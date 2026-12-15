/- Reading edition
Establishes paired Fibonacci divisibility identities to derive the congruence F(nk) ≡
kF(n)F(n+1)^(k−1) modulo F(n)² for positive k.
-/

module
public import P.Arithmetic.F.FibonacciPrimitivePrimeCountingFramework

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

namespace FibMultipleIndexCongruence

private lemma fib_multiple_and_succ_dvd_sub (n k : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 ∣
        (Nat.fib ((n + 1) * (k + 1)) : ℤ) - (k + 1) * Nat.fib (n + 1) * Nat.fib (n + 1 + 1) ^ k ∧
      (Nat.fib (n + 1) : ℤ) ∣
        (Nat.fib ((n + 1) * (k + 1) + 1) : ℤ) - Nat.fib (n + 1 + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨u, hu⟩, ⟨v, hvSpec⟩⟩ := ih
    have h1 : Nat.fib ((n + 1) * (k + 1 + 1)) =
        Nat.fib ((n + 1) * (k + 1)) * Nat.fib n +
          Nat.fib ((n + 1) * (k + 1) + 1) * Nat.fib (n + 1) := by
      rw [show (n + 1) * (k + 1 + 1) = (n + 1) * (k + 1) + n + 1 by ring]
      exact Nat.fib_add _ _
    have h2 : Nat.fib ((n + 1) * (k + 1 + 1) + 1) =
        Nat.fib ((n + 1) * (k + 1)) * Nat.fib (n + 1) +
          Nat.fib ((n + 1) * (k + 1) + 1) * Nat.fib (n + 1 + 1) := by
      rw [show (n + 1) * (k + 1 + 1) + 1 = (n + 1) * (k + 1) + (n + 1) + 1 by ring]
      exact Nat.fib_add _ _
    have h3 : Nat.fib (n + 1 + 1) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have e1 : (Nat.fib ((n + 1) * (k + 1 + 1)) : ℤ) =
        Nat.fib ((n + 1) * (k + 1)) * Nat.fib n +
          Nat.fib ((n + 1) * (k + 1) + 1) * Nat.fib (n + 1) := by exact_mod_cast h1
    have e2 : (Nat.fib ((n + 1) * (k + 1 + 1) + 1) : ℤ) =
        Nat.fib ((n + 1) * (k + 1)) * Nat.fib (n + 1) +
          Nat.fib ((n + 1) * (k + 1) + 1) * Nat.fib (n + 1 + 1) := by exact_mod_cast h2
    have hFibSucc : (Nat.fib (n + 1 + 1) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by exact_mod_cast h3
    push_cast at hu hvSpec ⊢
    constructor
    · refine ⟨u * Nat.fib n + v - (k + 1) * Nat.fib (n + 1 + 1) ^ k, ?_⟩
      linear_combination e1 + (Nat.fib n : ℤ) * hu + (Nat.fib (n + 1) : ℤ) * hvSpec -
        ((k : ℤ) + 1) * Nat.fib (n + 1) * Nat.fib (n + 1 + 1) ^ k * hFibSucc
    · refine ⟨(k + 1) * Nat.fib (n + 1) * Nat.fib (n + 1 + 1) ^ k + Nat.fib (n + 1) ^ 2 * u +
        v * Nat.fib (n + 1 + 1), ?_⟩
      linear_combination e2 + (Nat.fib (n + 1) : ℤ) * hu + (Nat.fib (n + 1 + 1) : ℤ) * hvSpec

end FibMultipleIndexCongruence

theorem fib_mul_modEq_fib_sq : FibMultipleIndexCongruence := by
  intro n k hk
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  cases n with
  | zero => simp
  | succ n =>
    refine (Int.modEq_iff_dvd.mpr ?_).symm
    simpa using (FibMultipleIndexCongruence.fib_multiple_and_succ_dvd_sub n k).1

end ArithmeticCore.ExplicitTowerInstances
