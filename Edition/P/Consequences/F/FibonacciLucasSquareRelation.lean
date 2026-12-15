/- Reading edition
Derives the identity (2Fₙ₊1 − Fₙ)² = 5Fₙ² + 4(−1)ⁿ from a quadratic relation between
consecutive Fibonacci numbers.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

private theorem fib_succ_sq_sub_mul_sub_sq (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - Nat.fib (n + 1) * Nat.fib n - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

theorem fibonacci_lucas_square_identity : FibonacciLucasSquareIdentity := fun n => by
  linear_combination 4 * fib_succ_sq_sub_mul_sub_sq n

end ArithmeticResults
