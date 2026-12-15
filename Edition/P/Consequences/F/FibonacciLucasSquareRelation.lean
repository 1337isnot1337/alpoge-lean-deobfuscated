/- Reading edition
P.M30871 · The square identity between Fibonacci and Lucas numbers

Write F = Fₙ and G = Fₙ₊₁. The private lemma proves G² − GF − F² = (−1)ⁿ by induction
(source lines 8–15). At n = 0 it is 1 − 0 − 0 = 1. In the step the pair (F, G) becomes
(G, G + F), and (G + F)² − (G + F)G − G² = −(G² − GF − F²), so only the sign changes
(line 15).

Four times the lemma is the theorem (line 18): 4G² − 4GF = (2G − F)² − F², so
(2G − F)² = 5F² + 4(−1)ⁿ. Here 2G − F is the nth Lucas number. For n = 5 it is
2 · 8 − 5 = 11, and 121 = 125 − 4. For n = 6 it is 2 · 13 − 8 = 18, and 324 = 320 + 4.

P.M79643 reads this as a sum of three integers equal to zero, two of them of size about
5F² and the third equal to ±4, and applies the integer abc inequality to it.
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
