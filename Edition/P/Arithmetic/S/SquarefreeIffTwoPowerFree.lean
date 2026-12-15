/- Reading edition
Proves that an integer is squarefree exactly when it is nonzero and no prime square
divides it.
-/

module
public import P.Arithmetic.P.PolynomialValueReductionStatements

@[expose] public section

namespace ArithmeticCore.PolynomialValues2

theorem squarefree_iff_two_power_free : SquarefreeIffTwoPowerFree := by
  intro n
  unfold isPowerFree
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
  have key : ∀ p : ℕ, ((p : ℤ) ^ 2 ∣ n ↔ p * p ∣ n.natAbs) := fun p => by
    rw [sq, ← Int.natCast_mul, Int.natCast_dvd]
  constructor
  · intro h
    refine ⟨?_, fun p hp hdvd => h p hp ((key p).1 hdvd)⟩
    rintro rfl
    exact h 2 Nat.prime_two (by simp)
  · rintro ⟨-, h⟩ p hp hdvd
    exact h p hp ((key p).2 hdvd)

end ArithmeticCore.PolynomialValues2
