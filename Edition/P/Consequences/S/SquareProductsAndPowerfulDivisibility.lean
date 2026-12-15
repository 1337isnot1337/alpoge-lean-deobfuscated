/- Reading edition
Shows that if an integer product is a square, every prime dividing the nonzero second
factor but avoiding the first divides the second factor twice.
-/

module
public import P.Consequences.P.PolynomialSquareRunReductions

@[expose] public section

namespace ArithmeticResults.DiscriminantIdealSquareCriterion

theorem powerful_away_of_square_product : SquareProductImpliesPowerfulAway := by
  rintro c m - ⟨y, hy⟩ p hp hpPow hpc
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpy : (p : ℤ) ∣ y := hp'.dvd_of_dvd_pow (n := 2) (by
    rw [sq, ← hy]
    exact dvd_mul_of_dvd_right hpPow c)
  have hcop : IsCoprime ((p : ℤ) ^ 2) c :=
    ((Irreducible.coprime_iff_not_dvd hp'.irreducible).mpr hpc).pow_left
  exact hcop.dvd_of_dvd_mul_right (by
    rw [mul_comm, hy, ← sq]
    exact pow_dvd_pow_of_dvd hpy 2)

end ArithmeticResults.DiscriminantIdealSquareCriterion
