/- Reading edition
Defines the assertion that the Möbius density for a separable integer polynomial is
positive exactly when no prime kth power divides every value, for k ≥ 2.
-/

module
public import P.Arithmetic.P.PowerFreeValuesAndRadicalBounds

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial

def PowerFreeDensityPositivity : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < powerFreeDensitySeries f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m)

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
