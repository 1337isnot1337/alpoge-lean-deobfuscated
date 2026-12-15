/- Reading edition
Records that every coefficient of the zero multivariate polynomial vanishes and that equal
polynomials have equal coefficients at any exponent.
-/

module
public import Mathlib

@[expose] public section

namespace WittAuxiliary
variable {σ R : Type*} [CommSemiring R]

theorem coeff_zero_poly (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl

theorem coeff_congr (a : σ →₀ ℕ) {P Q : MvPolynomial σ R} (h : P = Q) : P.coeff a = Q.coeff a := by rw [h]

end WittAuxiliary
