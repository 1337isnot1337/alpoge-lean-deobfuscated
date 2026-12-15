/- Reading edition
Expands the binary form associated with an integer polynomial and transfers logarithmic
coefficient bounds to its coefficients in the ring of integers of ℚ.
-/

module

public import P.Arithmetic.R.RationalBinaryFormReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial NumberField

namespace RationalFormCoeffHeightBound

def to_exp_poly (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i + 1)

theorem int_form_eq_sum_monomials (g : ℤ[X]) :
    yHomogenization g = ∑ i ∈ Finset.range (g.natDegree + 1),
      MvPolynomial.monomial (to_exp_poly g.natDegree i) ((g.coeff i : ℤ) : 𝓞 ℚ) := by
  unfold yHomogenization
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mul_one]
  congr 1
  · congr 1
    ext j
    fin_cases j
    · simp [to_exp_poly]
    · simp [to_exp_poly]
      omega
  · exact mul_one _

theorem coeff_yHomogenization_eq_zero_or (g : ℤ[X]) (c : Fin 2 →₀ ℕ) :
    (yHomogenization g).coeff c = ((0 : ℤ) : 𝓞 ℚ) ∨ (yHomogenization g).coeff c = ((g.coeff (c 0) : ℤ) : 𝓞 ℚ) := by
  rw [int_form_eq_sum_monomials, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single (c 0)]
  · by_cases h : to_exp_poly g.natDegree (c 0) = c
    · simp [h]
    · simp [h]
  · intro b _ hb
    split_ifs with h
    · exfalso
      apply hb
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simpa [to_exp_poly] using this
    · rfl
  · intro h
    have : g.natDegree < c 0 := by simpa using h
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt this]

theorem logHouse_intCast (z : ℤ) : ArithmeticCore.HeightElimination.logHouse ((z : 𝓞 ℚ)) = Real.log (max 1 |(z : ℝ)|) := by
  unfold ArithmeticCore.HeightElimination.logHouse
  have : (((z : 𝓞 ℚ)) : ℚ) = (z : ℚ) := rfl
  rw [this, house_intCast, Int.cast_abs]

end RationalFormCoeffHeightBound

open RationalFormCoeffHeightBound in
theorem int_form_coeff_log_house_le : RationalFormCoeffHeightBound := by
  intro g B hB c
  have h0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hB 0)
  rcases coeff_yHomogenization_eq_zero_or g c with h | h <;> rw [h, logHouse_intCast]
  · simpa using h0
  · exact hB _

end ArithmeticCore.PolynomialValues2
