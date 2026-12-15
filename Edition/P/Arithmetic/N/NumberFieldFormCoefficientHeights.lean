/- Reading edition
Expands the binary form associated with a polynomial over number field integers and shows
that its coefficients inherit the original logarithmic house bound.
-/

module

public import P.Arithmetic.N.NumberFieldPolynomialRadicalStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial NumberField

namespace NumberFieldFormCoeffHeightBound

variable {F : Type} [Field F]

def to_exp_poly (n i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (n - i + 1)

theorem form_eq_sum_monomials (g : (𝓞 F)[X]) :
    augmentedHomogenization2 g = ∑ i ∈ Finset.range (g.natDegree + 1),
      MvPolynomial.monomial (to_exp_poly g.natDegree i) (g.coeff i) := by
  unfold augmentedHomogenization2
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

theorem coeff_augmentedHomogenization_eq_zero_or (g : (𝓞 F)[X]) (c : Fin 2 →₀ ℕ) :
    (augmentedHomogenization2 g).coeff c = 0 ∨ (augmentedHomogenization2 g).coeff c = g.coeff (c 0) := by
  rw [form_eq_sum_monomials, MvPolynomial.coeff_sum]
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

theorem logHouse_zero4 [NumberField F] : ArithmeticCore.HeightElimination.logHouse (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [ArithmeticCore.HeightElimination.logHouse, h]

end NumberFieldFormCoeffHeightBound

open NumberFieldFormCoeffHeightBound in
theorem form_coeff_log_house_le : NumberFieldFormCoeffHeightBound := by
  intro F _ _ g B hB c
  have h0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hB 0)
  rcases coeff_augmentedHomogenization_eq_zero_or g c with h | h <;> rw [h]
  · rw [logHouse_zero4]
    exact h0
  · exact hB _

end ArithmeticCore.PolynomialValues2
