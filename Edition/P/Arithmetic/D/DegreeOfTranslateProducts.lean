/- Reading edition
Proves that the degree of a finite product of integer translates equals the number of
shifts times the original polynomial degree.
-/

module
public import P.Arithmetic.S.SeparatedTranslateProductConditions

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

namespace TranslateProductDegree

theorem natDegree_comp_X_add_C (f : ℤ[X]) (s : ℤ) : (f.comp (X + C s)).natDegree = f.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem comp_X_add_C_ne_zero {f : ℤ[X]} (hf : f ≠ 0) (s : ℤ) : f.comp (X + C s) ≠ 0 := by
  intro h
  have hl := leadingCoeff_comp (p := f) (q := X + C s) (by rw [natDegree_X_add_C]; exact one_ne_zero)
  rw [h, leadingCoeff_zero, leadingCoeff_X_add_C, one_pow, mul_one] at hl
  exact hf (leadingCoeff_eq_zero.mp hl.symm)

end TranslateProductDegree

open TranslateProductDegree in
theorem translate_product_degree : TranslateProductDegree := by
  intro f S
  unfold shiftedProduct
  by_cases hf : f = 0
  · subst hf
    simp only [zero_comp, Finset.prod_const, natDegree_zero, mul_zero]
    exact Nat.le_zero.mp ((natDegree_pow_le).trans (by simp))
  · rw [natDegree_prod _ _ (fun s _ => comp_X_add_C_ne_zero hf s)]
    simp only [natDegree_comp_X_add_C, Finset.sum_const, smul_eq_mul]

end ArithmeticCore.PolynomialValues2
