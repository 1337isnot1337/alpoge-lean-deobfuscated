/- Reading edition
Uses a reciprocal approximation to a positive tolerance and a common coefficient height
bound to derive a polynomial radical lower bound, treating low degrees separately.
-/

module
public import P.Arithmetic.P.PolynomialValueReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

namespace RadicalHeightBoundReduction

theorem one_le_max_abs_of_ne_zero {a b : ℤ} (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  exact hb1.trans (le_max_right _ _)

theorem exists_reciprocal_succ_le {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, 1 / ((t : ℝ) + 1) ≤ ε ∧ 1 / ((t : ℝ) + 1) ≤ 1 := by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨t, ht.le, ?_⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]

theorem one_le_naturalRadical (m : ℕ) : (1 : ℝ) ≤ (StatementData.abcRadical m : ℝ) := by
  have h : 0 < StatementData.abcRadical m := by
    unfold StatementData.abcRadical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

theorem log_coeff_le_sum_log_coeffs (f : ℤ[X]) (i : ℕ) :
    Real.log (max 1 |(f.coeff i : ℝ)|) ≤
      ∑ j ∈ Finset.range (f.natDegree + 1), Real.log (max 1 |(f.coeff j : ℝ)|) := by
  have hnn : ∀ j ∈ Finset.range (f.natDegree + 1), 0 ≤ Real.log (max 1 |(f.coeff j : ℝ)|) :=
    fun j _ => Real.log_nonneg (le_max_left _ _)
  by_cases hi : i ≤ f.natDegree
  · exact Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
    simpa using Finset.sum_nonneg hnn

end RadicalHeightBoundReduction

open RadicalHeightBoundReduction in
theorem radical_height_bound_of_exp_bound : ∀ (hEstimates5 : LogToMultiplicativeRadicalBound), RadicalHeightBoundReduction := by
  intro hR hI f hsep ε hε
  by_cases hn : f.natDegree < 2
  · refine ⟨1, one_pos, fun a b _ hNonzero => ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul hNonzero
    have hn1 : (f.natDegree : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn
    rw [one_mul]
    exact (Real.rpow_le_one_of_one_le_of_nonpos (one_le_max_abs_of_ne_zero hb) (by linarith)).trans (one_le_naturalRadical _)
  · have hn2 : 2 ≤ f.natDegree := not_lt.mp hn
    obtain ⟨t, htEps, htLower⟩ := exists_reciprocal_succ_le hε
    obtain ⟨A, hA, hSAux⟩ := hI f.natDegree t hn2
    set δ : ℝ := 1 / ((t : ℝ) + 1)
    set B : ℝ := ∑ j ∈ Finset.range (f.natDegree + 1), Real.log (max 1 |(f.coeff j : ℝ)|)
    refine ⟨Real.exp (-(((f.natDegree : ℝ) - 1 - δ) * A * (1 + B))), Real.exp_pos _, fun a b hab hNonzero => ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul hNonzero
    have key := hR f.natDegree δ A hn2 htLower hA hSAux f rfl hsep B (log_coeff_le_sum_log_coeffs f) a b hab hNonzero
    refine le_trans ?_ key
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (one_le_max_abs_of_ne_zero hb) (by linarith)) (Real.exp_pos _).le

end ArithmeticCore.PolynomialValues2
