/- Reading edition
Proves the radical bound for polynomials of degree at most one using a nonpositive height
exponent and the lower bound one for the radical.
-/

module
public import P.Arithmetic.R.RadicalBoundReductionStatements

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2

namespace LowDegreeRadicalBound

theorem one_le_naturalRadical3 (m : ℕ) : (1 : ℝ) ≤ (StatementData.abcRadical m : ℝ) := by
  have h : 0 < StatementData.abcRadical m := Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
  exact_mod_cast h

theorem one_le_max_abs_of_ne_zero {a b : ℤ} (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have h : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
  have h' : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast h
  exact le_max_of_le_right h'

theorem height_exponent_nonpos {d : ℕ} (hd : d ≤ 1) (n : ℕ) : (d : ℝ) - 1 - 1 / ((n : ℝ) + 1) ≤ 0 := by
  have h1 : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  have h2 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

end LowDegreeRadicalBound

open LowDegreeRadicalBound in
theorem low_degree_radical_bound : LowDegreeRadicalBound := by
  intro f hd n a b hNonzero
  have hb : b ≠ 0 := (mul_ne_zero_iff.mp hNonzero).1
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_max_abs_of_ne_zero hb) (height_exponent_nonpos hd n)
    _ ≤ _ := one_le_naturalRadical3 _

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
