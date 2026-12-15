/- Reading edition
Specializes the fixed-degree sharp inequality to a double exponential function and
computes explicit constants for Szpiro, j-invariant, generalized Szpiro and secondary
bounds.
-/

import P.Arithmetic.S.SharpFixedDegreeAbcFromComponents
import P.Consequences.D.DirectCorollaryAssembly

namespace ArithmeticCore.DoubleExponentialSzpiro
open ArithmeticResults

def doubleExpBound (d n : ℕ) : ℕ := 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2)

theorem szpiro_sharp_const_double_exp : szpiroFieldSharpConst2 doubleExpBound =
    fun d m => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 := by
  funext d m
  rw [szpiroFieldSharpConst2, doubleExpBound, szpiroIndex2, add_assoc (36 * m)]

theorem secondary_bound_double_exp : faltingsFieldDiscrConstant doubleExpBound =
    fun d m => 2 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (3 * m + 9) ^ 2) + 15 := by
  funext d m
  rw [faltingsFieldDiscrConstant, doubleExpBound, heightIndexShift, add_assoc (3 * m)]

theorem sharp_inequality_at_double_exp_bound (d t : ℕ) : StatementData.SharpInequalityAt2 d (1 / ((t : ℝ) + 1)) (doubleExpBound d t) := by
  rw [doubleExpBound]
  exact FixedDegree2.importedSharpFixedDegreeProof d t

theorem sharp_field_bounds_of_double_exp_formula : ∀ C, (C = fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) →
    ImportedSzpiroFieldSharpWith C ∧ importedJInvariantHeightFieldSharpWith C ∧ importedGeneralisedSzpiroFieldSharpWith C := fun C hC => by
  rw [hC, ← szpiro_sharp_const_double_exp]
  exact ⟨(corollary_of_standalone_input _ sharp_inequality_at_double_exp_bound).1, (corollary_of_standalone_input _ sharp_inequality_at_double_exp_bound).2,
    (corollary_of_supporting_input _ sharp_inequality_at_double_exp_bound).1⟩

theorem explicit_secondary_bound :
    FieldFaltingsHeightDiscrTermBound fun d m => 2 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (3 * m + 9) ^ 2) + 15 := by
  rw [← secondary_bound_double_exp]
  exact (corollary_of_supporting_input _ sharp_inequality_at_double_exp_bound).2

end ArithmeticCore.DoubleExponentialSzpiro
