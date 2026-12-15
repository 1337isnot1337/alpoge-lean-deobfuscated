/- Reading edition
Uses nonnegativity of the logarithmic radical and logarithmic absolute discriminant to
deduce a lower bound on height excess and a strict upper bound on the error term.
-/

import P.Arithmetic.R.RecursiveTangentDescentHeightBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht logarithmicRadical2)

private theorem log_abs_discriminant_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem radical_discriminant_estimate : ExcessOfHeightInequalityFailure := by
  intro F _ _ n x₀ Y hYNonneg hWitness
  have hS : 0 ≤ logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F :=
    add_nonneg (logarithmic_radical_nonneg x₀) (div_nonneg (log_abs_discriminant_nonneg F) (Nat.cast_nonneg _))
  have hP : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    positivity
  refine ⟨?_, by linarith⟩
  have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
  have h1 : (n + 2) / (n + 1) * (logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) ≤ ht x₀ := by
    rw [← e]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
  unfold symmetricTowerExcess logRootDiscriminant
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ht x₀]

end ArithmeticCore.FixedDegree2
