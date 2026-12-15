/- Reading edition
Bounds the logarithm of the absolute discriminant by the degree times the logarithm of its
radical plus the squared degree times the logarithm of the degree.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.D.DifferentNormValuationBound
public import P.Consequences.L.LogarithmicRadicalFactorialBound

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open NumberField Module Real

theorem log_discr_le_radical_and_degree : discriminantRadicalBound := by
  intro F _ _
  have hN : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero F)
  have key := log_le_radical_of_valuation_bounds hN fun l hl => by
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact padic_val_norm_different_le hl
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  exact key

end ArithmeticResults.DegreeTheory
