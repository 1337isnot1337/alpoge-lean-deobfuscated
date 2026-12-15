/- Reading edition
Shows the height of a rational number inside any number field equals the log of its
multiplicative height, and uses this to compare bounded numerators and denominators with
height bounds.
-/

module
public import P.Consequences.P.PolynomialHeightAndGapEstimateInputs

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open StatementData

private theorem ht_ratCast_eq_log_mulHeight (F : Type) [Field F] [NumberField F] (q : ℚ) :
    ht (q : F) = Real.log (Height.mulHeight₁ q) := by
  rw [← eq_ratCast (algebraMap ℚ F) q, height_algebraMap_eq, ht, Module.finrank_self, Nat.cast_one,
    div_one, Height.logHeight₁_eq_log_mulHeight₁]

theorem rat_height_numden_comparison : RationalCastHeightComparison := by
  intro F _ _ q g
  have hpos : 0 < Height.mulHeight₁ q := zero_lt_one.trans_le (Height.one_le_mulHeight₁ q)
  rw [ht_ratCast_eq_log_mulHeight]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (Real.log_le_log hpos (RatHeightBound.iff_mul_height_le.mp h)).trans
      (Real.log_le_self (Nat.cast_nonneg g))
  · rw [RatHeightBound.iff_mul_height_le, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_le_iff_le_exp hpos] at h
    refine h.trans ?_
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) g

end ArithmeticResults.HomogeneousMap
