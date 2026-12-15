/- Reading edition
Combines square times cube representations and counting estimates for consecutive pairs,
and specializes the parameter family at 9 to bound pairs two apart.
-/

module
public import P.Arithmetic.P.PowerfulPairAndCubefullGapBounds
public import P.Consequences.A.AbcCorollariesAndEffectiveBounds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults ArithmeticCore.ExplicitTowerInstances

theorem consecutive_count_of_aux_bounds {K : ℕ → ℕ} (hK : naturalInequalityFamily K) (h₁ : PowerfulSquareCubeDecomposition)
    (h₂ : CubicCoeffPellCountBound) (h₃ : AbcCubeBaseProductBound) (h : PowerfulPairCountFromEstimates) :
    powerfulPairCountBound (powerfulPairCountConstant K) := by
  intro j x hx
  have hK' : AbcInequalityAt (1 / (5 * ((j : ℝ) + 1))) (K (5 * j + 4)) := by
    have h' := hK (5 * j + 4)
    have he : (1 : ℝ) / (((5 * j + 4 : ℕ) : ℝ) + 1) = 1 / (5 * ((j : ℝ) + 1)) := by
      push_cast
      ring
    rwa [he] at h'
  exact h h₁ h₂ h₃ j (K (5 * j + 4)) x hK' hx

theorem shift_two_bound_of_tenth_estimate {K : ℕ → ℕ} (hK : naturalInequalityFamily K)
    (h : cubefullGapTwoFromWeightedInequality) : cubefullGapTwoBound (cubefullGapTwoConstant K) := by
  have h' := hK 9
  have he : (1 : ℝ) / (((9 : ℕ) : ℝ) + 1) = 1 / 10 := by norm_num
  rw [he] at h'
  exact h (K 9) (effective_weighted_fermat_at (by norm_num) h')

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
