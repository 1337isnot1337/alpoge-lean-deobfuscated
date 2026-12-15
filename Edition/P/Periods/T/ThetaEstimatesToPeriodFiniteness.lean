/- Reading edition
Combines divisible theta levels with period realization and height transfer to derive
effective period lattice data and finiteness from either height hypothesis.
-/

import P.Periods.P.PeriodDataImpliesEffectiveFiniteness
import P.AdditionalResults.E.EffectivePeriodLatticeRealization
import P.Periods.E.EffectiveThetaHeightComparison
import P.Periods.C.ComputableDivisibleThetaLevels
import P.Periods.T.ThetaDiscriminantBoundConsequences

namespace PeriodLatticeRealization

open Height Module

theorem exists_divisible_theta_estimates (h : HeightFunctions.CenteredGaussianCombinations ∨ ArithmeticCore.AbelianHeights2.thetaHeightDiscriminantBound) :
    ∃ M C, UniformThetaHeightBound M C ∧ ∀ g, twiceFactorialPeriodBound g ∣ M g := by
  rcases h with ⟨e, _, h⟩ | h
  · exact ⟨_, _, theta_bounds_of_weighted_tangent h, rigidity_level_dvd_scaled_level e⟩
  choose M hM h using fun g => h g 1 one_pos
  have ne (g) : 8 * twiceFactorialPeriodBound g * M g ≠ 0 := mul_ne_zero (by unfold twiceFactorialPeriodBound; positivity) (hM g).ne'
  choose C hC using fun g => h g _ (ne g).bot_lt (dvd_mul_left _ _)
  refine ⟨_, fun g d => g + 1 + ⌈C g d⌉₊, fun g => ⟨ne g, (dvd_mul_right _ _).mul_right _, fun L _ _ z => ?_⟩,
    fun g => (dvd_mul_left _ _).mul_right _⟩
  obtain ⟨y, hy, e⟩ := z.exists_theta_constants_same_height (ne g)
  have := e ▸ (hC g _ _ z.siegelProof L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)
  have l : 0 ≤ Real.log |(NumberField.discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  nlinarith [logHeight_nonneg z.y, mul_nonneg ⌈C g (finrank ℚ L)⌉₊.cast_nonneg l, g.cast_nonneg (α := ℝ)]

theorem effective_period_data_and_finiteness (h : HeightFunctions.CenteredGaussianCombinations ∨ ArithmeticCore.AbelianHeights2.thetaHeightDiscriminantBound) : EffectivePeriodLatticeData ∧ EffectivePeriodLatticeFiniteness :=
  have ⟨_, _, h, level⟩ := exists_divisible_theta_estimates h
  have k := period_bounds_of_theta_estimates effective_period_lattice_realization effective_theta_height_transfer h level
  ⟨k, effective_finiteness_of_period_data k⟩

end PeriodLatticeRealization
