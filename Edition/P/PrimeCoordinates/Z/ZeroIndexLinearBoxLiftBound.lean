/- Reading edition
Establishes the linear box lift bound at index zero with constant cost one for every
prescribed inverse logarithmic error exponent.
-/

import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions
import P.PrimeCoordinates.T.TowerBudgetsAndStabilizerApproximation
import P.PrimeCoordinates.L.LevelStepIterationAndErrorBudgets
import P.Arithmetic.S.ScaleFilterAndPowerEstimates
import P.PrimeCoordinates.L.LevelStepBoxLawLifting
import P.PrimeCoordinates.G.GradedApproximationInduction

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scale3.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
set_option linter.unusedSectionVars false in
theorem _root_.ArithmeticCore.Scale3.graded_approximation_zero (C₁ : ℝ) (a : ℕ) :
    ArithmeticCore.Scale3.HasLinearBoxLiftBound d n C₀ C₁ 0 a 0 := by
  filter_upwards [ArithmeticCore.Scale3.eventually_invPowers_pos_antitone,
    ArithmeticCore.Scale3.eventually_le_log 0 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.zero_of_estimates hA).mono (by linarith) (by simp),
      ForMostGoodPrimes.of_forall2 (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.generator_zero_level E hE.1, TowerTransport.pushforward_zero]
  exact ((reduce_firstMoment_and_norm p.1 0).2.trans normOf_zero).trans_le (pos a).le
end AuxiliaryTheory.PrimeCoordinates
