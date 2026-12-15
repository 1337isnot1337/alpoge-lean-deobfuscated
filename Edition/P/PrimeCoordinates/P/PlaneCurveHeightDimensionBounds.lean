/- Reading edition
Shows plane curve height data yield integer step bounds for its pieces and signed sum, a
recursive dimension bound, and an eventual dimension estimate involving mass and linear
and quadratic moment deficits.
-/

module

public import P.PrimeCoordinates.P.PlaneCurveHeightBoundData
import P.PrimeCoordinates.G.GradedChainDimensionTelescoping

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ}
  [Fact p.Prime] [Algebra (ZMod p) K]

theorem ProjectivePlaneFiltrationData.integerStep_H (P : ProjectivePlaneFiltrationData p M) (j : OnePoint (ZMod p)) :
    IsIntegerStep (P.H j) ((p + 1) * P.c.R) :=
  Filtration11.integerStep_H P j
theorem ProjectivePlaneFiltrationData.signed_coordinate_sum_integer_step (P : ProjectivePlaneFiltrationData p M) : IsIntegerStep P.weightedBoxSum ((p ^ 2 + 3 * p + 1) * P.c.R) := by
  rw [show (p ^ 2 + 3 * p + 1) * P.c.R = (p + 1) * ((p + 1) * P.c.R) + p * P.c.R by ring]
  exact (Filtration11.supportFiltration_eval_boundedBy P).box (P.c.boundedBy_dual.smul p)
theorem ProjectivePlaneFiltrationData.dim_succ_le_dim_add_step_sum (P : ProjectivePlaneFiltrationData p M) (n : ℕ) : FiniteRankModel.size2 (P.E (n + 1)) ≤ FiniteRankModel.size2 (P.E n) +
    ∑ i ∈ Finset.range (n + 2), FiniteRankModel.size2 (P.weightedBoxSum.step ((p ^ 2 + p + 1) * P.c.R - i)) :=
  (Filtration11.plane_dim_le_terminal_add_sum P (n + 1)).trans (add_le_add (Filtration11.terminal_dim_le_prev_plane_dim P) le_rfl)
theorem ProjectivePlaneFiltrationData.model_integral_le_pow (P : ProjectivePlaneFiltrationData p M) : ∀ᶠ n : ℕ in atTop, FiniteRankModel.size2 (P.E n) ≤
    ((n + 2).choose 2 : ℕ) * M.mass2 - (n + 1) * linearMomentDeficit P.weightedBoxSum ((p ^ 2 + p + 1) * P.c.R) +
      quadraticMomentDeficit P.weightedBoxSum ((p ^ 2 + p + 1) * P.c.R) := by
  refine eventually_atTop.2 ⟨_, fun n hn => le_trans ?_
    (LocalModels.Filtration11.triangular_sum_dim_le_moment_deficits P.signed_coordinate_sum_integer_step (s := 2 * p * P.c.R) ?_ hn)⟩
  · clear hn
    induction n with
    | zero => simpa [Filtration11.degree_zero_terminal_eq_bot, FiniteRankModel.dim_bot] using Filtration11.plane_dim_le_terminal_add_sum P 0
    | succ n ih =>
      rw [Finset.sum_range_succ _ (n + 1)]
      exact (P.dim_succ_le_dim_add_step_sum n).trans (add_le_add ih le_rfl)
  · push_cast
    ring
end AuxiliaryTheory.PrimeCoordinates
