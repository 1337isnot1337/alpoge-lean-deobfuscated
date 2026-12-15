/- Reading edition
Proves that eventually the dimension of the plane curve height filtration pieces is
bounded below by a binomial mass term corrected by linear and quadratic moment deficits of
its components.
-/

module
public import P.PrimeCoordinates.P.PlaneCurveHeightBoundData
import P.PrimeCoordinates.P.ProjectiveLineChartIncidence

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem ProjectivePlaneFiltrationData.model_integral_pos (P : ProjectivePlaneFiltrationData p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.mass2 - (n + 1) * (linearMomentDeficit P.c.z P.c.R + ∑ j, ∑ a, linearMomentDeficit (P.z j a) P.c.R) -
      p * (quadraticMomentDeficit P.c.z P.c.R + ∑ j, ∑ a, quadraticMomentDeficit (P.z j a) P.c.R) +
      (∑ j, quadraticMomentDeficit (P.parallelLineFiber j) ((p + 1) * P.c.R) + ∑ a, ∑ b, quadraticMomentDeficit (P.incidentLineFiber a b) ((p + 1) * P.c.R)) ≤
    FiniteRankModel.size2 (P.E n) := by
  let z : ConePoints.ProjectiveLineIndex p → M.F := fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz : ∀ l, IsIntegerStep (z l) P.c.R := fun l => by
    cases l <;> first | exact P.c.int | exact P.int _ _
  filter_upwards [ConePoints.model_integral_pos hz] with n hn
  refine (le_of_eq_of_le ?_ hn).trans_eq (congrArg _ ((iInf_option _).trans (congrArg _ iInf_prod)))
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_))
  all_goals refine congrArg₂ quadraticMomentDeficit (congrArg (truncatedSupportFiber _ · _ _) (congrArg (extendProjectiveFamily p) ?_)) rfl
  all_goals exact funext fun t => by cases t <;> rfl
end AuxiliaryTheory.PrimeCoordinates
