/- Reading edition
Combines computability results and auxiliary height hypotheses to derive constant and
identity bound statements, assembling them into the main consequence package.
-/

import P.Periods.C.ConsequencesOfEightfoldThetaHeights
import P.Periods.E.EffectiveProjectivePresentationFromTorsion
import P.Periods.A.AbelianVarietyIsomorphismFromCharts

namespace PeriodLatticeRealization

theorem EffectiveEightfoldThetaHeight.bound_of_computable {β : ℕ → ℕ} (h : EffectiveEightfoldThetaHeight β) (hβ : Computable β) : EffectiveProjectivePresentationBound β :=
  effective_projective_presentation_bound hβ exists_period_data_and_finite_fixers galois_descent_of_period_matrices (padded_refines_of_polarization exists_period_data_and_finite_fixers (h.period_descent_of_effective_height hβ))
    (transfer_effective_cover_theta_bound hβ (h.auxiliary_bound_of_effective_height hβ))

theorem constant_bound_of_hypothesis (h : HeightFunctions.CenteredGaussianCombinations ∨ ArithmeticCore.AbelianHeights2.thetaHeightDiscriminantBound) (b : ℕ) : EffectiveProjectivePresentationBound fun _ => b :=
  have ⟨_, _, h, level⟩ := exists_divisible_theta_estimates h
  (eightfold_height_of_divisible_levels h level b).bound_of_computable (.const b)

theorem bound_consequences : ProjectivePresentationCriteria :=
  ⟨fun h => constant_bound_of_hypothesis (.inl h), fun h => (eightfold_height_of_effective_tangent h).bound_of_computable .id,
    fun _ _ _ _ c c' _ h => isomorphic_of_same_chart_points c c' h⟩

end PeriodLatticeRealization
