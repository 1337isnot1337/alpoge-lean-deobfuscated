/- Reading edition
Combines effective eightfold theta height bounds with Galois descent and auxiliary
estimates to derive consequences under ordinary and effective height hypotheses.
-/

import P.Periods.C.CyclotomicCompatibilityOfPeriodForms
import P.Periods.T.TraceDualityAndPolarizationTransfer
import P.Periods.C.CyclotomicAndPeriodGaloisActions
import P.Periods.E.EffectivePolarizedPeriodComparison
import P.Periods.T.TwistedFormActionsAndTraceRigidity
import P.Periods.T.TorsionRepresentationsAndFiniteness
import P.Periods.P.PeriodMatricesAndGaloisHomomorphisms
import P.Periods.E.EffectiveEightfoldAndCoverHeights
import P.Periods.F.FiniteEncodingOfPolarizedPeriods
import P.Periods.C.ComputableGaloisRepresentationBounds
import P.Periods.C.ComputableEquivariantPolarizationBound
import P.Periods.T.ThetaEstimatesToPeriodFiniteness

namespace PeriodLatticeRealization

variable {β : ℕ → ℕ}

theorem EffectiveEightfoldThetaHeight.period_descent_of_effective_height (h : EffectiveEightfoldThetaHeight β) (hβ : Computable β) : EffectiveEquivariantPolarization β :=
  assemble_representation_bound hβ galois_descent_of_period_matrices polarized_period_galois_compat (transfer_computable_period_bounds hβ h) (reduction_via_congruence_rigidity exists_computable_polarization_bound)

theorem EffectiveEightfoldThetaHeight.auxiliary_bound_of_effective_height (h : EffectiveEightfoldThetaHeight β) (hβ : Computable β) : EffectiveCoverThetaHeight β :=
  cover_height_of_computable_beta hβ effective_polarized_period_comparison effective_theta_height_transfer h

theorem EffectiveEightfoldThetaHeight.combined_bounds_of_effective_height (h : EffectiveEightfoldThetaHeight β) (hβ : Computable β) : EffectiveGoodReductionFiniteness β :=
  assemble_computable_finiteness_bound hβ exists_period_data_and_finite_fixers galois_descent_of_period_matrices (h.period_descent_of_effective_height hβ) (counting_bound_of_height_bound hβ (h.auxiliary_bound_of_effective_height hβ))
    computable_galois_rep_count_bound

theorem fixed_bounds_of_height_alternatives (h : HeightFunctions.CenteredGaussianCombinations ∨ ArithmeticCore.AbelianHeights2.thetaHeightDiscriminantBound) : ComputableFinitenessByDimension :=
  have ⟨_, _, h, level⟩ := exists_divisible_theta_estimates h
  dimension_finiteness_of_const_bounds fun b => (eightfold_height_of_divisible_levels h level b).combined_bounds_of_effective_height (.const b)

theorem uniform_bounds_of_effective_tangent (h : HeightFunctions.IsEffective) : UniformComputableFiniteness :=
  uniform_finiteness_of_id_bound ((eightfold_height_of_effective_tangent h).combined_bounds_of_effective_height .id)

end PeriodLatticeRealization
