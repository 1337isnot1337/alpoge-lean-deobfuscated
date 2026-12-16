/- Reading edition
Combines growth estimates and valuation arguments to establish the height transfer
conditions and computability of the jump of the chosen growth function.
-/

import P.Arithmetic.H.HeightInequalitiesHoldAbove
import P.Arithmetic.H.HeightTransferFromAffineCharts
import P.Arithmetic.D.DivisorialValuationCriterion
import P.Arithmetic.A.AsymptoticHeightInequalities
import P.GeometricBounds.W.WeightedFormAndSystemBoundAssembly
import P.AbelianHeights.V.ValuationOverringsOfNormalDomains
import P.AbelianHeights.S.SmoothLocalAlgebrasNormal

namespace ArithmeticCore.HeightTransfer2

open V.Vojta MilnorWood2 MilnorWood2.Cone AbelianHeights2.Neron2.formIntegralFromValuationRings

theorem is_growth_function_const : Good const := by
  have eq : const = jump2^[14] V.Main7.strongAckermannBound := by
    rw [const, V.Main7.strongAckermannBound, ← Function.iterate_add_apply]
  rw [eq]
  exact ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds.combined_computable_growth_bound.1.jump_iterate_step_bounded 14

theorem valuation_separation_of_growth {G : ℕ → ℕ} (h₀ : Good G) : DivisorialLogDetSeparation :=
  have t := CombinedExplicitBoundsForm.assemble_quantitative_inputs (h₀.jump_iterate_step_bounded 3) fun _ h => size_holds_of_iterated_lift _ _ ⟨h₀, h⟩
  divisorial_valuation_criterion (fun B => SmoothLocalNormal.isIntegrallyClosed_of_smooth_local ℚ B) exists_valuation_overring_not_mem
    (Cone.cone_height_reduction_steps.divisors Cone.cone_height_reduction_steps.present
      (CombinedExplicitBoundsForm.log_jacobian_and_span_steps.divisorData t.firstInput3 t.extension6 t.derivativeInput)
      (CombinedExplicitBoundsForm.log_jacobian_and_span_steps.dualExtension t.extension6 t.dual t.ext))

theorem height_transfer_from_companion : CombinedBoundsToCommonSectionMultiplier :=
  have hCompanion := analytic_charts_from_atlas_weights second_effective_companion (principal_weight_comparison_facts second_effective_companion) (atlas_weights_from_jacobian_hypotheses second_effective_companion)
  height_transfer_of_chart_data second_effective_companion (atlas_from_local_monomial_model second_effective_companion (local_model_of_jacobian_hypotheses second_effective_companion)) (two_point_charts_of_jacobian_facts second_effective_companion) monomial_volume_frame_holds
    (principal_weight_comparison_facts second_effective_companion) hCompanion (adjoint_from_jacobian_hypotheses second_effective_companion) (valuation_bound_from_analytic_charts second_effective_companion hCompanion) (valuation_separation_of_growth is_growth_function_const)

theorem jump_const_computable_and_bounds : ExplicitAsymptoticHeightBounds :=
  have lift : ∀ {G}, Good G → Lift G (jump2 G) := fun h => ⟨h, h.iterate_le_of_le_ninety_nine (i := 1) (by norm_num)⟩
  ⟨computable_amplify_growth _ explicit_inequalities_hold.1, asymptotic_exceptional_height_inequality height_transfer_from_companion (lift is_growth_function_const) explicit_inequalities_hold.2.1,
    asymptotic_global_height_inequality height_transfer_from_companion (lift is_growth_function_const) explicit_inequalities_hold.2.2⟩

end ArithmeticCore.HeightTransfer2
