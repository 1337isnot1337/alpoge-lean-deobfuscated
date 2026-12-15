/- Reading edition
Proves the logarithmic Wronskian valuation bound by combining algebraic inputs, a shift
derivation, common data and a patched state built from a two-coordinate family.
-/

import P.GeometricBounds.I.ImportedLogFormsProof
import P.GeometricBounds.W.WeightedSectionMassEstimate
import P.GeometricBounds.S.SectionGrowthContinuity
import P.GeometricBounds.C.ChartValueGrowthRegularity
import P.GeometricBounds.A.AnalyticChartAssembly

namespace ArithmeticCore.MilnorWood2
open ArithmeticModel CombinedExplicitBoundsForm

theorem log_wronskian_valuation_bound : LogWronskianValuationBound :=
  have h := cone_reduction_inputs
  have baseStep := bounded_derivation_facts2
  have common := common_chart_domain_reduction additionLawsExistIff
  have combined := finite_cover_and_regular_evaluations h.exists_local_sheets_of_covering localized_chart_point_facts
  have proj := projection_lift_of_jacobian additionLawsExistIff common
  have result := exists_finite_adapted_chart_cover polynomial_complement_facts common closed_embedding_and_range_of_adjoin
    (coordinate_local_homeomorph_reduction (cotangent_realization_of_derivations baseStep) closed_embedding_and_range_of_adjoin) exists_finite_inverse_ball_charts exists_generic_point_extension proj
  assemble_analytic_chart_input baseStep (monomial_chart_model_of_local_data h.regularity5 baseStep (integral_model_reduction h.smoothModelMonomial) principal_localization_facts
      (monomial_chart_localization_of_fg principal_localization_facts) exists_homogeneous_chart_refinement) (compatible_section_of_derivation_facts baseStep principal_localization_facts chart_jacobian_ratio_facts) contains_special_linear
    exists_coords_with_log_volume_value (realization_from_affine_cover additionLawsExistIff h.cover localized_chart_point_facts combined (derivation_compatibility_of_cover localized_chart_point_facts combined)
      (affine_point_bounds_reduction h.bounded localized_chart_point_facts) (affine_cover_condition_reduction h.card_weightLevel_sqrt_growth h.bound32 localized_chart_point_facts))
    proj result analytic_conditions_of_atlas (chart_values_have_moderate_growth additionLawsExistIff (combined_weight_properties additionLawsExistIff) result analytic_conditions_of_atlas)
    (derive_section_growth_bound additionLawsExistIff (derive_weighted_section_estimate additionLawsExistIff l2_extension_estimate common)) (concrete_estimates additionLawsExistIff l2_extension_estimate) positivity

end ArithmeticCore.MilnorWood2
