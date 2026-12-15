/- Reading edition
Combines previously established theta realization, nonvanishing, transcendence and local
divisibility results to derive regular-model finite height and height independence
statements, under remaining analytic and log-norm hypotheses.
-/

import P.AbelianHeights.F.FaltingsHeightBoundAssemblyPart3
import P.AbelianHeights.T.ThetaHeightBoundAssembly
import P.AbelianHeights.T.ThetaRealizationAnalyticCompatibility
import P.AbelianHeights.S.ScaledTopFormBaseChange
import P.AbelianHeights.E.EventualThetaLevelInputsPart2
import P.AbelianHeights.T.ThetaImageZariskiClosure
import P.AbelianHeights.F.FinalAssemblyStatements
import P.AbelianHeights.R.RegularThetaModelMainAssembly
import P.AbelianHeights.T.ThetaModelHeightBoundAssembly
import P.AbelianHeights.T.ThetaEmbeddingMainAssemblies
import P.AbelianHeights.R.RegularModelHeightFinitenessAssembly
import P.AbelianHeights.A.AnalyticZeroSetsAreNull
import P.AbelianHeights.V.ValuationChartCoverReduction
import P.AbelianHeights.T.ThetaChartSubalgebraSpecialization
import P.AbelianHeights.T.ThetaPolynomialEvaluationModel
import P.AbelianHeights.R.RegularFormChartExpansion
import P.AbelianHeights.T.ThetaFunctionFieldTopFormComparison
import P.AbelianHeights.T.ThetaSeriesAnalyticExpansion
import P.AbelianHeights.T.ThetaFunctionFieldPointEvaluation
import P.AbelianHeights.T.ThetaCoordinateNonvanishing
import P.AbelianHeights.A.AnalyticThetaPolynomialEvaluation
import P.AbelianHeights.T.ThetaFunctionNonvanishing
import P.AbelianHeights.I.ImportedModelPropertyTransfer
import P.AbelianHeights.K.KaehlerWedgeLogarithmicReduction
import P.AbelianHeights.F.FiniteLogCoverReduction
import P.AbelianHeights.F.FiniteLogNormBoundFromLogLattice
import P.AbelianHeights.T.ThetaFunctionFieldRatios
import P.AbelianHeights.A.AlgebraicThetaSpecialization
import P.AbelianHeights.F.FiniteSupportOfLocalLogBounds
import P.AbelianHeights.T.ThetaPolynomialFourierDimensionBound
import P.Periods.U.UniformThetaBoundsAndPointSeparation
import P.Periods.H.HomogeneousEquationsForThetaImages
import P.Periods.S.SmallHeightThetaRelations

namespace ArithmeticCore.AbelianHeights2

open PeriodLatticeRealization

theorem aut_theta_transformation_and_normalization : AutThetaTransformationOnMultiples ∧
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ConjugateJacobianNormalization g M hM :=
  theta_level_inputs_of_weighted_dimension PeriodLatticeRealization.combined_theta_realization_results.1 weighted_theta_eval_card_bound
    PeriodLatticeRealization.combined_theta_realization_results.2.1 ThetaNonvanishing3.theta_level_two_equiv_translate_proof ThetaNonvanishing3.theta_level_two_equiv_affine
    ThetaNonvanishing3.theta_values_not_all_zero ThetaNonvanishing3.theta_derivatives_linearIndependent
    ThetaNonvanishing3.homogeneous_vanishing_on_torsion theta_ideal_base_change_eventually
    theta_jacobian_level_condition

theorem theta_level_data_exists : thetaModelInputs :=
  thetaModelInputs_of_embedding level_realization_exists

theorem theta_image_characterized_all_levels : thetaImageProjectiveClosed := fun g N hN h2 =>
  ⟨PeriodLatticeRealization.relationDegree2 g N, by unfold PeriodLatticeRealization.relationDegree2; positivity,
    fun _ h _ _ => PeriodLatticeRealization.exists_theta_preimage_of_equations h hN.ne' (even_iff_two_dvd.mpr h2)⟩

theorem theta_relation_zero_locus_characterized : idealZerosAreThetaPoints :=
  theta_relations_of_closed_image theta_image_characterized_all_levels

theorem linear_relation_coefficients_vanish : UniformizationAnalyticFacts :=
  chart_properties_of_parts PeriodLatticeRealization.exists_point_in_open_near
    function_field_local_holomorphic
    (section_separation_holds PeriodLatticeRealization.exists_point_in_open_near)
    (uniformization_linear_relation (section_values_linear_independent
      (affine_chart_criteria_reduction complex_affine_sections_domain
        (complex_affine_trdeg_reduction complex_affine_sections_domain
          function_field_trdeg_le_dim)
        (local_sections_invertible_derivative holomorphic_hasStrictFDeriv
          exists_section_detecting_tangent))))

theorem theta_realization_over_number_field : thetaModelOfPeriodMatrix :=
  theta_representation_assembly theta_differentiable_line thetaIdeal_isPrime
    baseCoord_not_mem_thetaIdeal linear_relation_coefficients_vanish PeriodLatticeRealization.exists_local_theta_linear_combination
    theta_ratio_representation2 integral_mem_range_algebraMap

theorem theta_ideal_defined_over_field : ThetaIdealDefinedOverField :=
  assemble_theta_ideal_definition theta_differentiable_line thetaIdeal_homogeneous
    linear_relation_coefficients_vanish PeriodLatticeRealization.exists_local_theta_linear_combination integral_mem_range_algebraMap

theorem unramified_away_from_factorial : levelStructureFieldBound := PeriodLatticeRealization.level_structure_field_bound

theorem archimedean_log_norm_bound : localHeightBounds :=
  local_height_bounds theta_level_data_exists theta_not_identically_zero jacobian_scales_with_form
    l2_quotient_entire jacobian_periodic_quotient
    jacobian_const_of_quotient imported_top_form_assembly
    exists_gauss_valuation_extension projective_coord_normalization
    (dlog_denominator_bound completion_henselian_extension completion_to_extension_statement
      local_extension_bound henselian_two_valuations_false
      valuationSubring_eq_of_comap_eq isDVR_comap_mono_intermediateField
      henselian_of_unique_valuation_extension derivation_integrality_transfer
      integral_iff_norm_integral tame_extension_presentation prime_degree_generator
      dlog_bound_of_deriv_bound)
    log_lattice_lower_bound_descent form_scalar_relation_base_change finite_place_bound_of_inputs
    le_finLogNorm_of_local_bounds const_jacobian_norm_lower_bound eval_algebraMap_ae
    archimedean_log_bound

theorem theta_field_input_assembly (hPrior : locallyAnalyticQuotient) (hFinLogNormNonneg : finLogNormEventuallyNonnegative) :
    finLogNormUpperBoundAndFiniteSupport := by
  have hThetaAnalytic := theta_poly_analytic_consequence analyticOnNhd_theta_series2 analytic_zero_set_null
  have hDerivFact := theta_top_form_comparison analyticOnNhd_theta_series2 hThetaAnalytic
  have hThetaProp : thetaRatioJacobianNonzero := theta_reduction_of_first_condition ThetaNonvanishing3.theta_derivatives_linearIndependent
  have hThetaClaim : aeRelationsAlgebraic := final_of_core2 ThetaNonvanishing3.theta_derivatives_linearIndependent
    theta_polynomial_finrank_bound theta_ideal_base_change_eventually
  have hLevelExists : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      thetaCoordsSeparatePoints g M hM := fun g =>
    ⟨2, two_pos, fun M hM hd => PeriodLatticeRealization.theta_coords_separate_points hM (even_iff_two_dvd.mpr hd)⟩
  have hCombined := theta_function_field_assembly regular_jacobian_const_ae hLevelExists
    analyticOnNhd_theta_series2 hThetaAnalytic hThetaProp hDerivFact
  exact bound_and_finite_support_of_regular
    (regular_form_bound_of_reductions theta_not_identically_zero theta_coordinate_nonvanishing
      valuation_chart_cover
      (regular_form_chart_expansion2 theta_not_identically_zero analyticOnNhd_theta_series2
        analytic_zero_set_null hThetaProp theta_relation_zero_locus_characterized hThetaClaim hPrior hCombined
        theta_poly_analytic_consequence theta_top_form_comparison point_eval_of_inputs_proof
        algebraic_theta_specialization theta_function_field_model_assembly
        theta_chart_specialization_assembly regular_form_chart_expansion)
      chart_log_span_reduction_holds finite_log_cover_reduction
      (fun g => model_property_transfer (g := g))
      (fun g => ImportedTopFormModel.fin_log_norm_bound_of_log_lattice (g := g)))
    hFinLogNormNonneg (fun g => finite_support_of_log_bounds (g := g))

theorem regular_model_finite_height_of_inputs (hPrior : locallyAnalyticQuotient) (hFinLogNormNonneg : finLogNormEventuallyNonnegative)
    (hBase9 : finLogNormNeBotStatement) : regularModelFiniteHeight :=
  theta_height_finite_assembly aut_theta_transformation_and_normalization.2 aut_theta_transformation_and_normalization.1 theta_level_data_exists
    theta_relation_zero_locus_characterized (theta_field_input_assembly hPrior hFinLogNormNonneg) hBase9

theorem exists_regular_model_finite_height3 (hPrior : locallyAnalyticQuotient) (hFinLogNormNonneg : finLogNormEventuallyNonnegative)
    (hBase9 : finLogNormNeBotStatement) (hImage18 : finLogNormSmul) : existsRegularModelFiniteHeight :=
  exists_regular_model_finite_height2 aut_theta_transformation_and_normalization.2 aut_theta_transformation_and_normalization.1 theta_level_data_exists
    theta_relation_zero_locus_characterized (theta_field_input_assembly hPrior hFinLogNormNonneg) hBase9 hImage18 unramified_away_from_factorial
    theta_realization_over_number_field theta_ideal_defined_over_field

theorem regular_model_height_independent3 (hPrior : locallyAnalyticQuotient) (hFinLogNormNonneg : finLogNormEventuallyNonnegative)
    (hBase9 : finLogNormNeBotStatement) (hImage18 : finLogNormSmul) : regularModelHeightIndependent :=
  regular_model_height_independent2 aut_theta_transformation_and_normalization.2 aut_theta_transformation_and_normalization.1 theta_level_data_exists
    theta_relation_zero_locus_characterized (theta_field_input_assembly hPrior hFinLogNormNonneg) hBase9 hImage18 unramified_away_from_factorial
    theta_realization_over_number_field theta_ideal_defined_over_field

theorem finite_place_log_norm_bound : localHeightNormalizationBound := by
  intro g
  obtain ⟨M₀, hM0Pos, h⟩ := exists_place_height_bounds theta_level_data_exists theta_not_identically_zero
    jacobian_scales_with_form
    (jacobian_const_of_quotient l2_quotient_entire
      jacobian_periodic_quotient)
    imported_top_form_assembly exists_gauss_valuation_extension projective_coord_normalization
    (dlog_denominator_bound completion_henselian_extension completion_to_extension_statement
      local_extension_bound henselian_two_valuations_false
      valuationSubring_eq_of_comap_eq isDVR_comap_mono_intermediateField
      henselian_of_unique_valuation_extension derivation_integrality_transfer
      integral_iff_norm_integral tame_extension_presentation prime_degree_generator
      dlog_bound_of_deriv_bound)
    log_lattice_lower_bound_descent form_scalar_relation_base_change finite_place_bound_of_inputs
    le_finLogNorm_of_local_bounds const_jacobian_norm_lower_bound eval_algebraMap_ae
    archimedean_log_bound g
  refine ⟨M₀, hM0Pos, fun M hM hd => ?_⟩
  obtain ⟨N, b, N₁, hN, -, hN1Spec, hloc⟩ := h M hM hd
  refine ⟨N, N₁, hN, hN1Spec, fun τ hτ L _ _ i y hy hζ hIota F _ _ ρ hρ hnorm m hm => ?_⟩
  obtain ⟨-, a, ha, hfin, -⟩ := hloc τ hτ L i y hy hζ hIota F ρ hρ hnorm m hm
  exact ⟨a, ha, hfin⟩

theorem algebraic_elements_in_base_eventually : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    AlgebraicElementsAreRational g M hM := fun g =>
  ⟨levelBound5 g, scaled_growth_parameter_pos g, fun M hM hd =>
    level_structure_transfer g M hM (constant_functions_rational hM hd)⟩

theorem locally_analytic_quotient_of_theta_steps (hD : thetaRatioPolynomialDerivatives) (hT : thetaRatioTranscendenceBound)
    (hG : generationFromThetaRatioJacobian) (hIndexJ : jetComparisonFromGenerators) (hK : localDivisibilityFromJetComparison)
    (hO : thetaConclusionFromLocalDivisibility) : locallyAnalyticQuotient :=
  theta_transcendence_assembly hD hT hG hIndexJ hK hO analyticOnNhd_theta_series2
    (final_of_core2 ThetaNonvanishing3.theta_derivatives_linearIndependent theta_polynomial_finrank_bound
      theta_ideal_base_change_eventually)
    (theta_reduction_of_first_condition ThetaNonvanishing3.theta_derivatives_linearIndependent)

theorem regular_model_height_of_theta_steps (hD : thetaRatioPolynomialDerivatives) (hT : thetaRatioTranscendenceBound)
    (hG : generationFromThetaRatioJacobian) (hIndexJ : jetComparisonFromGenerators) (hK : localDivisibilityFromJetComparison)
    (hO : thetaConclusionFromLocalDivisibility) (hBase9 : heightBoundFromInputs)
    (hLogNormNonneg5 : logNormNonnegFromInputs) : regularModelFiniteHeight :=
  regular_model_finite_height_of_inputs (locally_analytic_quotient_of_theta_steps hD hT hG hIndexJ hK hO)
    (height_and_nonneg_of_inputs hBase9 hLogNormNonneg5 finite_place_log_norm_bound algebraic_elements_in_base_eventually).2
    (height_and_nonneg_of_inputs hBase9 hLogNormNonneg5 finite_place_log_norm_bound algebraic_elements_in_base_eventually).1

theorem exists_regular_model_of_theta_steps (hD : thetaRatioPolynomialDerivatives) (hT : thetaRatioTranscendenceBound)
    (hG : generationFromThetaRatioJacobian) (hIndexJ : jetComparisonFromGenerators) (hK : localDivisibilityFromJetComparison)
    (hO : thetaConclusionFromLocalDivisibility) (hBase9 : heightBoundFromInputs)
    (hLogNormNonneg5 : logNormNonnegFromInputs) (hS : finLogNormSmulOfFormIn) : existsRegularModelFiniteHeight :=
  exists_regular_model_finite_height3 (locally_analytic_quotient_of_theta_steps hD hT hG hIndexJ hK hO)
    (height_and_nonneg_of_inputs hBase9 hLogNormNonneg5 finite_place_log_norm_bound algebraic_elements_in_base_eventually).2
    (height_and_nonneg_of_inputs hBase9 hLogNormNonneg5 finite_place_log_norm_bound algebraic_elements_in_base_eventually).1
    (hS form_smul_base_change)

theorem height_independent_of_theta_steps (hD : thetaRatioPolynomialDerivatives) (hT : thetaRatioTranscendenceBound)
    (hG : generationFromThetaRatioJacobian) (hIndexJ : jetComparisonFromGenerators) (hK : localDivisibilityFromJetComparison)
    (hO : thetaConclusionFromLocalDivisibility) (hBase9 : heightBoundFromInputs)
    (hLogNormNonneg5 : logNormNonnegFromInputs) (hS : finLogNormSmulOfFormIn) : regularModelHeightIndependent :=
  regular_model_height_independent3 (locally_analytic_quotient_of_theta_steps hD hT hG hIndexJ hK hO)
    (height_and_nonneg_of_inputs hBase9 hLogNormNonneg5 finite_place_log_norm_bound algebraic_elements_in_base_eventually).2
    (height_and_nonneg_of_inputs hBase9 hLogNormNonneg5 finite_place_log_norm_bound algebraic_elements_in_base_eventually).1
    (hS form_smul_base_change)

end ArithmeticCore.AbelianHeights2
