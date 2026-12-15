/- Reading edition
Combines many bound, nondegeneracy, Jacobian, and level inputs into the final statement
that sufficiently divisible levels admit the stated theta embedding bound.
-/

module
public import P.AbelianHeights.T.ThetaInputsMainAssemblyPart2
public import P.AbelianHeights.T.ThetaModulusRecoveryStatementsPart2
public import P.AbelianHeights.B.BigradedThetaFunctionDimensionBound
public import P.AbelianHeights.T.ThetaProductsFramesAndAuxiliaryBoundsPart2
public import P.AbelianHeights.W.WronskianNonvanishingReduction
public import P.AbelianHeights.N.NonvanishingThetaCoordinateAtLargeLevel
public import P.AbelianHeights.T.ThetaSeriesJointSmoothness
public import P.AbelianHeights.T.ThetaSymplecticTransformationAssembly
public import P.AbelianHeights.S.SymplecticActionOnSiegelSpacePart2
public import P.AbelianHeights.S.SiegelReductionByMaximalImaginaryDeterminant
public import P.AbelianHeights.M.MinkowskiReductionExistence
public import P.AbelianHeights.M.MaximalImaginaryDeterminantAttained
public import P.AbelianHeights.P.PrimeKernelOfAnalyticEvaluation
public import P.AbelianHeights.T.ThetaRelationTranscendenceDegree
public import P.AbelianHeights.T.ThetaTorsionLevelChange
public import P.AbelianHeights.T.ThetaLatticeTranslation
public import P.AbelianHeights.T.ThetaSeriesDifferentiabilityFromPosDef
public import P.AbelianHeights.N.NonvanishingQuasiPeriodicIsExpQuadratic
public import P.AbelianHeights.T.ThetaDoubleLevelPeriodShift

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem theta_embedding_bound_of_inputs
    (lower_constant_bound : CongruentNonvanishingReduction) (nondeg_of_inputs : AffineThetaMultiplierReduction)
    (jac_bound_of_inputs : CongruenceSymplecticReduction) (two_le_of_cut : TorsionAgreementReduction)
    (norm_bound_of_inputs : ThetaConstantsModulusReduction) (agreement_of_inputs : ThetaVectorImageReduction)
    (hSecondStep3 : ScaledJacobianReduction) (hStepTwo2 : LocalApproximationReduction)
    (hFirstStep3 : TransformMatrixReduction) (hFinalStep2 : AutThetaTransformationReduction)
    (hComparison20 : algebraicDependenceFromDimension) (hBD : bigradedThetaDimensionBound) (hGate : ThetaSectionDimensionBound)
    (hBaseInput14 : LevelTwoThetaImageCharacterized) (hBoundInput : thetaLevelTwoEquivTranslate) (hNAux8 : ProjectiveEqualityIsAffine)
    (auxInput7 : EvenLevelThetaNonvanishing) (hJump2 : EvenLevelThetaFirstJetIndependence)
    (hCutInput : EvenLevelThetaTorsionSampling) (hExistsM2 : ThetaIdealBaseChangeEventually)
    (hLevelInput : EventuallyRationalWronskianRelation) :
    NormalizedRefAfterQuarticExtExists := by
  have hFromBD : ZariskiClosureCharacteristicRecovery := theta_result_of_aux_condition (hComparison20 hBD)
  have hχ : completeSystemMonomialNonzero := exists_nonvanishing_theta_subset
  have hBaseStep : frameNonvanishing := exists_nonzero_theta_frame
  have hDerived : WronskianNonvanishingAtLevel := wronskian_nonvanishing_reduction symplectic_action_well_defined
    (siegel_reduction_constant_exists symplectic_action_well_defined minkowski_reduction_exists
      max_imDet_attained) theta_symplectic_transformation thetaSeries_contDiff_joint
    exists_nonzero_theta_coord_large_level
  have hprime : ThetaRelationIdealPrime := thetaRelationIdeal_isPrime analyticOnNhd_theta_series2
  have hCombined : ThetaQuotientTranscendenceDegree := theta_relation_transcendence_degree analyticOnNhd_theta_series2
    theta_translation_formula hJump2 hGate
  have hFromBounds : thetaEvenLevelEquivTranslate := theta_even_level_from_level_two hBoundInput auxInput7
  have hCTwoLe : CongruentCharacteristicNonvanishing := lower_constant_bound auxInput7
  have hJointBound : AffineThetaMultiplierExpQuadratic := nondeg_of_inputs theta_series_differentiable auxInput7 hBoundInput
    theta_translation_formula nonvanishing_quasiperiodic_exp_quadratic
  have hJ2 : AffineTorsionGivesCongruenceSymplectic := jac_bound_of_inputs theta_translation_formula auxInput7 hJointBound
  have hNOne : TorsionAgreementExtendsToAllPoints := two_le_of_cut hCutInput auxInput7 hBaseInput14
  have hN2 : ThetaConstantsDetermineModulus := norm_bound_of_inputs theta_torsion_projective_invariance hNOne hNAux8 hBoundInput hJ2
  have hUBase : ThetaConstantsDetermineVectorImage := agreement_of_inputs hN2 theta_series_congruence_transform hCTwoLe
  have hU : ∀ g : ℕ, exp_series_coeffs_unique g := exp_unique_of_fourier_unique2 fourier_coeffs_unique2
  obtain ⟨hdesc, hDescAux⟩ := theta_ideal_assembly relations_spanned_by_cyclotomic
    theta_vanishing_assembly fourier_expansion_of_eval exp_unique_of_fourier_unique2
    signed_permute_vanishing vanishing_ideal_bihomogeneous
    (fun g M => gram_fiber_finite (g := g) (M := M)) theta_monomial_series_expansion
    fourier_coeffs_unique2 (fun g M => fourier_coeff_integrality (g := g) (M := M))
    kernel_spanned_by_subfield_solutions galois_twist_phase_transform bidegree_signed_permute
  have hconj : AutThetaTransformationOnMultiples := by
    intro g
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · exact ⟨1, one_pos, fun M hM _ => genus_zero_case M hM⟩
    obtain ⟨M₁, hM₁, h₁⟩ := hFinalStep2 hFromBD hχ scaling_preserves_char_set_property auxInput7 hUBase
      twist_factor_properties g
    refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
    have hTwoDvdM : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
    have h2 : 2 ≤ M := Nat.le_of_dvd hM hTwoDvdM
    exact projective_to_aut_theta_transformation theta_relations_vanish_under_scaling hprime hCombined
      prime_eq_of_same_transcendence_degree algebraicIndependent_map_automorphism g M hM hg h2 hTwoDvdM
      (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
        (galois_conjugate_theta_relations cyclotomic_field_stability g M hM (hdesc g M)
          (hDescAux g M hM)))
  have hInputStep : thetaTransformMatrixDetermined := hFirstStep3 hFromBounds auxInput7
  have hFurtherConsequence : thetaMultiplierSquareDet := multiplier_square_eq_det hInputStep
    (theta_square_transform_of_level
      (level_transform_from_inputs theta_multiplier_sq_eq_const_det theta_multiplier_square_root))
  have hFinalBound : scaledThetaJacobianWellDefined := hSecondStep3 hN2 theta_series_congruence_transform hCTwoLe
    auxInput7 hFromBounds (theta_multiplier_det_identity hInputStep hFurtherConsequence)
  have hDerivedInput : thetaValuesLocalLiftProperty := combined_level_bound_assembly
    scaled_theta_values_continuousOn
    (scaledTheta_locally_compact scaled_theta_values_continuousOn
      theta_series_congruence_transform auxInput7)
    (hStepTwo2 hN2 hFromBounds continuous_theta_congruence_transform hCTwoLe)
  have hCombinedResult : descendedThetaJacobianContinuity :=
    descended_theta_jacobian_continuity hFinalBound thetaSeries_contDiff_joint hFromBD hDerivedInput
  have hChiConsequence : thetaJacobianLocalPresentations := theta_ideal_zero_reduction hχ
    theta_vanishing_ideal_prime (immersion_from_wronskian_inputs hBaseStep hDerived thetaSeries_contDiff_joint)
    (period_cover_assembly hFromBD hχ hDerivedInput)
    (generic_projection_assembly primitive_element_presentation
      exists_separating_presentation fibre_card_le_near_point immersion_dimension_bound
      ae_generic_projection
      (realization_of_relations exists_base_polynomial_vanishing_on_image
        (closed_locus_reduction generic_projection_injective_ae
          projection_relation_statement))
      generic_fiber_local_injectivity_away ae_local_injectivity_of_projection)
  have hAuxiliaryResult : cyclotomicThetaJacobianExistence := cyclotomic_jacobian_existence
    cyclotomic_theta_jacobian_reduction theta_jacobian_exists_of_descent hLevelInput hFinalBound hCombinedResult hChiConsequence
    (chart_cover_root_result
      (chart_reduction_via_fiber_moments continuous_monic_root_is_polynomial))
    clear_integral_root_denominator theta_vanishing_ideal_prime theta_nonvanishing_somewhere
    analyticOnNhd_theta_series2 presentation_nonzero_locus_dense hχ
    (fun g M => theta_jacobian_coefficient_descent (hasSum_theta_polynomial_fourier (g := g) (M := M))
      (finite_fibres_of_gram_and_linear g M) (hU g))
  have hAllPositiveM : ∀ (g M : ℕ) (hM : 0 < M), thetaJacobianGaloisTransform g M hM := fun g M hM =>
    wronskian_relation_transfer g M hM
      (theta_relation_shift_invariant g M hM (hasSum_theta_polynomial_fourier (g := g) (M := M))
        (finite_fibres_of_gram_and_linear g M) (hU g) (twisted_theta_derivative_expansion g M hM))
  have hN := theta_jacobian_assembly_reduction hAuxiliaryResult hAllPositiveM
    (theta_ratio_model_reduction differential_model_of_finite_generation)
    (theta_form_eval_reduction (theta_quotient_eval_reduction analyticOnNhd_theta_series2 analytic_zero_set_null)
      quotient_jacobian_det analyticOnNhd_theta_series2)
    (theta_ratios_transcendence_basis hCombined) hExistsM2 theta_nonvanishing_somewhere cyclotomic_subfield_le_range
    cyclotomic_embedding_compatibility exists_complex_aut_extending_embeddings2 hDerived hχ twist_factor_properties
  have hB := exists_normalized_ref_assembly theta_integrality_of_weighted_relations kaehler_wedge_quotient_formula
    wedge_form_linear_expand top_form_eq_smul_frame top_form_base_change
    theta_field_eq_zero_of_ae_zero analytic_realization_compatible theta_wronskian_quotient_formula hχ
    (integral_wronskian_relation_lift hLevelInput)
  exact final_of_level_and_bounds level_model_exists_of_inputs cyclotomic_embedding_compatibility
    characteristic_scaling_equiv twist_factor_properties twisted_ideal_trivial_eq
    theta_conjugation_compatibility exists_complex_aut_extending_embeddings2 hconj hN hB

end ArithmeticCore.AbelianHeights2
