/- Reading edition
Combines many theta function inputs, including nonvanishing, primality, injectivity,
lifting, curve, covering and level hypotheses, to conclude the main packaged statement of
the abelian heights development.
-/

module
public import P.AbelianHeights.T.ThetaJacobianExistenceAssembly
public import P.AbelianHeights.C.CongruenceThetaTransformationAssembly
public import P.AbelianHeights.S.ScaledThetaJacobianDescent
public import P.AbelianHeights.T.ThetaMultiplierDeterminantIdentity
public import P.AbelianHeights.T.ThetaMultiplierSquareDeterminant
public import P.AbelianHeights.T.ThetaRatiosTranscendenceBasis
public import P.AbelianHeights.G.GenericLinearProjectionSeparation
public import P.AbelianHeights.C.ClosedChartEvaluationLocus
public import P.AbelianHeights.P.ProjectedNonvanishingWitness
public import P.AbelianHeights.H.HomogenizedChartPolynomialEvaluation
public import P.AbelianHeights.G.GaloisTwistOfThetaRelations
public import P.AbelianHeights.G.GaloisConjugateThetaLocus
public import P.AbelianHeights.T.ThetaRelationIdealGaloisTransformation
public import P.AbelianHeights.L.LevelModelExistenceAssembly
public import P.AbelianHeights.C.CyclotomicEmbeddingCompatibility
public import P.AbelianHeights.C.CoprimeCharacteristicScaling
public import P.AbelianHeights.G.GaloisTwistFactorUnitNorm
public import P.AbelianHeights.T.TrivialTwistThetaIdeal
public import P.AbelianHeights.T.ThetaIdealKernelEvaluation
public import P.AbelianHeights.C.ComplexAutomorphismExtension
public import P.AbelianHeights.C.CyclotomicFieldGaloisStability
public import P.AbelianHeights.G.GaloisScalingOfThetaCharacteristics
public import P.AbelianHeights.T.ThetaRelationScalingInvariance
public import P.AbelianHeights.F.FieldAutomorphismTranscendence
public import P.AbelianHeights.G.GenusZeroThetaCase
public import P.AbelianHeights.T.ThetaSeriesCongruenceTransformation
public import P.AbelianHeights.T.ThetaRelationsRationalSpan
public import P.AbelianHeights.T.ThetaVanishingIdealCriterion
public import P.AbelianHeights.T.ThetaMonomialFourierExpansion
public import P.AbelianHeights.E.ExponentialUniquenessFromFourier
public import P.AbelianHeights.S.SignedPermutationCoefficientInvariance
public import P.AbelianHeights.B.BihomogeneousThetaVanishingIdeal
public import P.AbelianHeights.F.FiniteShiftedVectorsWithGivenGram
public import P.AbelianHeights.T.ThetaMonomialProductExpansion
public import P.AbelianHeights.M.MultivariateFourierUniqueness
public import P.AbelianHeights.F.FourierCoefficientIntegrality
public import P.AbelianHeights.S.SubfieldLinearSolutionSpan
public import P.AbelianHeights.G.GaloisTwistedCharacteristicPhases
public import P.AbelianHeights.B.BihomogeneousPartPermutation
public import P.AbelianHeights.T.ThetaJacobianLevelAssembly
public import P.AbelianHeights.C.CyclotomicThetaJacobianReduction
public import P.AbelianHeights.T.ThetaRatioHomogeneousReduction
public import P.AbelianHeights.T.TopFormModelsFromFiniteGeneration
public import P.AbelianHeights.T.ThetaFormEvaluationReduction
public import P.AbelianHeights.T.ThetaQuotientEvaluationReduction
public import P.AbelianHeights.Q.QuotientJacobianDeterminantFormula
public import P.AbelianHeights.T.ThetaFunctionSomewhereNonzero
public import P.AbelianHeights.C.CyclotomicSubfieldInEmbeddingRange
public import P.AbelianHeights.T.ThetaWronskianRelations
public import P.AbelianHeights.T.ThetaPolynomialFourierExpansion
public import P.AbelianHeights.G.GramMatrixFibreFiniteness
public import P.AbelianHeights.G.GaloisTwistedThetaFourierExpansion
public import P.AbelianHeights.J.JacobianCoefficientDescent
public import P.AbelianHeights.T.ThetaJacobianExistenceByDescent
public import P.AbelianHeights.T.ThetaLinearMapDeterminationGeneralLevel
public import P.AbelianHeights.T.ThetaLevelTwoTransformation
public import P.AbelianHeights.T.ThetaMultiplierSquareDeterminantPart2
public import P.AbelianHeights.T.ThetaMultiplierSquareRoot
public import P.AbelianHeights.D.DescendedThetaJacobianContinuity
public import P.AbelianHeights.C.CombinedLevelBounds
public import P.AbelianHeights.T.ThetaValueContinuity
public import P.AbelianHeights.L.LocalCompactnessOfScaledThetaImagePart2
public import P.AbelianHeights.T.ThetaFoundationsAssembly
public import P.AbelianHeights.C.ContinuousThetaCongruenceFactors
public import P.AbelianHeights.T.ThetaImageIdealZeroReduction
public import P.AbelianHeights.P.PerturbedThetaImmersion
public import P.AbelianHeights.S.SymmetricCoordinatePeriodCovering
public import P.AbelianHeights.F.FiniteProjectionFibersAndMinpolys
public import P.AbelianHeights.F.FiniteMapFibreCardinality
public import P.AbelianHeights.I.ImmersionDimensionBound
public import P.AbelianHeights.G.GenericNoetherProjection
public import P.AbelianHeights.G.GenericLinearProjectionInjectivity
public import P.AbelianHeights.P.ProjectionRelationViaElimination
public import P.AbelianHeights.G.GenericFiberLocalInjectivity
public import P.AbelianHeights.G.GenericLocalInjectivityOfLinearProjections
public import P.AbelianHeights.S.SeparableChartFiberMomentInterpolation
public import P.AbelianHeights.C.ContinuousMonicRootsArePolynomial
public import P.AbelianHeights.I.IntegralRootChartDenominatorClearing
public import P.AbelianHeights.T.ThetaVanishingIdealPrimality
public import P.AbelianHeights.P.PresentationNonvanishingLocusDensity
public import P.AbelianHeights.W.WeightedMonicRelationsAndIntegrality
public import P.AbelianHeights.W.WedgeOfQuotientDifferentials
public import P.AbelianHeights.M.MultilinearExpansionOfWedgeForms
public import P.AbelianHeights.T.TopKaehlerFormsFrame
public import P.AbelianHeights.T.TopFormBaseChange
public import P.AbelianHeights.T.ThetaFieldElementsVanishingAE
public import P.AbelianHeights.A.AnalyticRealizationOfThetaRatios
public import P.AbelianHeights.T.ThetaWronskianQuotientFormula
public import P.AbelianHeights.I.IntegralWronskianRelationLift
public import P.AbelianHeights.T.ThetaSeriesAnalyticExpansion
public import P.AbelianHeights.A.AnalyticZeroSetsAreNull
public import P.AbelianHeights.P.PrimeIdealTranscendenceDegree
public import P.AbelianHeights.P.PrimitiveElementPresentationExists
public import P.AbelianHeights.T.ThetaSeriesJointSmoothness

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem main_of_theta_inputs
    (hBaseData : ZariskiClosureCharacteristicRecovery) (hχ : completeSystemMonomialNonzero)
    (primeInput : WronskianNonvanishingAtLevel) (hNonvanish9 : frameNonvanishing)
    (hprime : ThetaRelationIdealPrime) (hGenerated5 : ThetaQuotientTranscendenceDegree)
    (hWitness : ThetaNonvanishing2) (auxInput7 : EvenLevelThetaNonvanishing) (hInj : ThetaProjectiveSeparation)
    (hLiftInput2 : ThetaTorsionProjectiveInvariance) (hCurveInput : ThetaImageInclusionFromTorsion) (holoLift : ThetaHolomorphicLift)
    (thetaConst2 : ThetaLiftConstantPeriodDifferences) (affineConst : AffineOfConstantPeriodDifferences) (hIndexJ : SymplecticCongruenceOfAffineLift)
    (hInitial9 : ThetaClassNonvanishing) (hExistsM2 : ThetaIdealBaseChangeEventually)
    (hLevelInput : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → rationalWronskianRelation g M) :
    NormalizedRefAfterQuarticExtExists := by
  have hU : ∀ g : ℕ, exp_series_coeffs_unique g := exp_unique_of_fourier_unique2 fourier_coeffs_unique2
  obtain ⟨hdesc, hDescAux⟩ := theta_ideal_assembly relations_spanned_by_cyclotomic
    theta_vanishing_assembly fourier_expansion_of_eval exp_unique_of_fourier_unique2
    signed_permute_vanishing vanishing_ideal_bihomogeneous
    (fun g M => gram_fiber_finite (g := g) (M := M)) theta_monomial_series_expansion
    fourier_coeffs_unique2 (fun g M => fourier_coeff_integrality (g := g) (M := M))
    kernel_spanned_by_subfield_solutions galois_twist_phase_transform bidegree_signed_permute
  have hDerivedStatement : ThetaConstantsDetermineVectorImage := assembly_from_theta_transformation hLiftInput2 hCurveInput holoLift thetaConst2 affineConst
    hInj hIndexJ theta_series_congruence_transform hInitial9
  have hconj : AutThetaTransformationOnMultiples := level_statement_of_components cyclotomic_field_stability hdesc
    hDescAux galois_conjugate_theta_relations galois_twist_preserves_theta_locus hBaseData hχ scaling_preserves_char_set_property
    hWitness hDerivedStatement twist_factor_properties projective_to_aut_theta_transformation theta_relations_vanish_under_scaling
    hprime hGenerated5 prime_eq_of_same_transcendence_degree algebraicIndependent_map_automorphism genus_zero_case
  have hInjConsequence : thetaTransformMatrixDetermined := theta_congruence_determines_linear_map_level_three hInj hWitness
  have hFurtherConsequence : thetaMultiplierSquareDet := multiplier_square_eq_det hInjConsequence
    (theta_square_transform_of_level
      (level_transform_from_inputs theta_multiplier_sq_eq_const_det theta_multiplier_square_root))
  have hCombinedInput : scaledThetaJacobianWellDefined := scaled_jacobian_well_defined_of_lifts hLiftInput2 hCurveInput holoLift thetaConst2
    affineConst hInj hIndexJ theta_series_congruence_transform hInitial9 hWitness
    (theta_multiplier_det_identity hInjConsequence hFurtherConsequence)
  have hDerivedInput : thetaValuesLocalLiftProperty := combined_level_bound_assembly
    scaled_theta_values_continuousOn
    (scaledTheta_locally_compact scaled_theta_values_continuousOn
      theta_series_congruence_transform auxInput7)
    (theta_foundations_assembly hLiftInput2 hCurveInput holoLift thetaConst2 affineConst hInj hIndexJ
      continuous_theta_congruence_transform hInitial9)
  have hCombinedResult : descendedThetaJacobianContinuity :=
    descended_theta_jacobian_continuity hCombinedInput thetaSeries_contDiff_joint hBaseData hDerivedInput
  have hChiConsequence : thetaJacobianLocalPresentations := theta_ideal_zero_reduction hχ
    theta_vanishing_ideal_prime (immersion_from_wronskian_inputs hNonvanish9 primeInput thetaSeries_contDiff_joint)
    (period_cover_assembly hBaseData hχ hDerivedInput)
    (generic_projection_assembly primitive_element_presentation
      exists_separating_presentation fibre_card_le_near_point immersion_dimension_bound
      ae_generic_projection
      (realization_of_relations exists_base_polynomial_vanishing_on_image
        (closed_locus_reduction generic_projection_injective_ae
          projection_relation_statement))
      generic_fiber_local_injectivity_away ae_local_injectivity_of_projection)
  have hAuxiliaryResult : cyclotomicThetaJacobianExistence := cyclotomic_jacobian_existence
    cyclotomic_theta_jacobian_reduction theta_jacobian_exists_of_descent hLevelInput hCombinedInput hCombinedResult hChiConsequence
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
  have hN := theta_jacobian_assembly_reduction hAuxiliaryResult hAllPositiveM (theta_ratio_model_reduction differential_model_of_finite_generation)
    (theta_form_eval_reduction (theta_quotient_eval_reduction analyticOnNhd_theta_series2 analytic_zero_set_null)
      quotient_jacobian_det analyticOnNhd_theta_series2)
    (theta_ratios_transcendence_basis hGenerated5) hExistsM2 theta_nonvanishing_somewhere cyclotomic_subfield_le_range
    cyclotomic_embedding_compatibility exists_complex_aut_extending_embeddings2 primeInput hχ twist_factor_properties
  have hB := exists_normalized_ref_assembly theta_integrality_of_weighted_relations kaehler_wedge_quotient_formula
    wedge_form_linear_expand top_form_eq_smul_frame top_form_base_change
    theta_field_eq_zero_of_ae_zero analytic_realization_compatible theta_wronskian_quotient_formula hχ
    (integral_wronskian_relation_lift hLevelInput)
  exact final_of_level_and_bounds level_model_exists_of_inputs cyclotomic_embedding_compatibility
    characteristic_scaling_equiv twist_factor_properties twisted_ideal_trivial_eq
    theta_conjugation_compatibility exists_complex_aut_extending_embeddings2 hconj hN hB

end ArithmeticCore.AbelianHeights2
