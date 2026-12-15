/- Reading edition
Assembles analytic, algebraic and modular inputs about theta functions into the main
conclusions of the development, including primality of the theta ideal, étaleness for
Kummer-type generators and rationality of constants.
-/

module
public import P.AbelianHeights.S.SymplecticLevelCongruenceAssembly
public import P.AbelianHeights.T.ThetaVarietySmoothnessCriteria
public import P.AbelianHeights.T.ThetaInputsAssembly
public import P.AbelianHeights.G.GaloisDescentThetaIdeals
public import P.AbelianHeights.T.ThetaChartLocalConditions
public import P.AbelianHeights.T.ThetaSeriesAnalyticExpansion
public import P.AbelianHeights.A.AnalyticZeroSetsAreNull
public import P.AbelianHeights.E.EmbeddingIndependentPrimality
public import P.AbelianHeights.T.TorsionPreservingSymplecticGeneralLevel
public import P.AbelianHeights.I.IdealDescentForFixedField
public import P.AbelianHeights.T.ThetaRatioChartConditions
public import P.AbelianHeights.C.ComplexAutomorphismFixedField
public import P.AbelianHeights.T.ThetaMultiplierConstancy
public import P.AbelianHeights.T.TorsionFreeCongruenceSubgroups
public import P.AbelianHeights.K.KummerCoverEtaleness
public import P.AbelianHeights.S.SingleKummerRootEtale
public import P.AbelianHeights.N.NonvanishingQuasiPeriodicIsExpQuadratic
public import P.AbelianHeights.T.ThetaNonvanishingFromInput
public import P.AbelianHeights.P.PrimeIdealTranscendenceDegree
public import P.AbelianHeights.Q.QuarterCharacteristicThetaNonvanishing
public import P.AbelianHeights.C.ConjugateThetaIdealBaseChange
public import P.AbelianHeights.G.GenusZeroThetaFieldIsConstant
public import P.AbelianHeights.S.SiegelSymplecticActionLaws
public import P.AbelianHeights.S.SiegelIdentityActsTrivially
public import P.AbelianHeights.S.SymplecticActionPreservesSiegel
public import P.AbelianHeights.S.SiegelStabilizerFiniteOrder
public import P.AbelianHeights.G.GenericSiegelPointStabilizer
public import P.AbelianHeights.T.ThetaConstantsAlongPeriodLines
public import P.AbelianHeights.A.AffineThetaLatticeCompatibility
public import P.AbelianHeights.A.AlgebraicDescentForThetaRelationFields
public import P.AbelianHeights.T.ThetaSeriesDifferentiabilityFromPosDef
public import P.AbelianHeights.T.ThetaLatticeTranslation
public import P.AbelianHeights.T.ThetaFieldOfDefinitionAssembly
public import P.AbelianHeights.Q.QuasiPeriodicMapsAreAffine
public import P.AbelianHeights.P.PrimeKernelOfAnalyticEvaluation
public import P.AbelianHeights.T.ThetaLatticeTranslationRigidity
public import P.AbelianHeights.T.ThetaClassNonvanishingByTranslation
public import P.AbelianHeights.T.ThetaTorsionLevelChange
public import P.AbelianHeights.T.ThetaSamplingAndTorsionImageInclusion
public import P.AbelianHeights.T.ThetaIdealBaseChangeDescent
public import P.AbelianHeights.T.ThetaRelationTranscendenceDegree
public import P.AbelianHeights.T.ThetaFieldEvaluationAlmostEverywhere
public import P.AbelianHeights.T.ThetaConstantConeIdealPrimality

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open Matrix MvPolynomial

theorem main_of_all_inputs
    (hBase22 : symplecticActionWellDefined) (hMul : symplecticActionCompatible) (hGrowth44 : stabilizerFiniteOrder)
    (hApproximation4 : congruenceTorsionFree) (hSliceDiff : thetaConstantSliceDifferentiable)
    (hPrimeOfCard : thetaPrimeOfDifferentiable) (hQP : ThetaTranslationFormula) (hB : ThetaTorsionProjectiveInvariance)
    (exists_of_nonzero_cut : ThetaSamplingImpliesImageInclusion) (lift_of_injective : ThetaEmbeddingImpliesLift) (curve_aux_of_injective : ThetaTranslationImpliesLiftPeriods)
    (affineConst : AffineOfConstantPeriodDifferences) (bound_of_aux : assemblyOfThetaAffineRule)
    (aux_of_diff_and_injective : thetaAffineRuleOfInputs) (hInjective34 : thetaFunctionDifferentiable)
    (hDiffInput : quasiperiodicUnitIsExpQuadratic) (aux_of_nonzero : ThetaVectorImpliesClassNonvanishing)
    (of_input_and_aux : levelCongruenceOfInputs) (hTrivialStab : existsTrivialStabilizerPoint) (hIdentityTrivial : identityActsTrivially)
    (hStructure3 : thetaCharacteristicLift) (indepAux : ThetaNonvanishing2) (hInj : ThetaProjectiveSeparation)
    (baseInput10 : ThetaFirstJetIndependence) (hTorsionSampling : ThetaTorsionSampling) (hThetaHom2 : ThetaImageHomogeneousEquations)
    (hPhaseLaw : ThetaCongruencePhaseLaw) (hReduction17 : analyticSmoothnessCriterion)
    (hDichotomy : thetaVarietyLocalCharts) : eventualThetaLevelProperties := by
  have hE := exists_of_nonzero_cut hTorsionSampling indepAux hThetaHom2
  have hInjAux := lift_of_injective hInj baseInput10 indepAux
  have hCurveAux := curve_aux_of_injective hQP hInj
  have hBound := bound_of_aux hQP indepAux (aux_of_diff_and_injective hInjective34 indepAux hInj hQP hDiffInput)
  have hS := of_input_and_aux hPhaseLaw (aux_of_nonzero indepAux)
  have hBaseSpec := hPrimeOfCard hSliceDiff
  intro g hg
  obtain ⟨M₁, hM₁, hsep⟩ := level_structure_eventually hB hE hInjAux hCurveAux affineConst hInj hBound hS g
  obtain ⟨M₂, hM₂, hcong⟩ :=
    congruence_eventually hB hE hInjAux hCurveAux affineConst hInj hBound hBase22 hMul hIdentityTrivial hTrivialStab g
  obtain ⟨M₃, hM3Pos, h4, hM3Prop⟩ := hDichotomy g hg
  refine ⟨M₁ * M₂ * M₃, by positivity, dvd_mul_of_dvd_right h4 (M₁ * M₂),
    fun M hM hMDvd => ⟨?_, ?_, ?_⟩⟩
  · exact hsep M hM (dvd_trans ⟨M₂ * M₃, by ring⟩ hMDvd)
  · exact congruence_of_finite_order g M hMul hGrowth44 hApproximation4
      (hcong M hM (dvd_trans ⟨M₁ * M₃, by ring⟩ hMDvd))
  · have : NeZero M := ⟨hM.ne'⟩
    have h3 : M₃ ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ hMDvd
    refine ⟨?_, fun s hs => hReduction17 _ (thetaKernelIdeal g M) _ (hBaseSpec g M) (hM3Prop M hM h3 s hs)⟩
    choose u hu hnot using hStructure3 g M (dvd_trans h4 h3)
    refine ⟨u, fun v j => hu v j, fun hmem => ?_⟩
    obtain ⟨v, -, hVMem⟩ := (hBaseSpec g M).prod_mem_iff.mp hmem
    exact hnot v hVMem

theorem main_of_core_inputs (indepAux : ThetaNonvanishing2) (hInj : ThetaProjectiveSeparation)
    (baseInput10 : ThetaFirstJetIndependence) (hTorsionSampling : ThetaTorsionSampling) (hThetaHom2 : ThetaImageHomogeneousEquations)
    (lift_of_injective : ThetaEmbeddingImpliesLift) (hPhaseLaw : ThetaCongruencePhaseLaw)
    (hReduction17 : analyticSmoothnessCriterion) (hDichotomy : thetaVarietyLocalCharts) : eventualThetaLevelProperties :=
  main_of_all_inputs symplectic_action_well_defined2 siegel_action_properties2
    stabilizer_finite_order finite_order_congruence_trivial differentiableOn_theta_constant_line
    isPrime_theta_const_cone_ideal theta_translation_formula theta_torsion_projective_invariance
    theta_sampling_implies_image_inclusion lift_of_injective theta_translation_rigidity quasi_periodic_entire_map_affine
    torsion_preserving_symplectic_general_level affine_theta_lattice_compatibility theta_series_differentiable
    nonvanishing_quasiperiodic_exp_quadratic theta_class_nonzero_of_vector_nonzero theta_multiplier_assembly
    exists_siegel_point_stabilizer_pm_one identity_acts_trivially exists_quarter_lift_not_in_relations indepAux hInj baseInput10 hTorsionSampling
    hThetaHom2 hPhaseLaw hReduction17 hDichotomy

theorem theta_ideal_isPrime : thetaIdealIsPrime :=
  isPrime_theta_const_cone_ideal differentiableOn_theta_constant_line

theorem etale_of_kummer_generators : kummerCoverEtale :=
  kummer_cover_of_single_holds kummer_single_etale_holds

theorem even_level_property_of_inputs (baseInput10 : EvenLevelThetaFirstJetIndependence) (hInd5 : ThetaSectionDimensionBound)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : AnalyticRelationsDescend g M hM :=
  level_property_of_inputs analyticOnNhd_theta_series2 analytic_zero_set_null
    thetaRelationIdeal_isPrime theta_relation_transcendence_degree theta_translation_formula baseInput10
    hInd5 prime_map_independent_of_embedding prime_eq_of_same_transcendence_degree conjugate_theta_ideal_transfer
    genus_zero_initial_column g M hM h2

theorem constants_rational_of_even_level (baseInput10 : EvenLevelThetaFirstJetIndependence) (hInd5 : ThetaSectionDimensionBound)
    (g M : ℕ) (hM : 0 < M) (h2 : 2 ∣ M) : constantFunctionsRational g M hM :=
  constant_functions_rational_of_inputs analyticOnNhd_theta_series2 analytic_zero_set_null
    thetaRelationIdeal_isPrime theta_relation_transcendence_degree theta_translation_formula baseInput10
    hInd5 prime_map_independent_of_embedding prime_eq_of_same_transcendence_degree conjugate_theta_ideal_transfer
    genus_zero_initial_column theta_field_evaluation_assembly theta_field_descent_of_prime_relations
    g M hM h2

theorem core_of_galois_compat
    (hEventual3 : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ComplexAutThetaTransformation g M hM)
    (hFinal37 : eventualThetaIdealInvariance) (indepAux : ThetaNonvanishing2) (hInj : ThetaProjectiveSeparation)
    (baseInput10 : ThetaFirstJetIndependence) (hTorsionSampling : ThetaTorsionSampling) (hThetaHom2 : ThetaImageHomogeneousEquations)
    (lift_of_injective : ThetaEmbeddingImpliesLift) (hPhaseLaw : ThetaCongruencePhaseLaw) :
    ThetaIdealBaseChangeEventually :=
  theta_field_definition_assembly_proof (theta_nonvanishing_of_input_holds (theta_class_nonzero_of_vector_nonzero indepAux))
    hEventual3
    (fun g => level_structure_eventually theta_torsion_projective_invariance
      (theta_sampling_implies_image_inclusion hTorsionSampling indepAux hThetaHom2) (lift_of_injective hInj baseInput10 indepAux)
      (theta_translation_rigidity theta_translation_formula hInj) quasi_periodic_entire_map_affine hInj
      (torsion_preserving_symplectic_general_level theta_translation_formula indepAux
        (affine_theta_lattice_compatibility theta_series_differentiable indepAux hInj
          theta_translation_formula nonvanishing_quasiperiodic_exp_quadratic))
      (theta_multiplier_assembly hPhaseLaw (theta_class_nonzero_of_vector_nonzero indepAux)) g)
    hFinal37 (ideal_descent_of_fixed_field_holds fixed_by_automorphisms_mem_range)

theorem final_of_core2 (baseInput10 : EvenLevelThetaFirstJetIndependence) (hInd5 : ThetaSectionDimensionBound)
    (hMain31 : ThetaIdealBaseChangeEventually) : aeRelationsAlgebraic :=
  theta_main_of_inputs analyticOnNhd_theta_series2 analytic_zero_set_null
    thetaRelationIdeal_isPrime theta_relation_transcendence_degree theta_translation_formula baseInput10
    hInd5 prime_map_independent_of_embedding prime_eq_of_same_transcendence_degree conjugate_theta_ideal_transfer
    genus_zero_initial_column theta_ratio_relations_assembly hMain31

theorem conclusion_of_level_properties
    (h : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      chartLocalUfd g M hM ∧ chartDenominatorNonvanishing g M hM) : locallyAnalyticQuotient :=
  chart_conditions_implication_holds h

end ArithmeticCore.AbelianHeights2
