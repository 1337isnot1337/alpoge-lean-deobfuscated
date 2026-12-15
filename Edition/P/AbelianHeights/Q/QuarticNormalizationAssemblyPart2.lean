/- Reading edition
Defines staged implications for symplectic rigidity, Jacobian invariance and local
lifting, builds an explicit normalization level from component levels, and combines many
step hypotheses into the quartic normalization property.
-/

module
public import P.AbelianHeights.T.ThetaLevelStepInterfacesPart2
public import P.AbelianHeights.T.ThetaChartAndLiftingInterfaces
public import P.AbelianHeights.J.JacobianIntegralityInterfaces
public import P.AbelianHeights.T.ThetaEmbeddingAssemblyRoutesPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

def FirstStageSymplecticRigidity : Prop :=
  ThetaTorsionProjectiveInvariance → EvenLevelThetaNonvanishing → ProjectiveEqualityIsAffine → thetaLevelTwoEquivTranslate →
    AffineTorsionGivesCongruenceSymplectic →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ), HomogeneousDegreeSeparates k → TorsionVanishingLevel m →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → ThetaEquivSymplecticCongruent g M

def SecondStageJacobianInvariance : Prop :=
  EvenLevelThetaNonvanishing → thetaEvenLevelEquivTranslate → CongruentCharacteristicNonvanishing →
    ∀ g K₁ K₂ K₃ : ℕ, (∀ M : ℕ, 0 < M → 2 * K₁ ∣ M → ThetaEquivSymplecticCongruent g M) →
      ThetaTransformAtLevel g 2 K₂ → TransformDeterminantNormalized g K₃ →
      ∀ M : ℕ, 0 < M → 2 * K₁ * K₂ * K₃ ∣ M → ScaledJacobianInvariant g M

def ThirdStageLocalLifting : Prop :=
  thetaEvenLevelEquivTranslate → CongruentCharacteristicNonvanishing →
    ∀ g K K₂ : ℕ, (∀ M : ℕ, 0 < M → 2 * K ∣ M → ThetaEquivSymplecticCongruent g M) →
      ContinuousThetaTransformAtLevel g 2 K₂ →
      ∀ M : ℕ, 0 < M → 2 * K * K₂ ∣ M → LocalLiftApprox g M

def quarticNormalizationLevel (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (frameLevel2 B B' thetaLevel2 setFamily Lower jacobianLevel : ℕ → ℕ) (g : ℕ) : ℕ :=
  4 * combinedLevel2 (zeroLocusLevelBound frameLevel2 B B') (equivLcmLevel k m fun _ N => 2 * N) g *
    (2 * max (B g) 1) * (2 * m g 2 (k g) * 4 * setFamily g) *
    (4 * max (B' g) 1 * (2 * m g 2 (k g) * thetaLevel2 g)) * zeroLocusLevelBound frameLevel2 B B' g * Lower g * jacobianLevel g

theorem has_quartic_normalization_of_steps
    (hFirstStage2 : FirstStageSymplecticRigidity) (hSecondStage : SecondStageJacobianInvariance)
    (hThirdStage : ThirdStageLocalLifting) (hFourthStage : ThetaTransformDoubleLevel)
    (hComparable : PointwiseEquivFromTransform) (hLiftInput3 : JacobianNonvanishingFromSiegel)
    (hLiftBase : ThetaClosureFromDecay) (hLiftAux14 : ZeroLocusFromClosure)
    (hConjCriterion : ConjugacyCriterion) (representation_of_lift : ZeroLocusLevelRepresentation)
    (conjugacy_of_agreement : ConjugacyLevelAgreement) (conclusion_of_aux : RationalJacobianFromDescent)
    (hInitialStep : JacobianGaloisDescent) (hGroupStep : LocalPresentationFromChart)
    (hLevelStep : ChartImmersionFromFrame) (hCoverStep : LocalCoverFromApprox)
    (hBaseStep3 : ApproxFromCompactLift) (hIntermediateStep3 : CompactPreimageFromDecay)
    (hDeriveProperty : JacobianIdentityFromPresentation) (hFinalStep4 : DescendedContinuityFromInvariance)
    (hReduction21 : DenominatorBoundFromIntegrality)
    (hBD : bigradedThetaDimensionBound) (hBoundInput : thetaLevelTwoEquivTranslate) (hNAux8 : ProjectiveEqualityIsAffine)
    (auxInput7 : EvenLevelThetaNonvanishing) (hJump2 : EvenLevelThetaFirstJetIndependence)
    {k : ℕ → ℕ} (hk : HomogeneousDegreeSeparates k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : TorsionVanishingLevel m) {frameLevel2 : ℕ → ℕ}
    (hFrameLevel : ∀ g, 0 < frameLevel2 g ∧ ∀ M : ℕ, 0 < M → frameLevel2 g ∣ M → FrameNonvanishing g M)
    {c : ℕ → ℝ} (hc : SiegelReductionConstant c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → JacobianNonvanishingOnSiegel g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → ThetaNullDecayAt g (c g) M) {thetaLevel2 : ℕ → ℕ}
    (hHeightPos3 : ∀ g, 0 < thetaLevel2 g ∧ ContinuousThetaTransformAtLevel g 2 (thetaLevel2 g)) {setFamily : ℕ → ℕ}
    (hKs : ∀ g, 0 < setFamily g ∧ TransformDeterminantNormalized g (setFamily g)) {Lower : ℕ → ℕ}
    (hDivisorSpec : ∀ g, 0 < Lower g ∧ ∀ M : ℕ, 0 < M → Lower g ∣ M → ComplexThetaIdealInBaseChange g M)
    {jacobianLevel : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (hJacobianLevel : JacobianIntegralityLevel jacobianLevel D) :
    HasQuarticRefNormalization (quarticNormalizationLevel k m frameLevel2 B B' thetaLevel2 setFamily Lower jacobianLevel) D := by
  have hχ : completeSystemMonomialNonzero := exists_nonvanishing_theta_subset
  have hBound : ThetaSectionDimensionBound := theta_polynomial_finrank_bound
  have hprime : ThetaRelationIdealPrime := thetaRelationIdeal_isPrime analyticOnNhd_theta_series2
  have hCombined : ThetaQuotientTranscendenceDegree := theta_relation_transcendence_degree analyticOnNhd_theta_series2
    theta_translation_formula hJump2 hBound
  have hBoundInput2 : thetaEvenLevelEquivTranslate := theta_even_level_from_level_two hBoundInput auxInput7
  have hNonvanish : CongruentCharacteristicNonvanishing := even_level_theta_class_nonvanishing auxInput7
  have hPeriods : AffineThetaMultiplierExpQuadratic := level_two_affine_theta_periods
    theta_series_differentiable auxInput7 hBoundInput theta_translation_formula
    nonvanishing_quasiperiodic_exp_quadratic
  have hJ2 : AffineTorsionGivesCongruenceSymplectic :=
    torsion_preserving_map_symplectic theta_translation_formula auxInput7 hPeriods
  have hU : ∀ g : ℕ, exp_series_coeffs_unique g :=
    exp_unique_of_fourier_unique2 fourier_coeffs_unique2
  have hLift := representation_of_lift hLiftInput3 hLiftBase hLiftAux14 (theta_dependence_of_rank_bound hBD) frameLevel2 B B' c hFrameLevel hc hB hB'
  have hm0 : ∀ g, 0 < m g 2 (k g) := fun g => (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).1
  have hLevelDvd : PointwiseEquivLevel (equivLcmLevel k m fun _ N => 2 * N) := fun g =>
    ⟨Nat.lcm_pos (by have := hm0 g; positivity) (by norm_num), fun M hM hd =>
      hComparable theta_torsion_projective_invariance auxInput7 hNAux8 hBoundInput hJ2 hNonvanish k m (fun _ N => 2 * N) hk hm
        hFourthStage g M hM ((Nat.dvd_lcm_left _ _).trans hd) ((Nat.dvd_lcm_right _ _).trans hd)⟩
  have hconj := conjugacy_of_agreement hConjCriterion hprime hCombined auxInput7 _ _ hLift hLevelDvd
  have hAllPositiveM : ∀ (g M : ℕ) (hM : 0 < M), thetaJacobianGaloisTransform g M hM := fun g M hM =>
    wronskian_relation_transfer g M hM
      (theta_relation_shift_invariant g M hM (hasSum_theta_polynomial_fourier (g := g) (M := M))
        (finite_fibres_of_gram_and_linear g M) (hU g) (twisted_theta_derivative_expansion g M hM))
  intro g
  have hLevelPos : 0 < zeroLocusLevelBound frameLevel2 B B' g := by
    unfold zeroLocusLevelBound; have := (hFrameLevel g).1; positivity
  have hs0 : 0 < equivLcmLevel k m (fun _ N => 2 * N) g :=
    Nat.lcm_pos (by have := hm0 g; positivity) (by norm_num)
  have hc0 : 0 < combinedLevel2 (zeroLocusLevelBound frameLevel2 B B') (equivLcmLevel k m fun _ N => 2 * N) g := by
    unfold combinedLevel2; exact Nat.mul_pos two_pos (Nat.lcm_pos four_pos (Nat.lcm_pos hLevelPos hs0))
  refine ⟨?_, fun M hM hd => ?_⟩
  · unfold quarticNormalizationLevel
    have := hm0 g; have := (hHeightPos3 g).1; have := (hKs g).1; have := (hDivisorSpec g).1; have := (hJacobianLevel g).1
    positivity
  set levelLcm := combinedLevel2 (zeroLocusLevelBound frameLevel2 B B') (equivLcmLevel k m fun _ N => 2 * N) g
  set levelBound := zeroLocusLevelBound frameLevel2 B B' g with hBDef5
  set Z := 2 * max (B g) 1
  set W := 2 * m g 2 (k g) * 4 * setFamily g
  set P := 4 * max (B' g) 1 * (2 * m g 2 (k g) * thetaLevel2 g)
  have hd' : 4 * levelLcm * Z * W * P * levelBound * Lower g * jacobianLevel g ∣ M := hd
  have h4 : 4 ∣ M := dvd_trans ⟨levelLcm * Z * W * P * levelBound * Lower g * jacobianLevel g, by ring⟩ hd'
  have hLc : levelLcm ∣ M := dvd_trans ⟨4 * Z * W * P * levelBound * Lower g * jacobianLevel g, by ring⟩ hd'
  have hZDvd : Z ∣ M := dvd_trans ⟨4 * levelLcm * W * P * levelBound * Lower g * jacobianLevel g, by ring⟩ hd'
  have hW : W ∣ M := dvd_trans ⟨4 * levelLcm * Z * P * levelBound * Lower g * jacobianLevel g, by ring⟩ hd'
  have hP : P ∣ M := dvd_trans ⟨4 * levelLcm * Z * W * levelBound * Lower g * jacobianLevel g, by ring⟩ hd'
  have hLabelDvd : levelBound ∣ M := dvd_trans ⟨4 * levelLcm * Z * W * P * Lower g * jacobianLevel g, by ring⟩ hd'
  have hLowerDvd : Lower g ∣ M := dvd_trans ⟨4 * levelLcm * Z * W * P * levelBound * jacobianLevel g, by ring⟩ hd'
  have hFactorDvd2 : jacobianLevel g ∣ M := dvd_trans ⟨4 * levelLcm * Z * W * P * levelBound * Lower g, by ring⟩ hd'
  have hCompatDvd : frameLevel2 g ∣ M :=
    dvd_trans ⟨2 * max (B g) 1 * (4 * max (B' g) 1), by rw [hBDef5]; unfold zeroLocusLevelBound; ring⟩ hLabelDvd
  have hBPrimeLe : B' g ≤ M := by
    have h1 : 4 * max (B' g) 1 ∣ M := dvd_trans ⟨2 * m g 2 (k g) * thetaLevel2 g, by ring⟩ hP
    have h2 := Nat.le_of_dvd hM h1
    have h3 := le_max_left (B' g) 1
    omega
  have hMultiple2 : ∀ M' : ℕ, 0 < M' → 2 * m g 2 (k g) ∣ M' → ThetaEquivSymplecticCongruent g M' :=
    hFirstStage2 theta_torsion_projective_invariance auxInput7 hNAux8 hBoundInput hJ2 k m hk hm g
  have hMultipleAux : ThetaTransformAtLevel g 2 4 := fun M' h0 h1 h2 =>
    (hFourthStage g 2 le_rfl).2 M' h0 h1 h2
  have hAux : FrameNonvanishing g M := (hFrameLevel g).2 M hM hCompatDvd
  have hNonvanishing : JacobianNonvanishing2 g M :=
    hLiftInput3 symplectic_action_well_defined theta_symplectic_transformation thetaSeries_contDiff_joint
      g (c g) (B g) (hc g).1 (hc g).2 (hB g) M hM hZDvd
  have hLevelProperty : ZeroLocusContained g M := (hLift g).2 M hM hLabelDvd
  have hStageResult : ScaledJacobianInvariant g M :=
    hSecondStage auxInput7 hBoundInput2 hNonvanish g (m g 2 (k g)) 4 (setFamily g) hMultiple2 hMultipleAux (hKs g).2 M hM hW
  have hLattice : LocalLiftApprox g M :=
    hThirdStage hBoundInput2 hNonvanish g (m g 2 (k g)) (thetaLevel2 g) hMultiple2 (hHeightPos3 g).2 M hM
      (dvd_trans ⟨4 * max (B' g) 1, by ring⟩ hP)
  have hbdd : LocalCompactPreimage g M :=
    hIntermediateStep3 scaled_theta_values_continuousOn theta_series_congruence_transform auxInput7 g (c g)
      (hc g).1 (hc g).2 (B' g) (fun M' h => hB' g M' h) M hM h4 hBPrimeLe
  have hBounded : LocalPreimageApprox g M :=
    hBaseStep3 scaled_theta_values_continuousOn g M hM hbdd hLattice
  have hwc : DescendedJacobianContinuous g M :=
    hFinalStep4 thetaSeries_contDiff_joint g M hM hStageResult hLevelProperty hBounded
  have hCompare : ThetaChartImmersion g M := hLevelStep thetaSeries_contDiff_joint g M hM hAux hNonvanishing
  have hcov : ZeroLocusLocallyCovered g M := hCoverStep hχ g M hM h4 hLevelProperty hBounded
  have hgp : LocalPresentationExists g M := hGroupStep hχ theta_vanishing_ideal_prime
    (generic_projection_assembly primitive_element_presentation
      exists_separating_presentation fibre_card_le_near_point immersion_dimension_bound
      ae_generic_projection
      (realization_of_relations exists_base_polynomial_vanishing_on_image
        (closed_locus_reduction generic_projection_injective_ae
          projection_relation_statement))
      generic_fiber_local_injectivity_away ae_local_injectivity_of_projection) g M hM h4 hCompare hcov
  obtain ⟨hD0, hden⟩ := (hJacobianLevel g).2 M hM hFactorDvd2
  have hDenRelation : rationalWronskianRelation g M := fun I => by
    obtain ⟨q, hq, -, hrel⟩ := hden I
    exact ⟨q, hq, hrel⟩
  have hDerivedProperty : JacobianIdentityExists g M :=
    hDeriveProperty (chart_cover_root_result
        (chart_reduction_via_fiber_moments continuous_monic_root_is_polynomial))
      clear_integral_root_denominator theta_vanishing_ideal_prime theta_nonvanishing_somewhere
      analyticOnNhd_theta_series2 presentation_nonzero_locus_dense hχ g M hM h4 hDenRelation hStageResult hwc hgp
  have hTransfer : RationalJacobianIdentityExists g M :=
    conclusion_of_aux (fun g M => theta_jacobian_coefficient_descent
      (hasSum_theta_polynomial_fourier (g := g) (M := M)) (finite_fibres_of_gram_and_linear g M) (hU g))
      g M hM hDerivedProperty
  have hSpec : ConjugateJacobianNormalization g M hM :=
    hInitialStep hAllPositiveM (theta_ratio_model_reduction differential_model_of_finite_generation)
      (theta_form_eval_reduction
        (theta_quotient_eval_reduction analyticOnNhd_theta_series2 analytic_zero_set_null)
        quotient_jacobian_det analyticOnNhd_theta_series2)
      (theta_ratios_transcendence_basis hCombined) theta_nonvanishing_somewhere cyclotomic_subfield_le_range
      cyclotomic_embedding_compatibility exists_complex_aut_extending_embeddings2 hχ g M hM h4 hTransfer ((hDivisorSpec g).2 M hM hLowerDvd) hNonvanishing
  have hDescent : ScaledIntegralRefForm g M hM (D g M) :=
    theta_integrality_of_weighted_relations kaehler_wedge_quotient_formula wedge_form_linear_expand
      top_form_eq_smul_frame top_form_base_change theta_field_eq_zero_of_ae_zero analytic_realization_compatible
      theta_wronskian_quotient_formula hχ g M hM (D g M) h4 (hReduction21 g M (D g M) hD0 hden)
  exact ⟨hD0, level_model_exists_of_inputs cyclotomic_embedding_compatibility characteristic_scaling_equiv
    twist_factor_properties twisted_ideal_trivial_eq g M hM (D g M)
    (theta_conjugation_compatibility cyclotomic_embedding_compatibility exists_complex_aut_extending_embeddings2 g M hM
      ((hconj g).2 M hM hLc)) hSpec hDescent⟩

theorem exists_quartic_normalization {L : ℕ → ℕ} {N : ℕ → ℕ → ℕ}
    (h : HasQuarticRefNormalization L N) : NormalizedRefAfterQuarticExtExists := fun g =>
  ⟨L g, (h g).1, fun M hM hd => ⟨N g M, ((h g).2 M hM hd).1, ((h g).2 M hM hd).2⟩⟩

end ArithmeticCore.AbelianHeights2.FaltingsHeightBounds
