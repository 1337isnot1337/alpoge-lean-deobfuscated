/- Reading edition
Combines theta model inputs, base-change behaviour of relative heights and algebraicity
hypotheses to prove a uniform height bound, linear in the logarithmic height, for
theta-level models of abelian varieties.
-/

import P.AbelianHeights.T.ThetaIdealRationalityAndBaseChange
import P.Periods.U.UniformThetaBoundsAndPointSeparation
import P.AbelianHeights.T.ThetaModelAlgebraicityAssembly
import P.AbelianHeights.A.AlgebraicDescentForThetaRelationFields
import P.AbelianHeights.R.RelativeHeightConductorAssembly
import P.AbelianHeights.D.DifferentialModelBaseChange
import P.AbelianHeights.E.EmbeddingSumBaseChange
import P.AbelianHeights.R.RelativeHeightBaseChangeLowerBound
import P.AbelianHeights.L.LocalLogNormBaseChangeScaling
import P.AbelianHeights.L.LocalSumBaseChange
import P.AbelianHeights.C.ConstantFunctionsRationalityReduction
import P.AbelianHeights.G.GaloisConjugationOfThetaConstants

namespace ArithmeticCore.AbelianHeights2

open PeriodLatticeRealization

theorem thetaModelInputs_of_embedding (hP : NormalizedRefAfterQuarticExtExists) : thetaModelInputs := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := exists_level_with_theta_bounds g
  obtain ⟨M₂, hM₂, h₂⟩ := hP g
  refine ⟨M₁ * M₂ * levelBound5 g,
    Nat.mul_pos (Nat.mul_pos hM₁ hM₂) (scaled_growth_parameter_pos g), fun M hM hd => ?_⟩
  obtain ⟨δ, b₀, hb₀, hDelta, hMonicRel, hsep⟩ :=
    h₁ M hM ((Dvd.intro (M₂ * levelBound5 g) (by ring)).trans hd)
  obtain ⟨N₁, hN₁, hpres⟩ := h₂ M hM ((Dvd.intro_left M₁ (by ring) :
    M₂ ∣ M₁ * M₂) |>.trans ((Dvd.intro (levelBound5 g) rfl).trans hd))
  exact ⟨N₁, δ, b₀, hN₁, hb₀, hpres, hDelta,
    constant_functions_rational hM ((Dvd.intro_left _ rfl).trans hd), hMonicRel, hsep⟩

theorem rel_height_base_change : relHeightBaseChange :=
  relHeight_baseChange_of_parts rel_height_base_change_of_parts differential_model_base_change
    sum_embeddings_baseChange
    (finLogNormSum_baseChange finLogNorm_base_change_scale local_sum_base_change)

theorem height_bound_of_embedding_and_transcendence (hP : NormalizedRefAfterQuarticExtExists)
    (hT : ThetaRelationIdealPrime) : formHeightThetaHeightBound :=
  theta_height_result_of_inputs (thetaModelInputs_of_embedding hP) (theta_field_descent_of_prime_relations hT)
    rel_height_base_change


open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module in
theorem height_bound_of_all_inputs (hIn : thetaModelInputs) (hThetaNonvanish2 : thetaFunctionNonvanishing)
    (hJacobianScale : jacobianScalesWithForm) (hL2Entire : l2QuotientEntire)
    (hBoundArg : jacobianPeriodicQuotient) (hCombined5 : jacobianConstOfQuotient)
    (hBaseAux2 : rationalMultipleOfJacobian) (hGE : gaussValuationExists) (hStepInput2 : projectiveCoordNormalization)
    (hDlogDenom : dlogDenominatorBound) (hAuxInput16 : LogNormBoundDescendsInTower)
    (hStepAux19 : formInScalarMultiple) (hFpCriterion : finitePlaceBoundOfInputs) (hFieldInput10 : LocalLogNormBoundViaExtension)
    (hLe6 : constJacobianNormLowerBound) (hEvalAlgebraMap : evalAlgebraMapAe) (hArchLogBound : archimedeanLogBound)
    (hPrimaryInput : FaltingsHeightFromLocalBounds) (hBaseChange15 : baseChangeThetaModel) (hLogHeightScale : logHeightScalesByDegree)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), levelBound5 g ∣ M → AlgebraicElementsAreRational g M hM)
    (hBC : relHeightBaseChange) : formHeightThetaHeightBound := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := exists_place_height_bounds hIn hThetaNonvanish2 hJacobianScale (hCombined5 hL2Entire hBoundArg) hBaseAux2 hGE hStepInput2
    hDlogDenom hAuxInput16 hStepAux19 hFpCriterion hFieldInput10 hLe6 hEvalAlgebraMap hArchLogBound g
  refine ⟨M₁ * levelBound5 g, Nat.mul_pos hM₁ (scaled_growth_parameter_pos g), fun M hM hDvd d => ?_⟩
  have hdvd : M₁ ∣ M := (dvd_mul_right _ _).trans hDvd
  have hrel : levelBound5 g ∣ M := (dvd_mul_left _ _).trans hDvd
  obtain ⟨N, b, N₁, hN, hb, hN1, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ hNonvanish F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, hLOneSpec⟩ := hN1 τ hτ L i y hy hζ hNonvanish
  have hclosed : ∀ k : thetaFunctionField hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (thetaFunctionField hM ρ)) :=
    hAlg g M hM hrel τ hτ L i y hy hNonvanish hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, hPhiSpec, hRhoSpec, hcomp⟩ := hBaseChange15 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ hNonvanish hclosed
  obtain ⟨m', hm', hle⟩ := hBC g L L₁ (thetaFunctionField hM ρ) (thetaFunctionField hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : isScaledEmbedding i₁ (thetaConstant M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, hEstimate⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ hRhoSpec F₁ ρ₁ hPhiSpec (hLOneSpec F₁ ρ₁ hPhiSpec) m' hm'
  have key := hPrimaryInput g L₁ _ m' (ThetaCharacteristic g M) _ a N b hy0 ha hN hb hfin hEstimate
  rw [hLogHeightScale L L₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have hFinrankMul : (Module.finrank ℚ L₁ : ℝ) = d * Module.finrank L L₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  apply ereal_le_of_mul_le hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [hFinrankMul]
  ring

theorem height_bound_of_inputs2 (hIn : thetaModelInputs)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), levelBound5 g ∣ M → AlgebraicElementsAreRational g M hM)
    (hBC : relHeightBaseChange) : formHeightThetaHeightBound :=
  height_bound_of_all_inputs hIn theta_not_identically_zero jacobian_scales_with_form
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
    archimedean_log_bound log_height_bound_assembly baseChange_thetaModel
    log_height_scales_by_degree hAlg hBC

theorem height_bound_of_embedding_and_alg (hP : NormalizedRefAfterQuarticExtExists)
    (hAC : rationalConstantsReduction) : formHeightThetaHeightBound :=
  height_bound_of_inputs2 (thetaModelInputs_of_embedding hP)
    (fun g M hM hd => hAC g M hM (constant_functions_rational hM hd)) rel_height_base_change

end ArithmeticCore.AbelianHeights2
