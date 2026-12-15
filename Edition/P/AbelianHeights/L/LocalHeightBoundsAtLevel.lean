/- Reading edition
Proves archimedean and finite local height lower bounds for theta models at a fixed level,
then combines them with algebraicity to obtain level bounds on products of levels.
-/

module

public import P.AbelianHeights.F.FaltingsHeightUpperBounds
import P.AbelianHeights.T.ThetaFunctionNonvanishing
import P.AbelianHeights.M.ModelJacobianFormScaling
import P.AbelianHeights.L.L2QuotientEntireness
import P.AbelianHeights.P.PeriodicThetaJacobianQuotients
import P.AbelianHeights.P.PeriodicQuotientConstancy
import P.AbelianHeights.I.ImportedTopFormProportionality
import P.AbelianHeights.G.GaussValuationExtension
import P.AbelianHeights.P.ProjectiveCoordinateNormalization
import P.AbelianHeights.C.CompletionHenselianDiscreteValuation
import P.AbelianHeights.D.DVRTransferAlongRingEquivalence
import P.AbelianHeights.L.LocalExtensionAssembly
import P.AbelianHeights.H.HenselianValuationExtensionUniqueness
import P.AbelianHeights.V.ValuationExtensionUniqueness
import P.AbelianHeights.D.DiscreteValuationAlongIntermediateFields
import P.AbelianHeights.H.HenselianFromUniqueValuationExtension
import P.AbelianHeights.D.DerivationExtensionAndGaloisTools
import P.AbelianHeights.N.NormCharacterizationOfIntegrality
import P.AbelianHeights.T.TameExtensionsOfHenselianDVRs
import P.AbelianHeights.P.PrimeDegreeValuationGenerator
import P.AbelianHeights.L.LogDerivativeIntegralityBound
import P.AbelianHeights.L.LogarithmicTopFormBaseChange
import P.AbelianHeights.D.DifferentialFormScalarBaseChange
import P.AbelianHeights.F.FinitePlaceLogBound
import P.AbelianHeights.F.FiniteLogNormLowerBound
import P.AbelianHeights.T.ThetaFunctionFieldEvaluationPart2
import P.AbelianHeights.T.ThetaEvaluationOfScalarsAlmostEverywhere
import P.AbelianHeights.A.ArchimedeanThetaLogBound
import P.AbelianHeights.L.LogHeightLocalDecomposition
import P.AbelianHeights.T.ThetaModelBaseChange
import P.AbelianHeights.H.HeightBaseChangeScaling
import P.AbelianHeights.R.RelativeHeightBaseChangeLowerBound
import P.AbelianHeights.D.DifferentialModelBaseChange
import P.AbelianHeights.E.EmbeddingSumBaseChange
import P.AbelianHeights.L.LocalLogNormBaseChangeScaling
import P.AbelianHeights.L.LocalSumBaseChange
import P.AbelianHeights.L.LocalHeightBoundAssembly
import P.AbelianHeights.R.RelativeHeightConductorAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module FaltingsHeightBounds

private theorem local_height_bounds_at_level {g M : ℕ} (hM : 0 < M) {N₁ δ : ℕ} {b₀ : ℝ}
    (hN₁ : 0 < N₁) (hb₀ : 0 < b₀) (hFinLogNormNonneg : thetaNullDetLowerBound g M b₀)
    (hLocalCond : constantFunctionsRational g M hM) (hBoundedRatios : uniformDegreeBound g M hM δ)
    (hFinal43 : thetaCoordsSeparatePoints g M hM) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
        isScaledEmbedding i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        thetaIdealDefinedOver L i τ M →
        ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
          isThetaRealization L i τ M F ρ → hasNormalizedRefForm hM ρ y N₁ →
          ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
            y ≠ 0 ∧ ∃ a : L, a ≠ 0 ∧
              (∀ w : HeightOneSpectrum (𝓞 L),
                ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                  Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) : ℝ) :
                    EReal) ≤ m.finLogNorm2 w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) +
                Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) : ℝ) : EReal) ≤
                  ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s) := by
  have hFact2 := theta_not_identically_zero
  have hFact4 := jacobian_scales_with_form
  have hFact3 := jacobian_const_of_quotient l2_quotient_entire
    jacobian_periodic_quotient
  have hBase := imported_top_form_assembly
  have hGE := exists_gauss_valuation_extension
  have hBaseAux := projective_coord_normalization
  have hCombinedInput2 := dlog_denominator_bound completion_henselian_extension
    completion_to_extension_statement local_extension_bound
    henselian_two_valuations_false valuationSubring_eq_of_comap_eq
    isDVR_comap_mono_intermediateField henselian_of_unique_valuation_extension
    derivation_integrality_transfer integral_iff_norm_integral
    tame_extension_presentation prime_degree_generator dlog_bound_of_deriv_bound
  have hLemma := log_lattice_lower_bound_descent
  have hStepAux19 := form_scalar_relation_base_change
  have hFpCriterion := finite_place_bound_of_inputs
  have hLemmaAux := le_finLogNorm_of_local_bounds
  have hFact := const_jacobian_norm_lower_bound
  have hPrimary := eval_algebraMap_ae
  have hLoc := archimedean_log_bound
  intro τ hτ L _ _ i y hy hζ hLevelStruct F _ _ ρ hρ hnorm m hm
  have hy0 : y ≠ 0 := by
    rintro rfl
    obtain ⟨hyLeft, hyRight⟩ := hy
    have h0 : ∀ c, thetaConstant M τ c = 0 := fun c => by
      have := congrFun hyRight c
      simpa using this
    have h := hFinLogNormNonneg τ hτ
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  obtain ⟨m₀, hBI, hs⟩ := hnorm
  have hRhoXNe : ρ (X (zeroCharacteristic hM)) ≠ 0 := by
    intro h0
    have hmem : X (zeroCharacteristic hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h0
    rw [show RingHom.ker ρ = thetaRelationIdeal L i τ M from hρ] at hmem
    obtain ⟨z, hz⟩ := hFact2 g M τ hτ (zeroCharacteristic hM)
    apply hz
    have := congrFun (RingHom.mem_ker.mp hmem) z
    simpa [MvPolynomial.eval₂Hom_X'] using this
  have hMainClaim : ∀ {τ' : Matrix (Fin g) (Fin g) ℂ} {σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M}
      {ε : ThetaCharacteristic g M → ℂ} {κ : ℂ} {s : L →+* ℂ}, sourceSiegel τ' → (∀ c, ‖ε c‖ = 1) →
      (fun c => ε c * thetaConstant M τ' (σ c)) = κ • (s ∘ y) → κ ≠ 0 := by
    intro τ' σ ε κ s hτ' hε hκ hsSpec
    have h0 : ∀ c, thetaConstant M τ' c = 0 := fun c => by
      have h := congrFun hκ (σ.symm c)
      simp only [hsSpec, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at h
      rcases mul_eq_zero.mp h with h' | h'
      · have := hε (σ.symm c)
        rw [h', norm_zero] at this
        exact absurd this zero_ne_one
      · exact h'
    have h := hFinLogNormNonneg τ' hτ'
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  have hTwoPiINe : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨τ', σ, ε, κ, hτ', hε, hVanish33, hκ, hThetaRel⟩ := hs i
  obtain ⟨a, ha, haSpec⟩ := hBase hFact4 hFact3 g M hM L F ρ i τ' σ ε m m₀
    (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) hτ' hε hVanish33
    (hFinal43 τ hτ L i y hy F ρ hρ i τ' σ ε hτ' hε hVanish33)
    (hLocalCond τ hτ L i y hy hζ hLevelStruct F ρ hρ i τ' σ ε hτ' hε hVanish33)
    (mul_ne_zero (pow_ne_zero _ (hMainClaim hτ' hε hκ)) (pow_ne_zero _ hTwoPiINe)) hThetaRel hm
  refine ⟨hy0, a, ha, fun w => ?_, fun s => ?_⟩
  · have hfp := hFpCriterion hGE hBaseAux hCombinedInput2 hLemma hStepAux19 g M hM L y F ρ m m₀ a N₁ δ hRhoXNe hy0 ha hN₁ hBI
      (hBoundedRatios τ hτ L i y hy F ρ hρ) haSpec w
    apply hLemmaAux g L _ m w
    intro L' _ _ _ K' _ _ _ _ _ _ w' hinj hadj hAdjSpec
    obtain ⟨O, h1, h2, -, h4⟩ := hfp L' K' w' hinj hadj hAdjSpec
    exact ⟨O, h1, h2, h4⟩
  · obtain ⟨τ', σ, ε, κ, hτ', hε, hVanish33, hκ, hThetaRel⟩ := hs s
    have h1 := hFact4 g M hM L F ρ s τ' σ ε m m₀ (algebraMap L _ a) hτ' hε hVanish33 haSpec
    have h2 := hPrimary g M L F ρ s τ' σ ε hτ' hε hVanish33 a
    have hc : ∀ᵐ z, modelJacobianFunction hM m s τ' σ ε z =
        s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
      filter_upwards [h1, h2, hThetaRel] with z e1 e2 hCoordEq19
      rw [e1, hCoordEq19]
      change evalFieldElement s τ' σ ε ρ (algebraMap L F a) z * _ = _
      rw [e2]
      ring
    have hle := hFact g M hM L F ρ s τ' σ ε m _ hτ' hε hVanish33
      (hFinal43 τ hτ L i y hy F ρ hρ s τ' σ ε hτ' hε hVanish33) hc
    have hr := hLoc g M L s τ' σ ε y a κ b₀ _ ha hb₀ hε hκ (hFinLogNormNonneg τ' hτ') (hm s).2.ne hle
    rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr hr

theorem combined_level_bound_of_algebraicity : ThetaHeightBoundFromData := by
  intro L R N δ b hIn hR hAlg g
  obtain ⟨hL, h₁⟩ := hIn g
  refine ⟨Nat.mul_pos hL (hR g), fun M hM hMDvd d => ?_⟩
  have hdvd : L g ∣ M := (dvd_mul_right _ _).trans hMDvd
  have hrel : R g ∣ M := (dvd_mul_left _ _).trans hMDvd
  obtain ⟨hN₁, hb₀, hbBound, hFinLogNormNonneg, hLocalCond, hBoundedRatios, hFinal43⟩ := h₁ M hM hdvd
  have hloc := local_height_bounds_at_level hM hN₁ hb₀ hFinLogNormNonneg hLocalCond hBoundedRatios hFinal43
  have hN : 0 < N g M * (δ g M).factorial ^ (4 * g) :=
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos _) _)
  have hb : 0 < (2 * Real.pi) ^ g * Real.sqrt (b g M) :=
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀)
  intro τ hτ K _ _ i y hd hy hζ hLevelStruct F _ _ ρ hρ m hm
  obtain ⟨K₁, _, _, _, i₁, hi₁, -, hEmbedCompat⟩ := hbBound τ hτ K i y hy hζ hLevelStruct
  have hclosed : ∀ k : thetaFunctionField hM ρ, IsAlgebraic K k →
      k ∈ Set.range (algebraMap K (thetaFunctionField hM ρ)) :=
    hAlg g M hM hrel τ hτ K i y hy hLevelStruct hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, hPhiSpec, hRhoCompat, hcomp⟩ :=
    baseChange_thetaModel g M hM τ K i K₁ i₁ F ρ hτ hi₁ hρ hLevelStruct hclosed
  obtain ⟨m', hm', hle⟩ := relHeight_baseChange_of_parts rel_height_base_change_of_parts
    differential_model_base_change sum_embeddings_baseChange
    (finLogNormSum_baseChange finLogNorm_base_change_scale local_sum_base_change)
    g K K₁ (thetaFunctionField hM ρ) (thetaFunctionField hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : isScaledEmbedding i₁ (thetaConstant M τ) (algebraMap K K₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : K₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap K K₁ ζ, hζ.map_of_injective (algebraMap K K₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, hLocBound⟩ :=
    hloc τ hτ K₁ i₁ _ hy₁ hζ₁ hRhoCompat F₁ ρ₁ hPhiSpec (hEmbedCompat F₁ ρ₁ hPhiSpec) m' hm'
  have key := log_height_bound_assembly g K₁ _ m' (ThetaCharacteristic g M) _ a _ _ hy0 ha hN hb
    hfin hLocBound
  rw [log_height_scales_by_degree K K₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank K K₁ := Nat.cast_pos.mpr Module.finrank_pos
  have hFinrankEq : (Module.finrank ℚ K₁ : ℝ) = d * Module.finrank K K₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ K K₁]
    push_cast
    ring
  apply ereal_le_of_mul_le hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [hFinrankEq, thetaHeightConstant]
  ring

end ArithmeticCore.AbelianHeights2
