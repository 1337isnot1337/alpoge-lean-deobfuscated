/- Reading edition
Combines finite-place and archimedean estimates to give uniform local height bounds for
theta coordinates over number fields, together with a logarithmic-derivative denominator
bound and a cancellation lemma for extended reals.
-/

module
public import P.AbelianHeights.T.ThetaModelArchimedeanAndLocalInputs
public import P.AbelianHeights.D.DerivationDenominatorReductionChain
public import P.AbelianHeights.T.TameExtensionDerivationBounds
public import P.AbelianHeights.P.PrimeDegreeLogDerivationBounds
public import P.AbelianHeights.H.HenselianPrimeDegreeValuationBases
public import P.AbelianHeights.T.TameExtensionDerivationBound
public import P.AbelianHeights.T.ThetaChartsAndFiniteLogNormBounds
public import P.AbelianHeights.H.HeightBaseChangeAndDiscriminants
public import P.AbelianHeights.T.ThetaFunctionFieldDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module

theorem exists_place_height_bounds (hIn : thetaModelInputs) (hThetaNonvanish2 : thetaFunctionNonvanishing)
    (hJacobianScale : jacobianScalesWithForm) (hCombined5 : regularJacobianConstAe)
    (hBaseAux2 : rationalMultipleOfJacobian) (hGE : gaussValuationExists) (hStepInput2 : projectiveCoordNormalization)
    (hCombinedInput2 : dlogDenominatorBound) (hAuxInput16 : LogNormBoundDescendsInTower) (hStepAux19 : formInScalarMultiple)
    (hFpCriterion : finitePlaceBoundOfInputs) (hFieldInput10 : LocalLogNormBoundViaExtension) (hLe6 : constJacobianNormLowerBound)
    (hEvalAlgebraMap : evalAlgebraMapAe) (hArchLogBound : archimedeanLogBound) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
      normalizedRefAfterQuarticExt g M hM N₁ ∧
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
                  Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.finLogNorm2 w) ∧
              ∀ s : L →+* ℂ, ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s) := by
  obtain ⟨M₁, hM₁, h₁⟩ := hIn g
  refine ⟨M₁, hM₁, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, δ, b₀, hN₁, hb₀, hGridEval, hDeltaSpec, hbSpec, hNBound, hFinal⟩ := h₁ M hM hdvd
  refine ⟨N₁ * δ.factorial ^ (4 * g), (2 * Real.pi) ^ g * Real.sqrt b₀, N₁,
    Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos δ) _),
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀), hGridEval,
    fun τ hτ L _ _ i y hy hζ hLevelStruct F _ _ ρ hρ hnorm m hm => ?_⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    obtain ⟨hyLeft, hyRight⟩ := hy
    have h0 : ∀ c, thetaConstant M τ c = 0 := fun c => by
      have := congrFun hyRight c
      simpa using this
    have h := hDeltaSpec τ hτ
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  obtain ⟨m₀, hBI, hs⟩ := hnorm
  have hRhoXNe : ρ (X (zeroCharacteristic hM)) ≠ 0 := by
    intro h0
    have hmem : X (zeroCharacteristic hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h0
    rw [show RingHom.ker ρ = thetaRelationIdeal L i τ M from hρ] at hmem
    obtain ⟨z, hz⟩ := hThetaNonvanish2 g M τ hτ (zeroCharacteristic hM)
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
    have h := hDeltaSpec τ' hτ'
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  have hTwoPiINe : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨τ', σ, ε, κ, hτ', hε, hVanish33, hκ, hThetaRel⟩ := hs i
  obtain ⟨a, ha, haSpec⟩ := hBaseAux2 hJacobianScale hCombined5 g M hM L F ρ i τ' σ ε m m₀
    (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) hτ' hε hVanish33
    (hFinal τ hτ L i y hy F ρ hρ i τ' σ ε hτ' hε hVanish33)
    (hbSpec τ hτ L i y hy hζ hLevelStruct F ρ hρ i τ' σ ε hτ' hε hVanish33)
    (mul_ne_zero (pow_ne_zero _ (hMainClaim hτ' hε hκ)) (pow_ne_zero _ hTwoPiINe)) hThetaRel hm
  refine ⟨hy0, a, ha, fun w => ?_, fun s => ?_⟩
  · have hfp := hFpCriterion hGE hStepInput2 hCombinedInput2 hAuxInput16 hStepAux19 g M hM L y F ρ m m₀ a N₁ δ hRhoXNe hy0 ha hN₁ hBI
      (hNBound τ hτ L i y hy F ρ hρ) haSpec w
    apply hFieldInput10 g L _ m w
    intro L' _ _ _ K' _ _ _ _ _ _ w' hinj hadj hAdjSpec
    obtain ⟨O, h1, h2, -, h4⟩ := hfp L' K' w' hinj hadj hAdjSpec
    exact ⟨O, h1, h2, h4⟩
  · obtain ⟨τ', σ, ε, κ, hτ', hε, hVanish33, hκ, hThetaRel⟩ := hs s
    have h1 := hJacobianScale g M hM L F ρ s τ' σ ε m m₀ (algebraMap L _ a) hτ' hε hVanish33 haSpec
    have h2 := hEvalAlgebraMap g M L F ρ s τ' σ ε hτ' hε hVanish33 a
    have hc : ∀ᵐ z, modelJacobianFunction hM m s τ' σ ε z = s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
      filter_upwards [h1, h2, hThetaRel] with z e1 e2 hCoordEq19
      rw [e1, hCoordEq19]
      change evalFieldElement s τ' σ ε ρ (algebraMap L F a) z * _ = _
      rw [e2]
      ring
    have hle := hLe6 g M hM L F ρ s τ' σ ε m _ hτ' hε hVanish33
      (hFinal τ hτ L i y hy F ρ hρ s τ' σ ε hτ' hε hVanish33) hc
    have hr := hArchLogBound g M L s τ' σ ε y a κ b₀ _ ha hb₀ hε hκ (hDeltaSpec τ' hτ') (hm s).2.ne hle
    rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr hr

theorem dlog_denominator_bound (hInit5 : HenselizationExists)
    (hFirstStep4 : HenselizationExistsReduces) (hSecondStep4 : HenselizationGivesBound)
    (hLeft3 : NoConflictingHenselianValuations) (hCombine3 : NoConflictGivesUniqueness)
    (hAux21 : DVRUpwardClosed) (hLiftPrime : UniquenessGivesHenselianUpward)
    (hThird6 : UpwardClosureGivesTower) (hFourth6 : uniformizerImpliesNormCriterion)
    (hFinalAux6 : HenselianFactsGiveTameGenerators) (hTail9 : henselianPrimeDegreeGenerator)
    (hCombinedInput2 : dlogBoundOfDerivBound) : dlogDenominatorBound :=
  have hU : HenselianValuationUnique := hCombine3 hLeft3
  hCombinedInput2 (derivation_bound_assembly2 (hSecondStep4 (hFirstStep4 hInit5))
    (hThird6 (henselian_dvr_upward_closed hAux21 (hLiftPrime hU)))
    (tame_derivation_bound (hFourth6 hU)
      (tame_derivation_unit_bound (hFinalAux6 hU hAux21 (hLiftPrime hU)))) (log_deriv_bound_of_power_basis (henselian_generator_implication hTail9 hU)))

theorem local_height_bounds (hIn : thetaModelInputs) (hThetaNonvanish2 : thetaFunctionNonvanishing)
    (hJacobianScale : jacobianScalesWithForm) (hL2Entire : l2QuotientEntire)
    (hBoundArg : jacobianPeriodicQuotient) (hCombined5 : jacobianConstOfQuotient)
    (hBaseAux2 : rationalMultipleOfJacobian) (hGE : gaussValuationExists) (hStepInput2 : projectiveCoordNormalization)
    (hDlogDenom : dlogDenominatorBound) (hAuxInput16 : LogNormBoundDescendsInTower)
    (hStepAux19 : formInScalarMultiple) (hFpCriterion : finitePlaceBoundOfInputs) (hFieldInput10 : LocalLogNormBoundViaExtension)
    (hLe6 : constJacobianNormLowerBound) (hEvalAlgebraMap : evalAlgebraMapAe) (hArchLogBound : archimedeanLogBound) :
    localHeightBounds := by
  intro g
  obtain ⟨M₀, hMSpec, h⟩ := exists_place_height_bounds hIn hThetaNonvanish2 hJacobianScale (hCombined5 hL2Entire hBoundArg) hBaseAux2 hGE hStepInput2
    hDlogDenom hAuxInput16 hStepAux19 hFpCriterion hFieldInput10 hLe6 hEvalAlgebraMap hArchLogBound g
  refine ⟨M₀, hMSpec, fun M hM hdvd => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, -, hloc⟩ := h M hM hdvd
  refine ⟨N, b, N₁, hN, hb, fun τ hτ L _ _ i y hy hζ hLevelStruct F _ _ ρ hρ hnorm m hm => ?_⟩
  obtain ⟨-, a, ha, hfin, hLocBound⟩ := hloc τ hτ L i y hy hζ hLevelStruct F ρ hρ hnorm m hm
  exact ⟨a, ha, hfin, hLocBound⟩

theorem ereal_le_of_mul_le {c r : ℝ} {x : EReal} (hc : 0 < c)
    (h : (c : EReal) * x ≤ ((c * r : ℝ) : EReal)) : x ≤ (r : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top =>
    rw [EReal.coe_mul_top_of_pos hc] at h
    exact absurd h (not_le.mpr (EReal.coe_lt_top _))
  | coe x =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (le_of_mul_le_mul_left h hc)

theorem height_bound_assembly (hIn : thetaModelInputs) (hThetaNonvanish2 : thetaFunctionNonvanishing)
    (hJacobianScale : jacobianScalesWithForm) (hL2Entire : l2QuotientEntire)
    (hBoundArg : jacobianPeriodicQuotient) (hCombined5 : jacobianConstOfQuotient)
    (hBaseAux2 : rationalMultipleOfJacobian) (hGE : gaussValuationExists) (hStepInput2 : projectiveCoordNormalization)
    (hDlogDenom : dlogDenominatorBound) (hAuxInput16 : LogNormBoundDescendsInTower)
    (hStepAux19 : formInScalarMultiple) (hFpCriterion : finitePlaceBoundOfInputs) (hFieldInput10 : LocalLogNormBoundViaExtension)
    (hLe6 : constJacobianNormLowerBound) (hEvalAlgebraMap : evalAlgebraMapAe) (hArchLogBound : archimedeanLogBound)
    (hPrimaryInput : FaltingsHeightFromLocalBounds) (hBaseChange15 : baseChangeThetaModel) (hLogHeightScale : logHeightScalesByDegree)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), AlgebraicElementsAreRational g M hM)
    (hBC : relHeightBaseChange) : formHeightThetaHeightBound := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := exists_place_height_bounds hIn hThetaNonvanish2 hJacobianScale (hCombined5 hL2Entire hBoundArg) hBaseAux2 hGE hStepInput2
    hDlogDenom hAuxInput16 hStepAux19 hFpCriterion hFieldInput10 hLe6 hEvalAlgebraMap hArchLogBound g
  refine ⟨M₁, hM₁, fun M hM hdvd d => ?_⟩
  obtain ⟨N, b, N₁, hN, hb, hGridEval, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ hLevelStruct F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, hLOneSpec⟩ := hGridEval τ hτ L i y hy hζ hLevelStruct
  have hclosed : ∀ k : thetaFunctionField hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (thetaFunctionField hM ρ)) :=
    hAlg g M hM τ hτ L i y hy hLevelStruct hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, hPhiSpec, hRhoSpec, hcomp⟩ := hBaseChange15 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ hLevelStruct hclosed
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
  obtain ⟨hy0, a, ha, hfin, hLocBound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ hRhoSpec F₁ ρ₁ hPhiSpec (hLOneSpec F₁ ρ₁ hPhiSpec) m' hm'
  have key := hPrimaryInput g L₁ _ m' (ThetaCharacteristic g M) _ a N b hy0 ha hN hb hfin hLocBound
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

end ArithmeticCore.AbelianHeights2
