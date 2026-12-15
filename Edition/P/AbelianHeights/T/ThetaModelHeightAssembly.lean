/- Reading edition
Combines a theta form ideal bound with archimedean local estimates and theta null lower
bounds to bound the form ideal height in terms of the logarithmic height of theta
coordinates.
-/

module

public import P.AbelianHeights.H.HeightProofStatementsAndReductions
import P.AbelianHeights.T.ThetaFunctionNonvanishing
import P.AbelianHeights.M.ModelJacobianFormScaling
import P.AbelianHeights.L.L2QuotientEntireness
import P.AbelianHeights.P.PeriodicThetaJacobianQuotients
import P.AbelianHeights.P.PeriodicQuotientConstancy
import P.AbelianHeights.I.ImportedTopFormProportionality
import P.AbelianHeights.T.ThetaFunctionFieldEvaluationPart2
import P.AbelianHeights.T.ThetaEvaluationOfScalarsAlmostEverywhere
import P.AbelianHeights.A.ArchimedeanThetaLogBound
import P.AbelianHeights.T.ThetaModelBaseChange
import P.AbelianHeights.H.HeightBaseChangeScaling
import P.AbelianHeights.D.DifferentialModelBaseChange

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2

open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module Height FaltingsHeightBounds
open scoped Nat

private theorem theta_form_height_bound (hCore7 : thetaFormIdealBound) (hReduction50 : heightBoundOfLocalArchBounds)
    {g M : ℕ} (hM : 0 < M) {N₁ δ : ℕ} {b₀ : ℝ}
    (hN₁ : 0 < N₁) (hb₀ : 0 < b₀) (hBaseBound13 : thetaNullDetLowerBound g M b₀)
    (hConstRational : constantFunctionsRational g M hM) (hUniformDeg : uniformDegreeBound g M hM δ)
    (hSeparates4 : thetaCoordsSeparatePoints g M hM) (hAlg : AlgebraicElementsAreRational g M hM)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : sourceSiegel τ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : ThetaCharacteristic g M → L) (hy : isScaledEmbedding i (thetaConstant M τ) y)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) (hLevelStruct : thetaIdealDefinedOver L i τ M)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (hρ : isThetaRealization L i τ M F ρ) (hnorm : hasNormalizedRefForm hM ρ y N₁)
    (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (hm : m.Regular2) (hAdmissible60 : formIdealNonzero m) :
    formIdealHeightBound m (2 * logHeight y / finrank ℚ L + Real.log ((N₁ * δ ! ^ (6 * g) : ℕ) : ℝ) -
      Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀)) := by
  have hFact3 := theta_not_identically_zero
  have hFact5 := jacobian_scales_with_form
  have hFact4 := jacobian_const_of_quotient l2_quotient_entire
    jacobian_periodic_quotient
  have hFact2 := imported_top_form_assembly
  have hFact := const_jacobian_norm_lower_bound
  have hPrimary := eval_algebraMap_ae
  have hAuxCopy := archimedean_log_bound
  have hy0 : y ≠ 0 := by
    rintro rfl
    obtain ⟨hyLeft, hyRight⟩ := hy
    have h0 : ∀ c, thetaConstant M τ c = 0 := fun c => by
      have := congrFun hyRight c
      simpa using this
    have h := hBaseBound13 τ hτ
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  obtain ⟨m₀, hBI, hs⟩ := hnorm
  have hRhoXNe : ρ (X (zeroCharacteristic hM)) ≠ 0 := by
    intro h0
    have hmem : X (zeroCharacteristic hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h0
    rw [show RingHom.ker ρ = thetaRelationIdeal L i τ M from hρ] at hmem
    obtain ⟨z, hz⟩ := hFact3 g M τ hτ (zeroCharacteristic hM)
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
    have h := hBaseBound13 τ' hτ'
    simp only [h0, norm_zero, Real.iSup_const_zero] at h
    norm_num at h
    linarith
  have hTwoPiINe : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  obtain ⟨τ', σ, ε, κ, hτ', hε, hVanish33, hκ, hThetaRel⟩ := hs i
  obtain ⟨a, ha, haSpec⟩ := hFact2 hFact5 hFact4 g M hM L F ρ i τ' σ ε m m₀
    (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) hτ' hε hVanish33
    (hSeparates4 τ hτ L i y hy F ρ hρ i τ' σ ε hτ' hε hVanish33)
    (hConstRational τ hτ L i y hy hζ hLevelStruct F ρ hρ i τ' σ ε hτ' hε hVanish33)
    (mul_ne_zero (pow_ne_zero _ (hMainClaim hτ' hε hκ)) (pow_ne_zero _ hTwoPiINe)) hThetaRel hm
  have hN : 0 < N₁ * δ ! ^ (6 * g) := Nat.mul_pos hN₁ (pow_pos (Nat.factorial_pos _) _)
  have hb : 0 < (2 * Real.pi) ^ g * Real.sqrt b₀ :=
    mul_pos (pow_pos (by positivity) _) (Real.sqrt_pos.mpr hb₀)
  have hMainBound := hCore7 g M hM L y F ρ m m₀ a N₁ δ hRhoXNe hy0 hN₁ hBI
    (hUniformDeg τ hτ L i y hy F ρ hρ) haSpec (hAlg τ hτ L i y hy hLevelStruct hζ F ρ hρ)
  refine hReduction50 g L (thetaFunctionField hM ρ) (ThetaCharacteristic g M) m y a (N₁ * δ ! ^ (6 * g)) _
    hy0 ha hN hb hm hAdmissible60 hMainBound fun s => ?_
  obtain ⟨τ', σ, ε, κ, hτ', hε, hVanish33, hκ, hThetaRel⟩ := hs s
  have h1 := hFact5 g M hM L F ρ s τ' σ ε m m₀ (algebraMap L _ a) hτ' hε hVanish33 haSpec
  have h2 := hPrimary g M L F ρ s τ' σ ε hτ' hε hVanish33 a
  have hc : ∀ᵐ z, modelJacobianFunction hM m s τ' σ ε z = s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
    filter_upwards [h1, h2, hThetaRel] with z e1 e2 hCoordEq19
    rw [e1, hCoordEq19]
    change evalFieldElement s τ' σ ε ρ (algebraMap L F a) z * _ = _
    rw [e2]
    ring
  have hle := hFact g M hM L F ρ s τ' σ ε m _ hτ' hε hVanish33
    (hSeparates4 τ hτ L i y hy F ρ hρ s τ' σ ε hτ' hε hVanish33) hc
  have hr := hAuxCopy g M L s τ' σ ε y a κ b₀ _ ha hb₀ hε hκ (hBaseBound13 τ' hτ') (hm s).2.ne hle
  linarith

public theorem theta_height_assembly : thetaHeightAssembly := by
  intro hCore7 hReduction50 hMainStep L R N δ b hIn hR hAlg g
  obtain ⟨hL, h₁⟩ := hIn g
  refine ⟨Nat.mul_pos hL (hR g),
    fun M hM hMDvd τ hτ K _ _ i y hy hζ hLevelStruct F _ _ ρ hρ m hm hAdmissible60 => ?_⟩
  have hdvd : L g ∣ M := (dvd_mul_right _ _).trans hMDvd
  have hrel : R g ∣ M := (dvd_mul_left _ _).trans hMDvd
  obtain ⟨hN₁, hb₀, hbBound, hBaseBound13, hConstRational, hUniformDeg, hSeparates4⟩ := h₁ M hM hdvd
  obtain ⟨K₁, _, _, _, i₁, hi₁, -, hEmbedCompat⟩ := hbBound τ hτ K i y hy hζ hLevelStruct
  have hclosed := hAlg g M hM hrel τ hτ K i y hy hLevelStruct hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, ψ, hPsiProp, hRhoProp, hcomp⟩ :=
    baseChange_thetaModel g M hM τ K i K₁ i₁ F ρ hτ hi₁ hρ hLevelStruct hclosed
  obtain ⟨m', hmRel, hcoeff, hmBound⟩ := differential_model_base_change g K K₁ _ _ ψ hcomp m
  have hm' : m'.Regular2 := fun s => by
    rw [hmBound s]
    exact hm _
  obtain ⟨hiff, hTransfer⟩ := hMainStep g K K₁ _ _ ψ m m' hcomp hmRel hcoeff hmBound
  have hy₁ : isScaledEmbedding i₁ (thetaConstant M τ) (algebraMap K K₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : K₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap K K₁ ζ, hζ.map_of_injective (algebraMap K K₁).injective⟩
  have key := theta_form_height_bound hCore7 hReduction50 hM hN₁ hb₀ hBaseBound13 hConstRational hUniformDeg hSeparates4
    (hAlg g M hM hrel) τ hτ K₁ i₁ _ hy₁ hζ₁ hRhoProp F₁ ρ₁ hPsiProp (hEmbedCompat F₁ ρ₁ hPsiProp) m' hm'
    (hiff.mpr hAdmissible60)
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hn : (0 : ℝ) < finrank K K₁ := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 2 * logHeight (algebraMap K K₁ ∘ y) / finrank ℚ K₁ +
      Real.log ((N g M * (δ g M)! ^ (6 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)) =
      2 * logHeight y / finrank ℚ K + (Real.log ((N g M * (δ g M)! ^ (6 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M))) := by
    rw [log_height_scales_by_degree K K₁ _ y, ← Module.finrank_mul_finrank ℚ K K₁]
    push_cast
    field_simp
    ring
  exact hTransfer _ (hH ▸ key)

end ArithmeticCore.AbelianHeights2.Neron2
