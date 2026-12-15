/- Reading edition
Assembles period cell, quasi-periodicity and area inputs into an archimedean norm bound,
uses it to build regular models, and combines existence with finiteness to give finite
heights.
-/

module
public import P.AbelianHeights.T.TwistedThetaModelInterfaces
public import P.AbelianHeights.T.ThetaModelFaltingsHeightFiniteness
public import P.AbelianHeights.H.HeightAndThetaIdealStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

theorem archimedean_norm_bound_of_inputs (h₁ : periodCellMeasurable) (h₂ : areaFormulaInequality)
    (h₃ : periodCellFundamentalDomain) (h₄ : thetaQuasiPeriodicity) (h₅ : fiberComparisonFromPeriodicity)
    (h₆ : normBoundFromAreaFormula) : archimedeanNormBound :=
  h₆ h₁ h₂ (h₅ h₃ h₄)

theorem regular_model_exists_of_inputs
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ConjugateJacobianNormalization g M hM)
    (hLevelExists : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ComplexAutThetaTransformation g M hM)
    (hIn : thetaModelInputs) (hModelData4 : idealZerosAreThetaPoints) (hPointBound12 : thetaIdealHomogeneous)
    (hNull : baseCoordNotInIdeal) (hZetaExists2 : CyclotomicEmbeddingCompatibility) (hCompat61 : EmbeddingExtendsToComplexAut)
    (hLocalData13 : CharacteristicScalingIsPerm) (hTS : TwistPhaseBasicProperties) (hJacLower : constJacobianNormLowerBound)
    (hPeriodMeasurable : periodCellMeasurable) (hIdealTransfer : conjugateIdealTransfer)
    (hParamTransfer : conjugateParametrizationTransfer) (hK : twistScalarNonzero)
    (hHomogExt : homogeneousModelExtension) (hArchBound7 : archimedeanNormBound) (hGenusZero : genusZeroRegularModel) :
    regularModelExists := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hNF g
  obtain ⟨M₂, hM₂, h₂⟩ := hLevelExists g
  obtain ⟨M₃, hMThreePos, h₃⟩ := hIn g
  obtain ⟨M₄, hMFourPos, h₄⟩ := hModelData4 g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ hTwistData F _ _ ρ hρ => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * M₄, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₄, by ring⟩ hdvd
  have hM4Dvd : M₄ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  have hx0 : ρ (X (zeroCharacteristic hM)) ≠ 0 := by
    intro h
    have hmem : X (zeroCharacteristic hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
    rw [hρ] at hmem
    exact hNull g M hM L i τ hτ hmem
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact hGenusZero M hM L F ρ hx0
  obtain ⟨m₀, hm₀⟩ := h₁ M hM d₁ τ hτ L i y hy hζ F ρ hρ
  obtain ⟨m, -, hmBound, hcoeff, hRecover⟩ := hHomogExt g M hM L F ρ hx0 m₀
  obtain ⟨N₁, δ, b₀, -, hb₀, -, hBound, -, -, hDeltaSpec⟩ := h₃ M hM d₃
  refine ⟨m, fun s => ?_⟩
  obtain ⟨⟨ζ, hZetaSpec⟩, k, hk, hkSpec⟩ := hZetaExists2 M hM L i s hζ
  obtain ⟨σ, hσ⟩ := hLocalData13 g M hM k hk
  obtain ⟨φ, hφ⟩ := hCompat61 L i s
  have hPhiRoot : φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k := by
    rw [← hZetaSpec, hφ]
    exact hkSpec ζ hZetaSpec
  obtain ⟨τ', κ₁, hτ', hconst, hiff⟩ := h₂ M hM d₂ φ k hk hPhiRoot σ hσ τ hτ
  obtain ⟨hrel, hconst'⟩ := hIdealTransfer g M L i s φ τ τ' σ (galoisTwistPhase M k) hφ hiff
  obtain ⟨kappa, hKappa⟩ := hy
  have hKer : RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ (galoisTwistPhase M k) :=
    hρ.trans hrel
  have hConst := hconst' y kappa κ₁ hKappa hconst
  have hε : ∀ c, ‖galoisTwistPhase M k c‖ = 1 := (hTS g M hM k).1
  have hd₀ := hm₀ s k hk hkSpec σ hσ τ' (κ₁ * φ kappa) hτ' hKer hConst
  have hfd : modelJacobianFunction hM m s τ' σ (galoisTwistPhase M k) =
      modelJacobianFunction hM m₀ s τ' σ (galoisTwistPhase M k) := by
    funext z
    simp only [modelJacobianFunction, ← hmBound, ← hcoeff]
  have hd : ∀ᵐ z, modelJacobianFunction hM m s τ' σ (galoisTwistPhase M k) z =
      (κ₁ * φ kappa) ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
    rw [hfd]
    exact hd₀
  have hκ : κ₁ * φ kappa ≠ 0 :=
    hK g M τ' σ (galoisTwistPhase M k) (s ∘ y) (κ₁ * φ kappa) b₀ hb₀ hε (hBound τ' hτ') hConst
  have hc : (κ₁ * φ kappa) ^ 2 * (2 * Real.pi * Complex.I) ^ g ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ hκ) (pow_ne_zero _ ?_)
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · have hsep := hDeltaSpec τ hτ L i y ⟨kappa, hKappa⟩ F ρ hρ s τ' σ (galoisTwistPhase M k) hτ' hε hKer
    have hMain := hJacLower g M hM L F ρ s τ' σ (galoisTwistPhase M k) m _ hτ' hε hKer hsep hd
    refine lt_of_lt_of_le ?_ hMain
    have hDetPos : 0 < (τ'.map Complex.im).det := hτ'.2.det_pos
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hDetPos).ne' (pow_ne_zero _ ?_)
    exact ENNReal.coe_ne_zero.mpr (nnnorm_ne_zero_iff.mpr hc)
  · have hε0 : ∀ c, galoisTwistPhase M k c ≠ 0 := fun c h => by
      have h1 := hε c
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have hTransform9 := hParamTransfer g M L i s φ τ τ' σ (galoisTwistPhase M k) hε0 hφ hTwistData hiff
      (fun p hp hP => h₄ M hM hM4Dvd τ' hτ' p hp hP) F ρ hρ
    have hhom : ∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ := by
      intro P hP d
      rw [hρ] at hP ⊢
      exact hPointBound12 g M hg L i τ hτ P hP d
    have hle := hArchBound7 g M hM L F ρ s τ' σ (galoisTwistPhase M k) m _ hτ' hε hKer hhom hTransform9 hRecover hd
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (hPeriodMeasurable g τ' M hτ').2)

theorem regular_model_finite_height (hR : regularModelExists) (hH : relHeightFiniteStatement) :
    regularModelFiniteHeight := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hR g
  obtain ⟨M₂, hM₂, h₂⟩ := hH g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hTwistData F _ _ ρ hρ => ?_⟩
  obtain ⟨m, hm⟩ := h₁ M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) τ hτ L i y hy hζ hTwistData F ρ hρ
  exact ⟨m, hm, h₂ M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) τ hτ L i y hy hζ hTwistData F ρ hρ m hm⟩

end ArithmeticCore.AbelianHeights2
