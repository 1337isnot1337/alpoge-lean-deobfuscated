/- Reading edition
Proves cancellation of positive real scalars in extended reals and combines many theta and
model inputs into existence of regular models with finite height and height independence
of the model.
-/

module
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria
public import P.AbelianHeights.R.RegularModelExistenceAndHeight

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Module

private theorem ereal_mul_left_cancel_of_pos {n : ℝ} (hn : 0 < n) {x x' : EReal}
    (h : (n : EReal) * x = (n : EReal) * x') : x = x' := by
  have hinv : ∀ z : EReal, ((n⁻¹ : ℝ) : EReal) * ((n : EReal) * z) = z := fun z => by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hn.ne', EReal.coe_one, one_mul]
  rw [← hinv x, h, hinv]

theorem theta_embedding_data_of_inputs
    (hLevelExists : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → ComplexAutThetaTransformation g M hM)
    (hIn : thetaModelInputs) (hModelData4 : idealZerosAreThetaPoints) (hKernelVanishes : thetaKernelVanishesOnRatios)
    (hZetaExists2 : CyclotomicEmbeddingCompatibility) (hCompat61 : EmbeddingExtendsToComplexAut) (hLocalData13 : CharacteristicScalingIsPerm)
    (hTS : TwistPhaseBasicProperties) (hIdealTransfer : conjugateIdealTransfer)
    (hParamTransfer : conjugateParametrizationTransfer) : thetaEmbeddingDataAtAllEmbeddings := by
  intro g
  obtain ⟨M₂, hM₂, h₂⟩ := hLevelExists g
  obtain ⟨M₃, hM3Pos, h₃⟩ := hIn g
  obtain ⟨M₄, hM4Pos, h₄⟩ := hModelData4 g
  refine ⟨M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ hTwistData F _ _ ρ hρ s => ?_⟩
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₂ * M₄, by ring⟩ hdvd
  have hM4Dvd : M₄ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  obtain ⟨N₁, δ, b₀, -, -, -, -, -, -, hFinal⟩ := h₃ M hM d₃
  obtain ⟨⟨ζ, hZetaSpec⟩, k, hk, hkSpec⟩ := hZetaExists2 M hM L i s hζ
  obtain ⟨σ, hσ⟩ := hLocalData13 g M hM k hk
  obtain ⟨φ, hφ⟩ := hCompat61 L i s
  have hPhiRoot : φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k := by
    rw [← hZetaSpec, hφ]
    exact hkSpec ζ hZetaSpec
  obtain ⟨τ', κ₁, hτ', -, hiff⟩ := h₂ M hM d₂ φ k hk hPhiRoot σ hσ τ hτ
  obtain ⟨hrel, -⟩ := hIdealTransfer g M L i s φ τ τ' σ (galoisTwistPhase M k) hφ hiff
  have hKer : RingHom.ker ρ = thetaRelationIdeal2 L s τ' M σ (galoisTwistPhase M k) :=
    hρ.trans hrel
  have hε : ∀ c, ‖galoisTwistPhase M k c‖ = 1 := (hTS g M hM k).1
  have hε0 : ∀ c, galoisTwistPhase M k c ≠ 0 := fun c h => by
    have h1 := hε c
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  exact ⟨τ', σ, galoisTwistPhase M k, hτ', hε, hKer, hKernelVanishes g M hM L i τ F ρ hτ hρ,
    hParamTransfer g M L i s φ τ τ' σ _ hε0 hφ hTwistData hiff (fun p hp hP => h₄ M hM hM4Dvd τ' hτ' p hp hP) F ρ hρ,
    hFinal τ hτ L i y hy F ρ hρ s τ' σ _ hτ' hε hKer⟩

theorem exists_regular_model_height_of_inputs (hLevelFieldBound : levelStructureFieldBound) (hThetaModel : thetaModelOfPeriodMatrix)
    (hIdealOverField : ThetaIdealDefinedOverField) (hFiniteHeight : regularModelFiniteHeight)
    (hHeightIndep : regularThetaHeightIndependent) (hFormsProportional : regularThetaFormsProportional) (hRegularOfTriple : regularOfProportionalTripleForm)
    (hGaloisDescent : regularModelGaloisDescent)
    (hTopFormDescent : topFormModelExistenceDescent) (hBC : relFaltingsHeightBaseChange)
    (hIntegralConst : integralElementsConstant) : existsRegularModelFiniteHeight := by
  intro K _ A hA S hS
  obtain ⟨σ, Ω, hPeriodCond, hPeriodExists⟩ := hA
  obtain ⟨U, t, u, N, hPeriodData2⟩ := hPeriodExists
  obtain ⟨M₁, hM₁, h₁⟩ := hFiniteHeight A.dim
  obtain ⟨M₂, hM₂, h₂⟩ := hHeightIndep A.dim
  obtain ⟨M₃, hM3Pos, h₃⟩ := hFormsProportional A.dim
  obtain ⟨M₄, hM4Pos, h₄⟩ := hRegularOfTriple A.dim
  have hM : 0 < 8 * (M₁ * M₂ * M₃ * M₄) := by positivity
  have hEightDvd3 : 8 ∣ 8 * (M₁ * M₂ * M₃ * M₄) := dvd_mul_right 8 _
  have d₁ : M₁ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₂ * M₃ * M₄, by ring⟩
  have d₂ : M₂ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₃ * M₄, by ring⟩
  have d₃ : M₃ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₂ * M₄, by ring⟩
  have hM4Dvd : M₄ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₂ * M₃, by ring⟩
  obtain ⟨D, -, hL⟩ := hLevelFieldBound _ hM hEightDvd3 A.dim (finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, hLFinite, -, hi, hy, hζ, hLevelCond, -⟩ :=
    hL K A σ Ω S rfl rfl hPeriodCond ⟨U, t, u, N, hPeriodData2⟩ hS
  obtain ⟨F, _, _, ρ, φ, hρ, hcomp⟩ := hThetaModel _ hM hEightDvd3 K A σ Ω hPeriodCond ⟨U, t, u, N, hPeriodData2⟩ L j i y hi hy hLevelCond
  have hTwistData := hIdealOverField _ hM hEightDvd3 K A σ Ω U t u N hPeriodCond hPeriodData2 L j i y hi hy hLevelCond
  obtain ⟨m₁, hm₁, r, hr⟩ := h₁ _ hM d₁ Ω hPeriodCond L i y hy hζ hTwistData F ρ hρ
  have hH3 := h₃ _ hM d₃ Ω hPeriodCond L i y hy hζ hTwistData F ρ hρ
  have hH4 := h₄ _ hM hM4Dvd Ω hPeriodCond L i y hy hζ hTwistData F ρ hρ
  obtain ⟨m, hm, m', hm', hCoordBound15, hcf, hCoordMatch2⟩ :=
    hGaloisDescent A.dim K L A.functionField2 _ φ hcomp hH3 hH4 ⟨m₁, hm₁⟩
      (hTopFormDescent A.dim K L A.functionField2 _ φ hcomp ⟨m₁⟩)
  have hh := hBC A.dim K L A.functionField2 _ φ hcomp (hIntegralConst K A) m m' hm hm' hCoordBound15 hcf hCoordMatch2
  have hu := h₂ _ hM d₂ Ω hPeriodCond L i y hy hζ hTwistData F ρ hρ m' m₁ hm' hm₁
  have hn : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨m, hm, r / finrank K L, ereal_mul_left_cancel_of_pos hn ?_⟩
  rw [← hh, hu, hr, ← EReal.coe_mul, mul_div_cancel₀ r hn.ne']

theorem regular_model_height_indep_of_inputs (hLevelFieldBound : levelStructureFieldBound) (hThetaModel : thetaModelOfPeriodMatrix)
    (hIdealOverField : ThetaIdealDefinedOverField) (hHeightIndep : regularThetaHeightIndependent)
    (exists_bounded_coordinates : baseChangeModel) (hBC : relFaltingsHeightBaseChange)
    (hIntegralConst : integralElementsConstant) : regularModelHeightIndependent := by
  intro K _ A hA S hS m m' hm hm'
  obtain ⟨σ, Ω, hPeriodCond, hPeriodExists⟩ := hA
  obtain ⟨U, t, u, N, hPeriodData2⟩ := hPeriodExists
  obtain ⟨M₂, hM₂, h₂⟩ := hHeightIndep A.dim
  have hM : 0 < 8 * M₂ := by positivity
  have hEightDvd3 : 8 ∣ 8 * M₂ := dvd_mul_right 8 _
  have d₂ : M₂ ∣ 8 * M₂ := dvd_mul_left M₂ 8
  obtain ⟨D, -, hL⟩ := hLevelFieldBound _ hM hEightDvd3 A.dim (finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, hLFinite, -, hi, hy, hζ, hLevelCond, -⟩ :=
    hL K A σ Ω S rfl rfl hPeriodCond ⟨U, t, u, N, hPeriodData2⟩ hS
  obtain ⟨F, _, _, ρ, φ, hρ, hcomp⟩ := hThetaModel _ hM hEightDvd3 K A σ Ω hPeriodCond ⟨U, t, u, N, hPeriodData2⟩ L j i y hi hy hLevelCond
  have hTwistData := hIdealOverField _ hM hEightDvd3 K A σ Ω U t u N hPeriodCond hPeriodData2 L j i y hi hy hLevelCond
  obtain ⟨n, hCoordBound15, hcf, hCoordMatch2⟩ := exists_bounded_coordinates A.dim K L A.functionField2 _ φ hcomp m
  obtain ⟨n', hCoordSpec, hCoordBound, hCoordEq⟩ := exists_bounded_coordinates A.dim K L A.functionField2 _ φ hcomp m'
  have hn : ImportedTopFormModel.Regular2 n := fun s => by rw [hCoordMatch2 s]; exact hm _
  have hn' : ImportedTopFormModel.Regular2 n' := fun s => by rw [hCoordEq s]; exact hm' _
  have hh := hBC A.dim K L A.functionField2 _ φ hcomp (hIntegralConst K A) m n hm hn hCoordBound15 hcf hCoordMatch2
  have hh' := hBC A.dim K L A.functionField2 _ φ hcomp (hIntegralConst K A) m' n' hm' hn' hCoordSpec hCoordBound hCoordEq
  have hu := h₂ _ hM d₂ Ω hPeriodCond L i y hy hζ hTwistData F ρ hρ n n' hn hn'
  have hk : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  exact ereal_mul_left_cancel_of_pos hk (by rw [← hh, ← hh', hu])

end ArithmeticCore.AbelianHeights2
