/- Reading edition
Proves by induction on genus that weighted homogeneous forms whose twisted theta
conjugates all satisfy growth bounds must vanish on theta coordinates, using modular
transformation norm identities.
-/

module
public import P.AbelianHeights.T.ThetaModularFormVanishingRoadmap

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

private def forallConjugatesVanishing (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (thetaFrameWeight g M) k →
    (∀ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      hasFourierOrderAtLeast g L (ρ * k) (fun τ => aeval (twistedFrameCoordinates σ ζ τ) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → aeval (thetaFrameCoordinates M τ) G = 0

private abbrev CharTwist (g M : ℕ) : Type :=
  {p : (ThetaCharacteristic g M ≃ ThetaCharacteristic g M) × (ThetaCharacteristic g M → ℂ) //
    ∀ c, p.2 c ^ (8 * M ^ 2) = 1}

private theorem twistedTheta_refl_one {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    twistedFrameCoordinates (Equiv.refl (ThetaCharacteristic g M)) (fun _ => 1) τ = thetaFrameCoordinates M τ := by
  funext x
  cases x <;> simp [twistedFrameCoordinates, thetaFrameCoordinates]

private theorem growthBound_mono {g L : ℕ} {t t' : ℝ}
    {F : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : t' ≤ t) (hF : hasFourierOrderAtLeast g L t F) :
    hasFourierOrderAtLeast g L t' F := by
  obtain ⟨a, ha, hs⟩ := hF
  exact ⟨a, fun T hT => ⟨(ha T hT).1, h.trans (ha T hT).2⟩, hs⟩

private theorem rename_inl_weightedHomogeneous {g M k : ℕ}
    {G : MvPolynomial (ThetaCharacteristic g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : ThetaCharacteristic g M → ThetaCharacteristic g M ⊕ Frame g M) G).IsWeightedHomogeneous
      (thetaFrameWeight g M) k := by
  rw [← G.support_sum_monomial_coeff, map_sum]
  simp_rw [rename_monomial]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
  simp [thetaFrameWeight]

private theorem vanishing_of_conjugate_vanishing {g M L : ℕ} {ρ : ℝ} (h : forallConjugatesVanishing g M L ρ) :
    homogeneousVanishingAtLevel g M L ρ := by
  intro k G hk hG hConjVanish τ hτ
  have e : ∀ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ),
      (fun τ => aeval (twistedFrameCoordinates σ ζ τ)
        (rename (Sum.inl : ThetaCharacteristic g M → ThetaCharacteristic g M ⊕ Frame g M) G)) =
        fun τ => eval (fun c => ζ c * thetaConstant M τ (σ c)) G := by
    intro σ ζ
    funext τ
    rw [aeval_rename]
    rfl
  have hWitness := h k _ hk (rename_inl_weightedHomogeneous hG)
    (fun σ ζ hζ => by rw [e σ ζ]; exact hConjVanish σ ζ hζ) τ hτ
  rw [aeval_rename] at hWitness
  exact hWitness

private theorem conjugateVanishing_genus_zero {M L : ℕ} : forallConjugatesVanishing 0 M L 1 := by
  intro k G hk _ hConjVanish τ hτ
  obtain ⟨a, ha, hsum⟩ := hConjVanish (Equiv.refl _) (fun _ => 1) (fun _ => one_pow _)
  have hz : ∀ T, a T = 0 := by
    intro T
    by_contra hT
    have ht := (ha T hT).2
    simp only [indexTrace, Finset.univ_eq_empty, Finset.sum_empty, Int.cast_zero,
      one_mul] at ht
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h0 : HasSum (fun T : SymmetricIndex 0 → ℤ => a T *
      exp (2 * Real.pi * I * (∑ p : SymmetricIndex 0, (T p : ℂ) * τ p.1.1 p.1.2) / L)) 0 := by
    simp [hz]
  have hWitness : aeval (twistedFrameCoordinates (Equiv.refl _) (fun _ => 1) τ) G = 0 := (hsum τ hτ).unique h0
  rwa [twistedTheta_refl_one] at hWitness

private theorem finite_charTwist {g M : ℕ} (hM : 0 < M) : Finite (CharTwist g M) := by
  have hn : 0 < 8 * M ^ 2 := by positivity
  let e : CharTwist g M → (ThetaCharacteristic g M ≃ ThetaCharacteristic g M) ×
      (ThetaCharacteristic g M → (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset) :=
    fun p => (p.1.1, fun c => ⟨p.1.2 c, by
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]; exact p.2 c⟩)
  refine Finite.of_injective e ?_
  rintro ⟨⟨σ, ζ⟩, hζ⟩ ⟨⟨σ', ζ'⟩, hζ'⟩ hEq
  simp only [e, Prod.mk.injEq] at hEq
  obtain ⟨h1, h2⟩ := hEq
  subst h1
  have : ζ = ζ' := funext fun c => congrArg Subtype.val (congrFun h2 c)
  subst this
  rfl

private theorem modular_transform_norm_eq (hReduction40 : symplecticActionWellDefined2) (hI : imDetTransformationLaw) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) {h : ℂ}
    (hh : h ^ 2 = (symplecticDenominator γ τ).det) {k : ℕ} {x y : ℂ} (hxy : x = h ^ k * y) :
    ‖x‖ * ((symplecticAction2 γ τ).map Complex.im).det ^ ((k : ℝ) / 4) =
      ‖y‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4) := by
  have hd : (symplecticDenominator γ τ).det ≠ 0 :=
    (hReduction40 g γ hγ τ hτ).1.ne_zero
  have hHNeZero : h ≠ 0 := by
    rintro rfl
    exact hd (by rw [← hh]; ring)
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr hHNeZero
  have hnd : ‖(symplecticDenominator γ τ).det‖ = ‖h‖ ^ 2 := by rw [← hh, norm_pow]
  have hY : 0 ≤ (τ.map Complex.im).det := hτ.2.det_pos.le
  have hNormPow : ((‖h‖ ^ 2) ^ 2) ^ ((k : ℝ) / 4) = ‖h‖ ^ k := by
    rw [← pow_mul, ← Real.rpow_natCast (‖h‖) (2 * 2), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast (‖h‖) k]
    congr 1
    push_cast
    ring
  rw [hI g γ hγ τ hτ, hnd, hxy, norm_mul, norm_pow, Real.div_rpow hY (by positivity), hNormPow]
  field_simp

private theorem conjugateVanishing_succ (hSymplectic3 : weightedPolynomialTransformationLaw) (hGenerate2 : twistedPolynomialContinuity)
    (hReduction40 : symplecticActionWellDefined2) (hI : imDetTransformationLaw) (hR : siegelReductionExists)
    (hMax : maxModulusAttained)
    (hBaseLemma : maximumVanishingCriterion) (hStepLemma2 : cuspDecayInduction) {g M L : ℕ} (hM2 : 2 ∣ M)
    (hMPos10 : 0 < M) (hLPos14 : 0 < L) {ρ' : ℝ} (hPrevStep : homogeneousVanishingAtLevel g M L ρ') :
    ∃ ρ, forallConjugatesVanishing (g + 1) M L ρ := by
  obtain ⟨hExists, hs⟩ := hStepLemma2 g M L hM2 hMPos10 hLPos14 ρ' hPrevStep
  obtain ⟨c, hc, hBound⟩ := hR (g + 1)
  obtain ⟨ρ₀, h₀⟩ := hBaseLemma (g + 1) L c hLPos14 hc
  refine ⟨max hExists ρ₀, fun k G hk hG hConjVanish τ hτ => ?_⟩
  have hkNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hInvariant : ∀ (σ : ThetaCharacteristic (g + 1) M ≃ ThetaCharacteristic (g + 1) M)
      (ζ : ThetaCharacteristic (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      hasFourierOrderAtLeast (g + 1) L (hExists * k) (fun τ => aeval (twistedFrameCoordinates σ ζ τ) G) :=
    fun σ ζ hζ => growthBound_mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hkNonneg) (hConjVanish σ ζ hζ)
  have := finite_charTwist (g := g + 1) hMPos10
  let j₀ : CharTwist (g + 1) M := ⟨(Equiv.refl _, fun _ => 1), fun _ => one_pow _⟩
  have : Nonempty (CharTwist (g + 1) M) := ⟨j₀⟩
  let F : CharTwist (g + 1) M → Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ :=
    fun i τ => aeval (twistedFrameCoordinates i.1.1 i.1.2 τ) G
  obtain ⟨i, τ₀, hTau, hMaxPoint, hmax⟩ := hMax (g + 1) c ((k : ℝ) / 4) (CharTwist (g + 1) M) F hc
    (by positivity) hBound (fun i => hGenerate2 _ _ _ _ _)
    (fun γ hγ i => by
      obtain ⟨σ', ζ', hζ', hT⟩ := hSymplectic3 (g + 1) M hM2 hMPos10 γ hγ i.1.1 i.1.2 i.2
      refine ⟨⟨(σ', ζ'), hζ'⟩, fun τ hτ => ?_⟩
      obtain ⟨h, hh, hG'⟩ := hT τ hτ
      exact modular_transform_norm_eq hReduction40 hI hγ hτ hh (hG' k G hG))
    (fun ε hε => by
      obtain ⟨R, hR'⟩ := hs c hc k G hk hG hInvariant ε hε
      exact ⟨R, fun i τ hτ hTauBound5 hRest => hR' i.1.1 i.1.2 i.2 τ hτ hTauBound5 hRest⟩)
  have hFZero : F i τ₀ = 0 :=
    h₀ k (F i) τ₀ hk (growthBound_mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hkNonneg) (hConjVanish i.1.1 i.1.2 i.2)) hTau hMaxPoint
      (fun τ hτ => hmax i τ hτ)
  have hle := hmax j₀ τ hτ
  rw [hFZero, norm_zero, zero_mul] at hle
  have hpos : 0 < (τ.map Complex.im).det ^ ((k : ℝ) / 4) :=
    Real.rpow_pos_of_pos hτ.2.det_pos _
  have hn : ‖F j₀ τ‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (F j₀ τ)]) (norm_nonneg _)
  have hWitness := norm_eq_zero.mp hn
  simpa [F, j₀, twistedTheta_refl_one] using hWitness

theorem conjugate_vanishing_all_genus : weightedVanishingAssembly := by
  intro hSymplectic3 hGenerate2 hReduction40 hI hR hMax hBaseLemma hStepLemma2 g M hM2 hMPos10 L hLPos14
  have key : ∀ g : ℕ, ∃ ρ, forallConjugatesVanishing g M L ρ := by
    intro g
    induction g with
    | zero => exact ⟨1, conjugateVanishing_genus_zero⟩
    | succ g ih =>
      obtain ⟨ρ', h'⟩ := ih
      exact conjugateVanishing_succ hSymplectic3 hGenerate2 hReduction40 hI hR hMax hBaseLemma hStepLemma2 hM2 hMPos10 hLPos14
        (vanishing_of_conjugate_vanishing h')
  obtain ⟨ρ, hρ⟩ := key g
  exact ⟨ρ, fun k G hk hG hConjVanish => hρ k G hk hG hConjVanish⟩

end ArithmeticCore.AbelianHeights2
