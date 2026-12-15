/- Reading edition
Proves that every integral symplectic matrix permutes level-M theta constants up to roots
of unity and a square root of det(cτ+d), by checking generators and closing under products
and inverses.
-/

module
public import P.AbelianHeights.T.ThetaCharacteristicsAndModularity

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex LogForms2

variable {g : ℕ}

private def PermutesThetaConstants (g M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  ∃ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ),
    (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
    (∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T →
      isCompleteCharacteristicSystem M (T.map σ.toEmbedding)) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∃ h : ℂ, h ^ 2 = (symplecticDenominator γ τ).det ∧
        ∀ c, thetaConstant M (symplecticAction2 γ τ) c = h * ζ c * thetaConstant M τ (σ c)

private lemma permutesThetaConstants_of_formula (hsym : thetaCharacteristicShifts) {M : ℕ} (hM : 0 < M)
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (p q : ThetaCharacteristic g M → Fin g → ℤ)
    (ξ : ThetaCharacteristic g M → ℂ) (hξ : ∀ c, ξ c ^ (8 * M ^ 2) = 1)
    (hinj : ∀ c c', (∀ j, (M : ℤ) ∣ p c j - p c' j) → (∀ j, (M : ℤ) ∣ q c j - q c' j) → c = c')
    (hQuarterPowLe : ∀ c, isQuarterCharacteristic M c → ∀ j, (M : ℤ) ∣ 4 * p c j ∧ (M : ℤ) ∣ 4 * q c j)
    (hParityCriterion : ∀ c c', isQuarterCharacteristic M c → isQuarterCharacteristic M c' →
      (∀ j, (2 : ℤ) ∣ 4 * p c j / M - 4 * p c' j / M) →
      (∀ j, (2 : ℤ) ∣ 4 * q c j / M - 4 * q c' j / M) → quarterCharacteristicParity M c = quarterCharacteristicParity M c')
    (hf : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∃ h : ℂ,
      h ^ 2 = (symplecticDenominator γ τ).det ∧ ∀ c, thetaConstant M (symplecticAction2 γ τ) c =
        h * ξ c * thetaRealCharacteristic τ (fun j => (p c j : ℝ) / M) (fun j => (q c j : ℝ) / M)) :
    PermutesThetaConstants g M γ := by
  let f : ThetaCharacteristic g M → ThetaCharacteristic g M :=
    fun c => (residueVec M hM (p c), residueVec M hM (q c))
  have finj : Function.Injective f := by
    intro c c' hcc
    simp only [f, Prod.mk.injEq] at hcc
    apply hinj
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.1
      simp only [residueVec_coe] at e
      exact Int.ModEq.dvd e.symm
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.2
      simp only [residueVec_coe] at e
      exact Int.ModEq.dvd e.symm
  have hq : ∀ c, isQuarterCharacteristic M c → isQuarterCharacteristic M (f c) := by
    intro c hc j
    obtain ⟨h1, h2⟩ := hQuarterPowLe c hc j
    have e1 := (dvd_four_mod_parity_eq hM h1).1
    have e2 := (dvd_four_mod_parity_eq hM h2).1
    rw [← residueVec_coe hM (p c) j] at e1
    rw [← residueVec_coe hM (q c) j] at e2
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  have hInj : ∀ c c', isQuarterCharacteristic M c → isQuarterCharacteristic M c' →
      quarterCharacteristicParity M (f c) = quarterCharacteristicParity M (f c') → quarterCharacteristicParity M c = quarterCharacteristicParity M c' := by
    intro c c' hc hc' h
    obtain ⟨h1, h2⟩ := (halfChar_eq_iff _ _).mp h
    apply hParityCriterion c c' hc hc'
    · intro j
      have h := h1 j
      have e1 := (dvd_four_mod_parity_eq hM (hQuarterPowLe c hc j).1).2
      have e2 := (dvd_four_mod_parity_eq hM (hQuarterPowLe c' hc' j).1).2
      simp only [f, residueVec_coe] at h
      generalize 4 * (p c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (p c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * p c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * p c' j / (M : ℤ) = B' at e2 ⊢
      omega
    · intro j
      have h := h2 j
      have e1 := (dvd_four_mod_parity_eq hM (hQuarterPowLe c hc j).2).2
      have e2 := (dvd_four_mod_parity_eq hM (hQuarterPowLe c' hc' j).2).2
      simp only [f, residueVec_coe] at h
      generalize 4 * (q c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (q c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * q c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * q c' j / (M : ℤ) = B' at e2 ⊢
      omega
  refine ⟨Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩,
    fun c => ξ c * exp (2 * Real.pi * I * (((fun j => ((p c j % M : ℤ) : ℝ) / M) ⬝ᵥ
      fun j => ((q c j / M : ℤ) : ℝ) : ℝ) : ℂ)), fun c => ?_, fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [mul_pow, hξ, one_mul]
    exact exp_dot_int_pow_eq_one M (fun j => p c j % M) (fun j => q c j / M)
  · have e : T.map (Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩).toEmbedding
        = T.image f := by
      rw [Finset.map_eq_image]
      rfl
    rw [e]
    exact image_preserves_charSystem f finj hq hInj T hT
  · obtain ⟨h, hh, hc⟩ := hf τ hτ
    refine ⟨h, hh, fun c => ?_⟩
    rw [hc, theta_eq_root_mul_reduced hsym hM]
    simp only [mul_assoc]
    rfl

private lemma permutesThetaConstants_one (M : ℕ) : PermutesThetaConstants g M 1 := by
  have hOneBlock : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_pow _, fun T hT => by simpa using hT,
    fun τ _ => ⟨1, ?_, fun c => ?_⟩⟩
  · simp [automorphy_factor_one]
  · simp [symplecticAction2, symplecticNumerator, automorphy_factor_one, hOneBlock, h12]

private lemma permutesThetaConstants_mul (hact : symplecticActionWellDefined2) {M : ℕ}
    {γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h' : PermutesThetaConstants g M γ')
    (h : PermutesThetaConstants g M γ) : PermutesThetaConstants g M (γ' * γ) := by
  obtain ⟨σ', ζ', hζ', ht', hf'⟩ := h'
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  refine ⟨σ'.trans σ, fun c => ζ' c * ζ (σ' c), fun c => by rw [mul_pow, hζ', hζ, one_mul],
    fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [Equiv.trans_toEmbedding, ← Finset.map_map]
    exact ht _ (ht' T hT)
  obtain ⟨hu, hs, hcomp⟩ := hact g γ hγ τ hτ
  obtain ⟨k, hk, hkSpec5⟩ := hf τ hτ
  obtain ⟨k', hk', hK⟩ := hf' _ hs
  refine ⟨k' * k, ?_, fun c => ?_⟩
  · rw [automorphyFactor_mul _ _ _ hu, det_mul, mul_pow, hk', hk]
  · rw [hcomp γ' hγ', hK, hkSpec5, Equiv.trans_apply]
    ring

private lemma permutesThetaConstants_inv (hact : symplecticActionWellDefined2) {M : ℕ} (hM : 0 < M)
    {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hδ : δ ∈ symplecticGroup (Fin g) ℤ) (hAgree4 : γ * δ = 1) (h : PermutesThetaConstants g M γ) :
    PermutesThetaConstants g M δ := by
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  have hZetaNe : ∀ c, ζ c ≠ 0 := by
    intro c h0
    have := hζ c
    rw [h0, zero_pow (by positivity)] at this
    exact zero_ne_one this
  refine ⟨σ.symm, fun d => (ζ (σ.symm d))⁻¹, fun d => by rw [inv_pow, hζ, inv_one],
    symm_preserves_charSystem σ ht, fun τ hτ => ?_⟩
  obtain ⟨hFirstAct, hsδ, hDeltaAction⟩ := hact g δ hδ τ hτ
  obtain ⟨hGammaAction, -, -⟩ := hact g γ hγ _ hsδ
  have hInvAct : symplecticAction2 γ (symplecticAction2 δ τ) = τ := by
    rw [← hDeltaAction γ hγ, hAgree4]
    have hOneBlock : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
      ext i j
      simp [toBlocks₁₁, one_apply]
    have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
      ext i j
      simp [toBlocks₁₂, one_apply]
    simp [symplecticAction2, symplecticNumerator, automorphy_factor_one, hOneBlock, h12]
  obtain ⟨k, hk, hkSpec5⟩ := hf _ hsδ
  rw [hInvAct] at hkSpec5
  have hkReal : k ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hk
    exact hGammaAction.ne_zero hk.symm
  have hAct := automorphyFactor_mul γ δ τ hFirstAct
  rw [hAgree4, automorphy_factor_one] at hAct
  have hDetOne5 := congrArg Matrix.det hAct
  rw [det_one, det_mul, ← hk] at hDetOne5
  refine ⟨k⁻¹, ?_, fun d => ?_⟩
  · rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right hDetOne5.symm
  · have e := hkSpec5 (σ.symm d)
    rw [Equiv.apply_symm_apply] at e
    rw [e]
    field_simp [hZetaNe (σ.symm d), hkReal]

private lemma permutesThetaConstants_J (hinv : thetaInversionFormula) (hsym : thetaCharacteristicShifts)
    {M : ℕ} (hM : 0 < M) : PermutesThetaConstants g M (J (Fin g) ℤ) := by
  have e1 : exp (Real.pi / 4 * I) ^ 2 = I := by
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  set κ : ℂ := exp (Real.pi / 4 * I) ^ g with hκ
  have hKappaNe : κ ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hKappaSq : κ ^ 2 = I ^ g := by rw [hκ, ← pow_mul, mul_comm g 2, pow_mul, e1]
  have hKappaEight : κ ^ 8 = 1 := by
    rw [show 8 = 2 * 4 from rfl, pow_mul, hKappaSq, ← pow_mul, mul_comm g 4, pow_mul,
      Complex.I_pow_four, one_pow]
  have hden : ∀ τ, symplecticDenominator (J (Fin g) ℤ) τ = τ := by
    intro τ
    simp [symplecticDenominator, J]
  have hact : ∀ τ, symplecticAction2 (J (Fin g) ℤ) τ = -τ⁻¹ := by
    intro τ
    have hm : ((-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ)) = -1 := by
      ext i j
      by_cases h : i = j <;> simp [one_apply, h]
    rw [symplecticAction2, hden]
    simp [symplecticNumerator, J, hm]
  have hdvd : ∀ c : ThetaCharacteristic g M, isQuarterCharacteristic M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply permutesThetaConstants_of_formula hsym hM _ (fun c j => ((c.2 j : ℕ) : ℤ))
    (fun c j => -((c.1 j : ℕ) : ℤ)) (fun c => κ⁻¹ * exp (2 * Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (((c.2 j : ℕ) : ℤ) : ℝ) / M : ℝ) : ℂ)))
  · intro c
    rw [mul_pow, exp_dot_div_pow_eq_one hM, inv_pow, show 8 * M ^ 2 = 8 * M ^ 2 from rfl, pow_mul,
      hKappaEight, one_pow, inv_one, one_mul]
  · intro c c' h1 h2
    refine Prod.ext (funext fun j => ?_) (funext fun j => fin_eq_of_dvd_sub (h1 j))
    have := h2 j
    rw [neg_sub_neg] at this
    exact (fin_eq_of_dvd_sub this).symm
  · intro c hc j
    refine ⟨(hdvd c hc j).2, ?_⟩
    rw [mul_neg]
    exact (dvd_neg).mpr (hdvd c hc j).1
  · intro c c' hc hc' h1 h2
    rw [halfChar_eq_iff]
    refine ⟨fun j => ?_, h1⟩
    have := h2 j
    simp only [mul_neg] at this
    rw [Int.neg_ediv_of_dvd (hdvd c hc j).1, Int.neg_ediv_of_dvd (hdvd c' hc' j).1,
      neg_sub_neg] at this
    exact dvd_sub_comm.mp this
  · intro τ hτ
    obtain ⟨h, hh, hθ⟩ := hinv g τ hτ
    refine ⟨h * κ, ?_, fun c => ?_⟩
    · rw [hden, mul_pow, hh, hKappaSq, det_neg, det_smul, Fintype.card_fin]
      calc (-1 : ℂ) ^ g * (I ^ g * τ.det) * I ^ g = ((-1) * I * I) ^ g * τ.det := by ring
        _ = τ.det := by
          rw [show (-1 : ℂ) * I * I = 1 by rw [mul_assoc, I_mul_I]; ring, one_pow, one_mul]
    · rw [hact, (hsym g).2.2, hθ]
      have hneg : -(fun j => ((c.1 j : ℕ) : ℝ) / M) =
          fun j => ((-((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M := by
        funext j
        simp [neg_div]
      rw [hneg, fin_cast_div_eq c.1, fin_cast_div_eq c.2, mul_assoc h κ, ← mul_assoc κ,
        mul_inv_cancel₀ hKappaNe, one_mul]

private lemma permutesThetaConstants_translation (hTraceEq12 : thetaTranslationFormula)
    (hsym : thetaCharacteristicShifts) {M : ℕ} (hM2 : 2 ∣ M) (hM : 0 < M)
    (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) :
    PermutesThetaConstants g M (fromBlocks 1 B 0 1) := by
  obtain ⟨m, hm⟩ := hM2
  have hMPos10 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMInt : (M : ℤ) = 2 * m := by exact_mod_cast hm
  have hMReal : (M : ℝ) = 2 * m := by exact_mod_cast hm
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hden : ∀ τ, symplecticDenominator (fromBlocks 1 B 0 1) τ = 1 := by
    intro τ
    simp [symplecticDenominator]
  have hact : ∀ τ, symplecticAction2 (fromBlocks 1 B 0 1) τ = τ + B.map Int.cast := by
    intro τ
    simp [symplecticAction2, symplecticNumerator, hden]
  have hdvd : ∀ c : ThetaCharacteristic g M, isQuarterCharacteristic M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  have hDvd : ∀ c : ThetaCharacteristic g M, isQuarterCharacteristic M c → ∀ j,
      (M : ℤ) ∣ 4 * (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j := by
    intro c hc j
    rw [mul_mulVec_apply]
    exact dvd_mulVec_of_dvd B (fun k => (hdvd c hc k).1) j
  have hDvdDiag : ∀ j, (M : ℤ) ∣ 4 * (m * B j j) := fun j => ⟨2 * B j j, by rw [hMInt]; ring⟩
  have hq4 : ∀ c : ThetaCharacteristic g M, isQuarterCharacteristic M c → ∀ j,
      4 * (((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j) / M =
        4 * ((c.2 j : ℕ) : ℤ) / M + (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j + 2 * B j j := by
    intro c hc j
    rw [mul_add, mul_add, Int.add_ediv_of_dvd_right (hDvdDiag j),
      Int.add_ediv_of_dvd_right (hDvd c hc j), mul_mulVec_apply,
      mulVec_div_apply B hMPos10 (fun k => by exact (hdvd c hc k).1),
      show 4 * ((m : ℤ) * B j j) = M * (2 * B j j) by rw [hMInt]; ring,
      Int.mul_ediv_cancel_left _ hMPos10]
  apply permutesThetaConstants_of_formula hsym hM _ (fun c j => ((c.1 j : ℕ) : ℤ))
    (fun c j => ((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j)
    (fun c => exp (-(Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ
          fun i => ((B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) i : ℝ) / M : ℝ) +
        ((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))))
  · intro c
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    refine exp_pow_eq_one_of_mul_eq (-(4 * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
      B *ᵥ fun j => ((c.1 j : ℕ) : ℤ)) + 4 * M * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
        fun j => B j j))) ?_
    rw [dot_div_div_eq, dot_div_int_eq]
    push_cast
    field_simp
    ring
  · intro c c' h1 h2
    have e1 : c.1 = c'.1 := funext fun j => fin_eq_of_dvd_sub (h1 j)
    simp only [e1, add_sub_add_right_eq_sub] at h2
    exact Prod.ext e1 (funext fun j => fin_eq_of_dvd_sub (h2 j))
  · intro c hc j
    refine ⟨(hdvd c hc j).1, ?_⟩
    rw [mul_add, mul_add]
    exact dvd_add (dvd_add (hdvd c hc j).2 (hDvd c hc j)) (hDvdDiag j)
  · intro c c' hc hc' h1 h2
    rw [halfChar_eq_iff]
    refine ⟨h1, fun j => ?_⟩
    have h2' := h2 j
    rw [hq4 c hc j, hq4 c' hc' j] at h2'
    have hTwoDvd : (2 : ℤ) ∣ (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j -
        (B *ᵥ fun k => 4 * ((c'.1 k : ℕ) : ℤ) / M) j := by
      rw [← Pi.sub_apply, ← mulVec_sub]
      exact dvd_mulVec_of_dvd B (fun k => h1 k) j
    have := dvd_sub h2' hTwoDvd
    convert this using 1
    ring
  · intro τ hτ
    refine ⟨1, by rw [hden, det_one, one_pow], fun c => ?_⟩
    rw [hact, (hsym g).2.2, hTraceEq12 g τ hτ B hB, fin_cast_div_eq c.1, fin_cast_div_eq c.2,
      map_intCast_mulVec_div, one_mul]
    congr 2
    funext j
    simp only [Pi.add_apply]
    push_cast
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hMReal
      exact hMr hMReal
    rw [hMReal]
    field_simp

private lemma permutesThetaConstants_unimodular (huni : thetaUnimodularFormula)
    (hsym : thetaCharacteristicShifts) {M : ℕ} (hM : 0 < M) (U : Matrix (Fin g) (Fin g) ℤ)
    (hU : IsUnit U.det) : PermutesThetaConstants g M (fromBlocks U 0 0 (U⁻¹)ᵀ) := by
  have hMPos10 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hUinv : U⁻¹ * U = 1 := nonsing_inv_mul U hU
  have hUMulInv : U * U⁻¹ = 1 := mul_nonsing_inv U hU
  have hTransInv : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, hUMulInv, transpose_one]
  have hden : ∀ τ, symplecticDenominator (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      ((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ) := by
    intro τ
    simp [symplecticDenominator]
  have hV : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (U.map Int.cast)ᵀ := by
    refine inv_eq_left_inv ?_
    rw [← transpose_map]
    refine (map_intCast_mul3 (R := ℂ) _ _).symm.trans ?_
    rw [← transpose_mul, hUinv, transpose_one, Matrix.map_one] <;> simp
  have hact : ∀ τ, symplecticAction2 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      U.map Int.cast * τ * (U.map Int.cast)ᵀ := by
    intro τ
    rw [symplecticAction2, hden, hV]
    simp [symplecticNumerator]
  have hR : (U.map (Int.cast : ℤ → ℝ))⁻¹ = (U⁻¹).map Int.cast := by
    refine inv_eq_left_inv ?_
    refine (map_intCast_mul3 (R := ℝ) _ _).symm.trans ?_
    rw [hUinv, Matrix.map_one] <;> simp
  have hDetOne5 : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det = (((U⁻¹)ᵀ).det : ℂ) :=
    (RingHom.map_det (Int.castRingHom ℂ) ((U⁻¹)ᵀ)).symm
  have hu : IsUnit ((U⁻¹)ᵀ).det := by
    rw [det_transpose]
    exact isUnit_nonsing_inv_det U hU
  obtain ⟨k, hKSq, hKFour⟩ : ∃ k : ℂ, k ^ 2 = (((U⁻¹)ᵀ).det : ℂ) ∧ k ^ 4 = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact ⟨1, by simp [h], by simp⟩
    · exact ⟨I, by simp [h], Complex.I_pow_four⟩
  have hkReal : k ≠ 0 := by
    rintro rfl
    norm_num at hKFour
  have hdvd : ∀ c : ThetaCharacteristic g M, isQuarterCharacteristic M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply permutesThetaConstants_of_formula hsym hM _ (fun c => Uᵀ *ᵥ fun j => ((c.1 j : ℕ) : ℤ))
    (fun c => U⁻¹ *ᵥ fun j => ((c.2 j : ℕ) : ℤ)) (fun _ => k⁻¹)
  · intro c
    rw [inv_pow, show 8 * M ^ 2 = 4 * (2 * M ^ 2) by ring, pow_mul, hKFour, one_pow, inv_one]
  · intro c c' h1 h2
    exact Prod.ext (funext fun j => fin_eq_of_dvd_sub (dvd_of_dvd_mulVec_of_left_inv _ _ hTransInv h1 j))
      (funext fun j => fin_eq_of_dvd_sub (dvd_of_dvd_mulVec_of_left_inv _ _ hUMulInv h2 j))
  · intro c hc j
    constructor
    · rw [mul_mulVec_apply]
      exact dvd_mulVec_of_dvd _ (fun k => (hdvd c hc k).1) j
    · rw [mul_mulVec_apply]
      exact dvd_mulVec_of_dvd _ (fun k => (hdvd c hc k).2) j
  · intro c c' hc hc' h1 h2
    rw [halfChar_eq_iff]
    constructor
    · refine dvd_of_dvd_mulVec_of_left_inv _ _ hTransInv (fun j => ?_)
      have := h1 j
      rwa [mul_mulVec_apply, mul_mulVec_apply, mulVec_div_apply _ hMPos10 (fun k => (hdvd c hc k).1),
        mulVec_div_apply _ hMPos10 (fun k => (hdvd c' hc' k).1)] at this
    · refine dvd_of_dvd_mulVec_of_left_inv _ _ hUMulInv (fun j => ?_)
      have := h2 j
      rwa [mul_mulVec_apply, mul_mulVec_apply, mulVec_div_apply _ hMPos10 (fun k => (hdvd c hc k).2),
        mulVec_div_apply _ hMPos10 (fun k => (hdvd c' hc' k).2)] at this
  · intro τ hτ
    refine ⟨k, by rw [hden, hDetOne5, hKSq], fun c => ?_⟩
    rw [hact, (hsym g).2.2, huni g τ hτ U hU, hR, fin_cast_div_eq c.1, fin_cast_div_eq c.2,
      ← transpose_map, map_intCast_mulVec_div, map_intCast_mulVec_div, mul_inv_cancel₀ hkReal, one_mul]

theorem theta_transformation_reduction : thetaTransformationReduction := by
  intro hinv hTraceEq12 huni hsym hgen hact g M hM2 hM γ hγ
  suffices key : ∀ x : symplecticGroup (Fin g) ℤ, PermutesThetaConstants g M x.1 from key ⟨γ, hγ⟩
  intro x
  have hx : x ∈ Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} := by
    rw [hgen g]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with h | ⟨B, hB, h⟩ | ⟨U, hU, h⟩
    · rw [h]
      exact permutesThetaConstants_J hinv hsym hM
    · rw [h]
      exact permutesThetaConstants_translation hTraceEq12 hsym hM2 hM B hB
    · rw [h]
      exact permutesThetaConstants_unimodular huni hsym hM U hU
  | one => exact permutesThetaConstants_one M
  | mul y z _ _ hy hz => exact permutesThetaConstants_mul hact y.2 z.2 hy hz
  | inv y _ hy =>
    exact permutesThetaConstants_inv hact hM y.2 (y⁻¹).2 (congrArg Subtype.val (mul_inv_cancel y)) hy

end ArithmeticCore.AbelianHeights2
