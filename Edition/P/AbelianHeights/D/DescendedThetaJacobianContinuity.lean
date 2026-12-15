/- Reading edition
Establishes continuity of the normalized scaled theta Jacobian determinant and rescaling
maps on the Siegel upper half-space to prove continuity of the descended normalized theta
Jacobian.
-/

module
public import P.AbelianHeights.T.ThetaValueLocalApproximation

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Filter Topology

variable {g : ℕ}

private def symmetricDifferenceCoordinates (τ₀ τ : Matrix (Fin g) (Fin g) ℂ) : SymmetricIndex g → ℂ :=
  fun p => if p.1.1 = p.1.2 then (τ - τ₀) p.1.1 p.1.1 / 2 else (τ - τ₀) p.1.1 p.1.2

private lemma continuous_symmDiffCoords (τ₀ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (symmetricDifferenceCoordinates τ₀) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [symmetricDifferenceCoordinates, h, ↓reduceIte]
    fun_prop
  · simp only [symmetricDifferenceCoordinates, h, ↓reduceIte]
    fun_prop

private lemma symmDiffCoords_self (τ₀ : Matrix (Fin g) (Fin g) ℂ) : symmetricDifferenceCoordinates τ₀ τ₀ = 0 := by
  funext p
  simp [symmetricDifferenceCoordinates]

private lemma perturbedPeriod_symmDiffCoords {τ₀ τ : Matrix (Fin g) (Fin g) ℂ} (h₀ : τ₀.IsSymm)
    (h : τ.IsSymm) : perturbedPeriod τ₀ (symmetricDifferenceCoordinates τ₀ τ) = τ := by
  have hD : (τ - τ₀).IsSymm := h.sub h₀
  set D := τ - τ₀ with hDDef
  suffices hs : ∑ p, symmetricDifferenceCoordinates τ₀ τ p • symmetricDirection p = D by
    rw [perturbedPeriod, hs, hDDef, add_sub_cancel]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, symmetricDirection, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [symmetricDifferenceCoordinates, hij.ne, hij.ne', hDDef]
    · rintro ⟨⟨a, b⟩, hab⟩ - hNonzero
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) hNonzero
      by_cases h2 : b = i ∧ a = j
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [symmetricDifferenceCoordinates, hDDef]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - hNonzero
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = i
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) hNonzero
      have h2 : ¬ (b = i ∧ a = i) := fun h2 => h1 ⟨h2.2, h2.1⟩
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [symmetricDifferenceCoordinates, hij.ne, hij.ne', hDDef]
      simpa [hDDef, Matrix.sub_apply] using (hD.apply j i).symm
    · rintro ⟨⟨a, b⟩, hab⟩ - hNonzero
      simp only at hab ⊢
      by_cases h2 : b = i ∧ a = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h2; rfl) hNonzero
      by_cases h1 : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h1
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp

private lemma fderiv_snd_eq_comp_inr {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {t : E} {w : F} (hf : DifferentiableAt ℂ f (t, w)) :
    fderiv ℂ (fun w' => f (t, w')) w = (fderiv ℂ f (t, w)).comp (ContinuousLinearMap.inr ℂ E F) :=
  (hf.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)).fderiv

private lemma continuousOn_thetaJacobianDet (hsmooth : PerturbedThetaSmoothness) (g M : ℕ)
    (I : Option (Fin g) → ThetaCharacteristic g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => thetaWronskianDet M p.1 p.2 I)
      {p | sourceSiegel p.1} := by
  intro q hq
  obtain ⟨τ₀, z₀⟩ := q
  have h₀ : sourceSiegel τ₀ := hq
  obtain ⟨ε, hε, -, hF⟩ := hsmooth g M τ₀ h₀
  set U : Set ((SymmetricIndex g → ℂ) × (Fin g → ℂ)) := Metric.ball 0 ε ×ˢ Set.univ with hUDef2
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_univ
  set Φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (SymmetricIndex g → ℂ) × (Fin g → ℂ) :=
    fun q => (symmetricDifferenceCoordinates τ₀ q.1, q.2) with hPhiDef
  have hΦ : Continuous Φ := (continuous_symmDiffCoords τ₀).comp continuous_fst |>.prodMk continuous_snd
  have hPhiMem : Φ (τ₀, z₀) ∈ U := by
    simp [hPhiDef, hUDef2, symmDiffCoords_self, hε]
  have hUNhds : U ∈ 𝓝 (Φ (τ₀, z₀)) := hU.mem_nhds hPhiMem
  set F : ThetaCharacteristic g M → (SymmetricIndex g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => thetaSeries M (perturbedPeriod τ₀ p.1) p.2 c with hFDef
  set G : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ := fun q =>
    (Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (SymmetricIndex g → ℂ) (Fin g → ℂ) (Pi.single j 1))).det
    with hGEq2
  have hG : ContinuousAt G (τ₀, z₀) := by
    refine (continuous_id.matrix_det).continuousAt.comp
      (f := fun q => Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (SymmetricIndex g → ℂ) (Fin g → ℂ) (Pi.single j 1))) ?_
    refine continuousAt_pi.2 fun s => continuousAt_pi.2 fun t => ?_
    cases t with
    | none =>
      exact ((hF (I s)).continuousOn.continuousAt hUNhds).comp hΦ.continuousAt
    | some j =>
      exact (((hF (I s)).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt hUNhds).comp
        hΦ.continuousAt |>.clm_apply continuousAt_const
  have heq : ∀ᶠ q in 𝓝[{p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | sourceSiegel p.1}] (τ₀, z₀),
      thetaWronskianDet M q.1 q.2 I = G q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hΦ.continuousAt.preimage_mem_nhds hUNhds)] with q hq hSizeEstimate
    obtain ⟨τ, z⟩ := q
    have hτ : sourceSiegel τ := hq
    have hTauRecovered : perturbedPeriod τ₀ (symmetricDifferenceCoordinates τ₀ τ) = τ := perturbedPeriod_symmDiffCoords h₀.1 hτ.1
    simp only [hGEq2, thetaWronskianDet]
    congr 1
    ext s t
    cases t with
    | none => simp [hFDef, hPhiDef, hTauRecovered]
    | some j =>
      have hd : DifferentiableAt ℂ (F (I s)) (Φ (τ, z)) :=
        ((hF (I s)).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hSizeEstimate)
      have := fderiv_snd_eq_comp_inr hd
      simp only [Matrix.of_apply, Option.elim_some, hPhiDef]
      rw [← ContinuousLinearMap.comp_apply, ← this]
      simp [hFDef, hTauRecovered]
  exact hG.continuousWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hq)

private def normalizedScaledJacobian (M : ℕ) (I : Option (Fin g) → ThetaCharacteristic g M)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) : ℂ :=
  p.2.2.1 ^ 2 * p.2.2.2 ^ (g + 1) * (thetaWronskianDet M p.1 p.2.1 I / (2 * Real.pi * Complex.I) ^ g)

private lemma descendedNormalizedThetaJacobian_eval {M : ℕ} (I : Option (Fin g) → ThetaCharacteristic g M)
    (hThetaInvariant : ∀ (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), sourceSiegel τ₁ → sourceSiegel τ₂ →
      scaledThetaConstantsAndValues M τ₁ z₁ s₁ t₁ = scaledThetaConstantsAndValues M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * thetaWronskianDet M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * thetaWronskianDet M τ₂ z₂ I)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) (hp : sourceSiegel p.1) :
    descendedNormalizedThetaJacobian M I (scaledThetaConstantsAndValues M p.1 p.2.1 p.2.2.1 p.2.2.2) = normalizedScaledJacobian M I p := by
  have h : ∃ p' : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      sourceSiegel p'.1 ∧ scaledThetaConstantsAndValues M p.1 p.2.1 p.2.2.1 p.2.2.2 =
        scaledThetaConstantsAndValues M p'.1 p'.2.1 p'.2.2.1 p'.2.2.2 := ⟨p, hp, rfl⟩
  rw [descendedNormalizedThetaJacobian, dite_eq_left_of_eq_true (eq_true h), normalizedScaledJacobian, ← mul_div_assoc,
    ← mul_div_assoc, hThetaInvariant _ _ _ _ _ _ _ _ h.choose_spec.1 hp h.choose_spec.2.symm]

private lemma continuousOn_normalizedScaledJacobian (hsmooth : PerturbedThetaSmoothness) {M : ℕ}
    (I : Option (Fin g) → ThetaCharacteristic g M) :
    ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      normalizedScaledJacobian M I (Matrix.of w.1, w.2.1, w.2.2.1, w.2.2.2))
      {w | sourceSiegel (Matrix.of w.1)} := by
  have hc : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1) :=
    (continuous_matrix fun i j => by fun_prop).prodMk (by fun_prop)
  have hmaps : Set.MapsTo (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1)) {w | sourceSiegel (Matrix.of w.1)} {p | sourceSiegel p.1} := fun _ hw => hw
  have h1 : ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      thetaWronskianDet M (Matrix.of w.1) w.2.1 I) {w | sourceSiegel (Matrix.of w.1)} :=
    ContinuousOn.comp (f := fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1))
      (g := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => thetaWronskianDet M p.1 p.2 I)
      (continuousOn_thetaJacobianDet hsmooth g M I) hc.continuousOn hmaps
  have h2 : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      w.2.2.1 ^ 2 * w.2.2.2 ^ (g + 1) := by fun_prop
  unfold normalizedScaledJacobian
  exact h2.continuousOn.mul (h1.div_const _)

private def scaleThetaBlocks {M : ℕ} (a c : ℂ) (y : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ) :
    ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ :=
  Sum.elim (a • fun i => y (Sum.inl i)) (c • fun i => y (Sum.inr i))

private lemma continuous_rescale {M : ℕ} (a c : ℂ) :
    Continuous (scaleThetaBlocks (g := g) (M := M) a c) := by
  refine continuous_pi fun k => ?_
  cases k with
  | inl i => simp only [scaleThetaBlocks, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]; fun_prop
  | inr i => simp only [scaleThetaBlocks, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]; fun_prop

private lemma rescale_scaledThetaConstantsAndValues {M : ℕ} (a c : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (s t : ℂ) :
    scaleThetaBlocks a c (scaledThetaConstantsAndValues M τ z s t) = scaledThetaConstantsAndValues M τ z (a * s) (c * t) := by
  funext k
  cases k <;> simp [scaleThetaBlocks, scaledThetaConstantsAndValues, mul_assoc]

private lemma scaledThetaConstantsAndValues_one {M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    scaledThetaConstantsAndValues M τ z 1 1 = thetaConstantsAndValues M τ z := by
  funext k
  cases k <;> simp [scaledThetaConstantsAndValues, thetaConstantsAndValues, thetaConstantVector]

private lemma s_ne_zero {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} {s r : ℂ}
    (h : ∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧
      MvPolynomial.eval (fun c => scaledThetaConstantsAndValues M τ z s r (Sum.inl c)) (characteristicMonomial T) ≠ 0) :
    s ≠ 0 := by
  rintro rfl
  obtain ⟨T, hT, hNonzero⟩ := h
  have hZeroPairMem : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨by norm_num, by norm_num⟩
  obtain ⟨c, hc, -⟩ := hT.2.surjOn hZeroPairMem
  apply hNonzero
  simp only [characteristicMonomial, map_prod, MvPolynomial.eval_X]
  exact Finset.prod_eq_zero hc (by simp [scaledThetaConstantsAndValues])

public theorem descended_theta_jacobian_continuity (hThetaInvariant : scaledThetaJacobianWellDefined)
    (hsmooth : PerturbedThetaSmoothness) (himage : ZariskiClosureCharacteristicRecovery)
    (hLevelBound13 : thetaValuesLocalLiftProperty) : descendedThetaJacobianContinuity := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hThetaInvariant g
  obtain ⟨M₂, hM₂, h₂⟩ := himage g
  obtain ⟨M₃, hThirdFactorPos, h₃⟩ := hLevelBound13 g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd I x hx => ?_⟩
  have hFirstAtM := h₁ M hM (dvd_trans ((dvd_mul_right M₁ M₂).mul_right M₃) hdvd) I
  have hSecondAtM := h₂ M hM (dvd_trans ((dvd_mul_left M₂ M₁).mul_right M₃) hdvd)
  have hThirdAtM := h₃ M hM (dvd_trans (dvd_mul_left M₃ (M₁ * M₂)) hdvd)
  obtain ⟨τ, hτ, z, s, r, hXRep⟩ := hSecondAtM x hx.1 hx.2.1 hx.2.2
  have hx' : x = scaledThetaConstantsAndValues M τ z s r := hXRep
  have hs : s ≠ 0 := s_ne_zero (hx' ▸ hx.2.1)
  obtain ⟨c₀, hc₀⟩ := hx.2.2
  rw [hx'] at hc₀
  simp only [scaledThetaConstantsAndValues, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at hc₀
  have hr : r ≠ 0 := left_ne_zero_of_mul hc₀
  have hθ : ∃ c, thetaSeries M τ z c ≠ 0 := ⟨c₀, right_ne_zero_of_mul hc₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  set w₀ : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (fun i j => τ i j, z, s, r) with hw₀
  obtain ⟨δ, hδ, hDeltaControl⟩ := Metric.continuousWithinAt_iff.1
    (continuousOn_normalizedScaledJacobian hsmooth I w₀ hτ) η hη
  set ε := δ / (‖s‖ + ‖r‖ + 1) with hEpsDef
  have hden : 0 < ‖s‖ + ‖r‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hεδ : ε ≤ δ := div_le_self hδ.le (by linarith [norm_nonneg s, norm_nonneg r])
  have hNormMulEpsLt : ‖s‖ * ε < δ := by
    rw [hEpsDef, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  have hrε : ‖r‖ * ε < δ := by
    rw [hEpsDef, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  obtain ⟨O, hO, hOrbitImage⟩ := hThirdAtM τ z hτ hθ ε hε
  have hNormalizeX : scaleThetaBlocks s⁻¹ r⁻¹ x = thetaConstantsAndValues M τ z := by
    rw [hx', rescale_scaledThetaConstantsAndValues, inv_mul_cancel₀ hs, inv_mul_cancel₀ hr, scaledThetaConstantsAndValues_one]
  have hpre : scaleThetaBlocks s⁻¹ r⁻¹ ⁻¹' O ∈ 𝓝 x :=
    (continuous_rescale s⁻¹ r⁻¹).continuousAt.preimage_mem_nhds (by rwa [hNormalizeX])
  obtain ⟨δ', hRadiusPos, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨δ', hRadiusPos, fun y hy hyx => ?_⟩
  obtain ⟨τ', hτ', z', s₁, r₁, hYRep⟩ := hSecondAtM y hy.1 hy.2.1 hy.2.2
  have hy' : y = scaledThetaConstantsAndValues M τ' z' s₁ r₁ := hYRep
  have hNormalizedYMem : scaleThetaBlocks s⁻¹ r⁻¹ y ∈ O := hball hyx
  rw [hy', rescale_scaledThetaConstantsAndValues] at hNormalizedYMem
  obtain ⟨τ'', newZ, s', r', hNewTau, heq, hTauAux, hInput, hFourK, hrc⟩ := hOrbitImage τ' z' _ _ hτ' hNormalizedYMem
  have hYEq : y = scaledThetaConstantsAndValues M τ'' newZ (s * s') (r * r') := by
    rw [← rescale_scaledThetaConstantsAndValues, heq, rescale_scaledThetaConstantsAndValues, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hs, mul_inv_cancel₀ hr, one_mul, one_mul, hy']
  rw [hYEq, hx', descendedNormalizedThetaJacobian_eval I hFirstAtM (τ'', newZ, s * s', r * r') hNewTau,
    descendedNormalizedThetaJacobian_eval I hFirstAtM (τ, z, s, r) hτ]
  refine hDeltaControl (x := (fun i j => τ'' i j, newZ, s * s', r * r')) hNewTau ?_
  simp only [hw₀, Prod.dist_eq, max_lt_iff]
  refine ⟨(dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => ?_,
    (dist_pi_lt_iff hδ).2 fun j => ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    exact (hTauAux i j).trans_le hεδ
  · rw [dist_eq_norm]
    exact (hInput j).trans_le hεδ
  · rw [dist_eq_norm, show s * s' - s = s * (s' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left hFourK.le (norm_nonneg s)).trans_lt hNormMulEpsLt
  · rw [dist_eq_norm, show r * r' - r = r * (r' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left hrc.le (norm_nonneg r)).trans_lt hrε

end ArithmeticCore.AbelianHeights2
