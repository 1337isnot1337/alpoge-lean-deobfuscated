/- Reading edition
Combines symplectic reduction, exponential decay and continuity to recover points of the
scaled theta and frame image from its closure when a complete characteristic monomial is
nonzero.
-/

module
public import P.AbelianHeights.T.ThetaFrameConeIdealAndClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial Filter Topology

private lemma symplectic_action_one2 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticAction2 1 τ = τ := by
  have h1 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 :=
    Matrix.fromBlocks_one.symm
  rw [symplecticAction2, symplecticNumerator, symplecticDenominator, h1]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  simp [Matrix.map_one]

private lemma exists_symplectic_action_inverse (hA : symplecticActionWellDefined2) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    ∃ β ∈ symplecticGroup (Fin g) ℤ, symplecticAction2 β (symplecticAction2 γ τ) = τ := by
  let a : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  refine ⟨((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ), (a⁻¹).2, ?_⟩
  have h1 : ((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ) * γ = 1 :=
    congrArg Subtype.val (inv_mul_cancel a)
  rw [← (hA g γ hγ τ hτ).2.2 _ (a⁻¹).2, h1, symplectic_action_one2]

private def symmetricCoordinate {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (p : SymmetricIndex g) : ℂ :=
  if p.1.1 = p.1.2 then A p.1.1 p.1.2 / 2 else A p.1.1 p.1.2

private lemma sum_symmetricCoordinate_smul {g : ℕ} {A : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsSymm) :
    ∑ p : SymmetricIndex g, symmetricCoordinate A p • symmetricDirection p = A := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, symmetricDirection, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Finset.sum_eq_single ⟨(i, j), h.le⟩]
    · simp [symmetricCoordinate, h.ne, h.ne']
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      simp [hp, this]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [symmetricCoordinate]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have h2 : ¬(b = i ∧ a = i) := fun h => hp ⟨h.2, h.1⟩
      simp [hp, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [symmetricCoordinate, h.ne, h.ne', hA.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      have h3 : ¬(b = i ∧ a = j) := fun h' => hp ⟨h'.2, h'.1⟩
      simp [this, h3]
    · simp

private lemma perturbedPeriod_coordinate_sub {g : ℕ} {τ A : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hA : A.IsSymm) : perturbedPeriod τ (symmetricCoordinate (A - τ)) = A := by
  rw [perturbedPeriod, sum_symmetricCoordinate_smul (hA.sub hτ), add_sub_cancel]

private lemma tendsto_of_continuous_perturbation {g : ℕ} {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) {ε : ℝ} (hε : 0 < ε)
    (hF : ContinuousOn (fun t => F (perturbedPeriod τ t)) (Metric.ball 0 ε))
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hu : ∀ n, (u n).IsSymm) (hlim : Tendsto u atTop (𝓝 τ)) :
    Tendsto (fun n => F (u n)) atTop (𝓝 (F τ)) := by
  have hcont : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => symmetricCoordinate (A - τ) := by
    refine continuous_pi fun p => ?_
    unfold symmetricCoordinate
    split_ifs
    · exact ((continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)).div_const _
    · exact (continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)
  have h0 : symmetricCoordinate (τ - τ) = 0 := by
    funext p
    simp [symmetricCoordinate]
  have ht : Tendsto (fun n => symmetricCoordinate (u n - τ)) atTop (𝓝 0) := by
    rw [← h0]
    exact (hcont.tendsto τ).comp hlim
  have hat := (hF.continuousAt (Metric.ball_mem_nhds 0 hε)).tendsto.comp ht
  have hc0 : perturbedPeriod τ 0 = τ := by simp [perturbedPeriod]
  simp only [Function.comp_def, perturbedPeriod_coordinate_sub hτ (hu _), hc0] at hat
  exact hat

private lemma norm_entry_le_of_reduced_trace {g : ℕ} {c R : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : isMinkowskiReduced c τ) (hR : ∑ i, (τ i i).im ≤ R)
    (i j : Fin g) : ‖τ i j‖ ≤ 1 / 2 + |R| / c := by
  have hii : (τ i i).im ≤ R := by
    refine le_trans ?_ hR
    exact Finset.single_le_sum (fun k _ => (hc.le.trans (hτ.1 k))) (Finset.mem_univ i)
  have hAbsImLe : |(τ i j).im| ≤ |R| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact ((hτ.2.1 i j).trans (min_le_left _ _)).trans (hii.trans (le_abs_self R))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hτ.2.2.2 i j) hAbsImLe)

private lemma sourceSiegel_of_reduced_limit {g : ℕ} {c : ℝ} (hc : 0 < c)
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hsymm : ∀ n, (u n).IsSymm)
    (hClosedReduced : ∀ n, isMinkowskiReduced c (u n)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hlim : Tendsto u atTop (𝓝 τ)) : sourceSiegel τ := by
  have hEntryTendsto : ∀ i j, Tendsto (fun n => u n i j) atTop (𝓝 (τ i j)) := fun i j =>
    ((continuous_apply_apply i j).tendsto τ).comp hlim
  have hsym : τ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((hEntryTendsto j i).congr fun n => (hsymm n).apply i j) (hEntryTendsto i j)
  have hdiag : ∀ i, c ≤ (τ i i).im := fun i =>
    ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (hEntryTendsto i i))
      (Eventually.of_forall fun n => (hClosedReduced n).1 i)
  have hDiagSumLeQuad : ∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m := by
    intro m
    have hl : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => c * ∑ i, (A i i).im * m i ^ 2 := by
      fun_prop
    have hr : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => m ⬝ᵥ A.map Complex.im *ᵥ m := by
      simp only [dotProduct, mulVec, Matrix.map_apply]
      fun_prop
    exact le_of_tendsto_of_tendsto' ((hl.tendsto τ).comp hlim) ((hr.tendsto τ).comp hlim)
      fun n => (hClosedReduced n).2.2.1 m
  refine ⟨hsym, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hsym.apply i j]
  · have hpos : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (by simpa using hi)))⟩
    have h2 : c * ∑ i, x i ^ 2 ≤ ∑ i, (τ i i).im * x i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
    have := hDiagSumLeQuad x
    simp only [star_trivial]
    nlinarith [mul_pos hc hpos]

private lemma le_log_ratio_of_lt_exp_decay {ε A δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (h : ε < A * Real.exp (-(δ * t))) : t ≤ (Real.log A - Real.log ε) / δ := by
  have hExpPos := Real.exp_pos (-(δ * t))
  have hA : 0 < A := by
    by_contra hA
    have hA' := not_lt.1 hA
    nlinarith
  have hLogLt := Real.log_lt_log hε h
  rw [Real.log_mul hA.ne' hExpPos.ne', Real.log_exp] at hLogLt
  rw [le_div_iff₀ hδ]
  linarith

private lemma finite_complex_roots_of_unity {N : ℕ} (hN : 0 < N) : {z : ℂ | z ^ N = 1}.Finite :=
  (Polynomial.nthRoots N (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
    simpa [Polynomial.mem_nthRoots hN] using hz

private lemma mem_theta_frame_image_of_closure (hA : symplecticActionWellDefined2) (hIndexJ : thetaFrameTransformationLaw)
    (hθ : thetaConstantLocalSmoothness) (hW : frameValuesSmooth) {g M : ℕ} (h2 : 2 ∣ M) (hM : 0 < M)
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, isMinkowskiReduced c (symplecticAction2 γ τ))
    {C δ : ℝ} (hδ : 0 < δ)
    (hCD : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → isMinkowskiReduced c τ →
      (∃ c' : ThetaCharacteristic g M, δ ≤ ‖thetaConstant M τ c'‖) ∧
      (∀ c' : ThetaCharacteristic g M, ‖thetaConstant M τ c'‖ ≤ C) ∧
      ∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T →
        ‖eval (thetaConstantVector M τ) (characteristicMonomial T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {x : ThetaCharacteristic g M ⊕ Frame g M → ℂ} (hx : x ∈ closure (thetaConeSet g M))
    {T : Finset (ThetaCharacteristic g M)} (hT : isCompleteCharacteristicSystem M T)
    (hχ : eval (fun c => x (Sum.inl c)) (characteristicMonomial T) ≠ 0) : x ∈ thetaConeSet g M := by
  classical
  obtain ⟨u, hSeqMem, huTendsto⟩ := mem_closure_iff_seq_limit.1 hx
  choose τ hτ a ha using hSeqMem
  choose γ hγ hClosedReduced using fun k => hc (τ k) (hτ k)
  set τ' : ℕ → Matrix (Fin g) (Fin g) ℂ := fun k => symplecticAction2 (γ k) (τ k)
  have hTauCond : ∀ k, sourceSiegel (τ' k) := fun k => (hA g (γ k) (hγ k) (τ k) (hτ k)).2.1
  choose β hβ hInvBetaLeTau using fun k => exists_symplectic_action_inverse hA (hγ k) (hτ k)
  choose σ ζ hζ hInvariant18 hTransform16 using fun k => hIndexJ g M h2 hM (β k) (hβ k)
  choose h hhAux hHeightAux25 hTheta23 using fun k => hTransform16 k (τ' k) (hTauCond k)
  have huInl : ∀ k c, u k (Sum.inl c) = a k * h k * ζ k c * thetaConstant M (τ' k) (σ k c) := by
    intro k c
    have e := hHeightAux25 k c
    rw [hInvBetaLeTau k] at e
    rw [ha k, Sum.elim_inl, e]
    ring
  have hURightEq : ∀ k f, u k (Sum.inr f) = (a k * h k) ^ thetaFrameExponent g * (∏ s, ζ k (f s)) *
      thetaFrameDeterminant M (τ' k) (fun s => σ k (f s)) := by
    intro k f
    have e := hTheta23 k f
    rw [hInvBetaLeTau k] at e
    rw [ha k, Sum.elim_inr, e, mul_pow]
    ring
  have hZetaNormOne : ∀ k c, ‖ζ k c‖ = 1 := fun k c =>
    norm_eq_one_of_pow_eq_one (hζ k c) (by positivity)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto u huTendsto)
  have hUNormLe : ∀ k, ‖u k‖ ≤ B := fun k => hB _ ⟨k, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hUNormLe 0)
  have hμ : ∀ k, ‖a k * h k‖ ≤ B / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hCD (τ' k) (hTauCond k) (hClosedReduced k)).1
    have h1 : ‖u k (Sum.inl ((σ k).symm c'))‖ ≤ B := (norm_le_pi_norm (u k) _).trans (hUNormLe k)
    rw [huInl, Equiv.apply_symm_apply, norm_mul, norm_mul, hZetaNormOne, mul_one] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have hFinsetEstimate2 : ∀ (S : Finset (ThetaCharacteristic g M)) (y : ThetaCharacteristic g M → ℂ),
      eval y (characteristicMonomial S) = ∏ c ∈ S, y c := by
    intro S y
    simp [characteristicMonomial, map_prod]
  have hProdTendsto : Tendsto (fun k => ∏ c ∈ T, u k (Sum.inl c)) atTop
      (𝓝 (∏ c ∈ T, x (Sum.inl c))) :=
    tendsto_finsetProd T fun c _ => ((continuous_apply (Sum.inl c)).tendsto x).comp huTendsto
  have hProductNormPos : 0 < ‖∏ c ∈ T, x (Sum.inl c)‖ := norm_pos_iff.2 (by simpa [hFinsetEstimate2] using hχ)
  set ε := ‖∏ c ∈ T, x (Sum.inl c)‖ / 2
  have hEventuallyProductGt : ∀ᶠ k in atTop, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ :=
    ((continuous_norm.tendsto _).comp hProdTendsto).eventually (lt_mem_nhds (half_lt_self hProductNormPos))
  set R := (Real.log ((B / δ) ^ T.card * C) - Real.log ε) / δ
  have hTraceLeOfProductGt : ∀ k, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ → ∑ i, (τ' k i i).im ≤ R := by
    intro k hk
    apply le_log_ratio_of_lt_exp_decay (half_pos hProductNormPos) hδ
    have hProductEq : ∏ c ∈ T, u k (Sum.inl c) = (a k * h k) ^ T.card * (∏ c ∈ T, ζ k c) *
        eval (thetaConstantVector M (τ' k)) (characteristicMonomial (T.map (σ k).toEmbedding)) := by
      rw [hFinsetEstimate2, Finset.prod_map]
      simp only [huInl, Finset.prod_mul_distrib, Finset.prod_const, thetaConstantVector,
        Equiv.coe_toEmbedding, mul_pow]
    have hnorm : ‖∏ c ∈ T, ζ k c‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun c _ => hZetaNormOne k c
    have hProductEstimate := (hCD (τ' k) (hTauCond k) (hClosedReduced k)).2.2 _ (hInvariant18 k T hT)
    rw [hProductEq, norm_mul, norm_mul, hnorm, mul_one, norm_pow] at hk
    calc ε < _ := hk
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ k) _) hProductEstimate (norm_nonneg _)
          (pow_nonneg (div_nonneg hB0 hδ.le) _)
      _ = _ := by ring
  set N := 8 * M ^ 2
  have hN : 0 < N := by positivity
  have hIfin : ((Set.univ : Set (ThetaCharacteristic g M ≃ ThetaCharacteristic g M)) ×ˢ
      Set.pi Set.univ (fun _ : ThetaCharacteristic g M => {z : ℂ | z ^ N = 1})).Finite :=
    Set.finite_univ.prod (Set.Finite.pi fun _ => finite_complex_roots_of_unity hN)
  have hFrequentlyPair : ∃ᶠ k in atTop, ∃ i ∈ (Set.univ : Set (ThetaCharacteristic g M ≃ ThetaCharacteristic g M)) ×ˢ
      Set.pi Set.univ (fun _ : ThetaCharacteristic g M => {z : ℂ | z ^ N = 1}), (σ k, ζ k) = i :=
    Frequently.of_forall fun k =>
      ⟨(σ k, ζ k), ⟨Set.mem_univ _, fun c _ => show ζ k c ^ N = 1 from hζ k c⟩, rfl⟩
  obtain ⟨⟨σ₀, zetaLimit⟩, -, hi⟩ := hIfin.frequently_exists.1 hFrequentlyPair
  obtain ⟨φ, hφ, hSubseqSpec⟩ := extraction_of_frequently_atTop (hi.and_eventually hEventuallyProductGt)
  obtain ⟨P, hP1, hP2⟩ : ∃ P : ℕ → (Fin g → Fin g → ℂ) × ℂ,
      (∀ n i j, (P n).1 i j = τ' (φ n) i j) ∧ ∀ n, (P n).2 = a (φ n) * h (φ n) :=
    ⟨fun n => (fun i j => τ' (φ n) i j, a (φ n) * h (φ n)), fun _ _ _ => rfl, fun _ => rfl⟩
  have hr : 0 ≤ 1 / 2 + |R| / c := by positivity
  have hPMemClosedBall : ∀ n, P n ∈ Metric.closedBall 0 (max (1 / 2 + |R| / c) (B / δ)) := by
    intro n
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun i =>
      (pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun j => ?_,
      by rw [hP2]; exact (hμ _).trans (le_max_right _ _)⟩
    rw [hP1]
    exact (norm_entry_le_of_reduced_trace hc0 (hClosedReduced _) (hTraceLeOfProductGt _ (hSubseqSpec n).2) i j).trans (le_max_left _ _)
  obtain ⟨⟨tauLimit, scalarLimit⟩, -, φ₂, hφ₂, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hPMemClosedBall
  have hψ : StrictMono (φ ∘ φ₂) := hφ.comp hφ₂
  have hTauSubseq : Tendsto (fun n => τ' (φ (φ₂ n))) atTop (𝓝 (tauLimit : Matrix (Fin g) (Fin g) ℂ)) := by
    have e : Tendsto (fun n => (P (φ₂ n)).1) atTop (𝓝 tauLimit) := (continuous_fst.tendsto _).comp hlim
    have hTauSubseqEq : (fun n => τ' (φ (φ₂ n))) = fun n => (P (φ₂ n)).1 :=
      funext fun n => funext fun i => funext fun j => (hP1 _ i j).symm
    rw [hTauSubseqEq]
    exact e
  have hScalarTendsto : Tendsto (fun n => a (φ (φ₂ n)) * h (φ (φ₂ n))) atTop (𝓝 scalarLimit) := by
    have e : Tendsto (fun n => (P (φ₂ n)).2) atTop (𝓝 scalarLimit) := (continuous_snd.tendsto _).comp hlim
    exact e.congr fun n => hP2 _
  have hTauSiegel : sourceSiegel (tauLimit : Matrix (Fin g) (Fin g) ℂ) :=
    sourceSiegel_of_reduced_limit hc0 (u := fun n => τ' (φ (φ₂ n))) (fun n => (hTauCond _).1)
      (fun n => hClosedReduced _) hTauSubseq
  obtain ⟨ε₁, hε₁, -, hThetaLocal⟩ := hθ g M tauLimit hTauSiegel
  obtain ⟨ε₂, hε₂, -, hWLocal⟩ := hW g M tauLimit hTauSiegel
  have hSigmaConstant : ∀ n, σ (φ (φ₂ n)) = σ₀ := fun n => (Prod.ext_iff.1 (hSubseqSpec (φ₂ n)).1).1
  have hZetaConst : ∀ n, ζ (φ (φ₂ n)) = zetaLimit := fun n => (Prod.ext_iff.1 (hSubseqSpec (φ₂ n)).1).2
  have huSubseq : Tendsto (fun n => u (φ (φ₂ n))) atTop (𝓝 x) := huTendsto.comp hψ.tendsto_atTop
  have hXLeftEq : ∀ c, x (Sum.inl c) = scalarLimit * zetaLimit c * thetaConstant M tauLimit (σ₀ c) := by
    intro c
    have h1 := ((continuous_apply (Sum.inl c)).tendsto x).comp huSubseq
    have hApproxBound := tendsto_of_continuous_perturbation (F := fun τ => thetaConstant M τ (σ₀ c)) hTauSiegel.1 hε₁
      (hThetaLocal (σ₀ c)).continuousOn (fun n => (hTauCond _).1) hTauSubseq
    have h2 := (hScalarTendsto.mul_const (zetaLimit c)).mul hApproxBound
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, huInl, hSigmaConstant, hZetaConst]
  have hxW : ∀ f, x (Sum.inr f) = scalarLimit ^ thetaFrameExponent g * (∏ s, zetaLimit (f s)) *
      thetaFrameDeterminant M tauLimit (fun s => σ₀ (f s)) := by
    intro f
    have h1 := ((continuous_apply (Sum.inr f)).tendsto x).comp huSubseq
    have hWl := tendsto_of_continuous_perturbation (F := fun τ => thetaFrameDeterminant M τ (fun s => σ₀ (f s))) hTauSiegel.1
      hε₂ (hWLocal (fun s => σ₀ (f s))).continuousOn (fun n => (hTauCond _).1) hTauSubseq
    have h2 := ((hScalarTendsto.pow (thetaFrameExponent g)).mul_const (∏ s, zetaLimit (f s))).mul hWl
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, hURightEq, hSigmaConstant, hZetaConst]
  obtain ⟨h₀, hTauSpec6, hTauAux9, hPhiSpec⟩ := hTransform16 (φ (φ₂ 0)) tauLimit hTauSiegel
  rw [hSigmaConstant, hZetaConst] at hTauAux9 hPhiSpec
  have hact := hA g (β (φ (φ₂ 0))) (hβ _) tauLimit hTauSiegel
  have hh₀ : h₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hTauSpec6
    exact hact.1.ne_zero hTauSpec6.symm
  refine ⟨symplecticAction2 (β (φ (φ₂ 0))) tauLimit, hact.2.1, scalarLimit / h₀, ?_⟩
  funext z
  rcases z with c | f
  · rw [Sum.elim_inl, hXLeftEq c, hTauAux9 c]
    field_simp
  · rw [Sum.elim_inr, hxW f, hPhiSpec f, div_pow]
    field_simp

theorem theta_frame_closure_recovery : closureFromInputs := by
  intro hA hR hIndexJ hθ hW hD g
  obtain ⟨c, hc0, hc⟩ := hR g
  obtain ⟨M₁, hM₁⟩ := hD g c hc0
  refine ⟨2 * (M₁ + 1), by omega, fun M hM hMCond x hx ⟨T, hT, hχ⟩ => ?_⟩
  have hle : 2 * (M₁ + 1) ≤ M := Nat.le_of_dvd hM hMCond
  obtain ⟨C, δ, hδ, hCD⟩ := hM₁ M (by omega)
  exact mem_theta_frame_image_of_closure hA hIndexJ hθ hW (dvd_trans ⟨M₁ + 1, rfl⟩ hMCond) hM hc0 hc hδ hCD hx
    hT hχ

end ArithmeticCore.AbelianHeights2
