/- Reading edition
Bounds the number of linearly independent weighted homogeneous theta polynomials of
bidegree (j,l) by C·j^{g(g+1)/2}, reducing degree (j,0) to the frame case and transferring
independence to Fourier coefficients.
-/

module
public import P.AbelianHeights.T.ThetaFourierCoefficientDimensionBounds
public import P.AbelianHeights.T.ThetaSeriesMeasureTheory

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

private theorem homogeneous_of_bidegree {g M j l : ℕ}
    {G : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ}
    (hG : G.IsWeightedHomogeneous (thetaBidegree g M) (j, l)) : G.IsHomogeneous (j + l) := by
  intro d hd
  have h1 := congrArg (fun p : ℕ × ℕ => p.1 + p.2) (hG hd)
  simp only [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum] at h1 ⊢
  rw [← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with c | c <;> simp [thetaBidegree]

private theorem vars_subset_inl_of_bidegree_zero {g M j : ℕ}
    {G : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ}
    (hG : G.IsWeightedHomogeneous (thetaBidegree g M) (j, 0)) :
    (G.vars : Set (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M)) ⊆ Set.range Sum.inl := by
  intro v hWitness
  rcases v with c | c
  · exact ⟨c, rfl⟩
  · exfalso
    obtain ⟨d, hd, hIMemSupp⟩ := (mem_vars_iff_mem_support _).mp hWitness
    have h : ∑ i ∈ d.support, (d i • thetaBidegree g M i).2 = 0 := by
      have h0 := hG (mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum] at h0
      rw [← Prod.snd_sum, h0]
    have hle : (d (Sum.inr c) • thetaBidegree g M (Sum.inr c)).2 ≤
        ∑ i ∈ d.support, (d i • thetaBidegree g M i).2 :=
      Finset.single_le_sum (f := fun i => (d i • thetaBidegree g M i).2)
        (fun i _ => Nat.zero_le _) hIMemSupp
    have hWitness : (d (Sum.inr c) • thetaBidegree g M (Sum.inr c)).2 = d (Sum.inr c) := by
      simp [thetaBidegree]
    have hpos := Finsupp.mem_support_iff.mp hIMemSupp
    omega

private def foldThetaVars (g M : ℕ) :
    MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ →ₐ[ℂ]
      MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ :=
  rename (Sum.elim Sum.inl Sum.inl)

private theorem foldThetaVars_weighted_and_eval {g M j : ℕ}
    {G : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ}
    (hG : G.IsWeightedHomogeneous (thetaBidegree g M) (j, 0)) :
    (foldThetaVars g M G).IsWeightedHomogeneous (thetaFrameWeight g M) j ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
        aeval (thetaConstantAndSeries M τ z) G = aeval (thetaFrameCoordinates M τ) (foldThetaVars g M G) := by
  obtain ⟨G', rfl⟩ :=
    exists_rename_eq_of_vars_subset_range G Sum.inl Sum.inl_injective (vars_subset_inl_of_bidegree_zero hG)
  have hG' : G'.IsHomogeneous j := by
    have := homogeneous_of_bidegree hG
    rw [add_zero] at this
    exact (IsHomogeneous.rename_isHomogeneous_iff Sum.inl_injective).mp this
  have hRenameFixed : foldThetaVars g M (rename Sum.inl G') = rename Sum.inl G' := by
    simp only [foldThetaVars, rename_rename, Sum.elim_comp_inl]
  refine ⟨?_, fun τ z => ?_⟩
  · rw [hRenameFixed]
    intro d hd
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
    have hw := hG' hu
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    rw [Finsupp.weight_apply] at hw
    simpa [thetaFrameWeight] using hw
  · rw [hRenameFixed, aeval_rename, aeval_rename]
    congr 1

private theorem card_le_one_of_linIndep_const {P D : Type*} (F : P → D → ℂ) (s : Finset P)
    (hli : LinearIndependent ℂ (fun G : s => F G.1)) (hF : ∀ G ∈ s, ∀ p p', F G p = F G p') :
    s.card ≤ 1 := by
  classical
  by_cases hD : Nonempty D
  · obtain ⟨p₀⟩ := hD
    let W : Submodule ℂ (D → ℂ) := ℂ ∙ (fun _ => (1 : ℂ))
    have hmem : ∀ G : s, F G.1 ∈ W := fun G => by
      refine Submodule.mem_span_singleton.mpr ⟨F G.1 p₀, ?_⟩
      ext p
      simp [hF G.1 G.2 p₀ p]
    have hLinIndep : LinearIndependent ℂ (fun G : s => (⟨F G.1, hmem G⟩ : W)) :=
      LinearIndependent.of_comp W.subtype hli
    have h1 := hLinIndep.fintype_card_le_finrank
    have hW := finrank_span_le_card (R := ℂ) ({fun _ => (1 : ℂ)} : Set (D → ℂ))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at hW
    rw [Fintype.card_coe] at h1
    exact h1.trans hW
  · rcases s.eq_empty_or_nonempty with h | ⟨G, hG⟩
    · simp [h]
    · exact absurd (funext fun p => (hD ⟨p⟩).elim) (hli.ne_zero ⟨G, hG⟩)

private theorem card_le_of_bidegree_zero {g M j : ℕ} (hj : 1 ≤ j) {constS : ℝ}
    (hS : ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (thetaFrameWeight g M) k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} =>
        aeval (thetaFrameCoordinates M τ.1) G.1) →
      (s.card : ℝ) ≤ constS * (k : ℝ) ^ (g * (g + 1) / 2))
    (s : Finset (MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ))
    (hs : ∀ G ∈ s, G.IsWeightedHomogeneous (thetaBidegree g M) (j, 0))
    (hli : LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} × (Fin g → ℂ) =>
          aeval (thetaConstantAndSeries M p.1.1 p.2) G.1)) :
    (s.card : ℝ) ≤ constS * (j : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  set v : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ →
      {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} → ℂ :=
    fun H τ => aeval (thetaFrameCoordinates M τ.1) H with hWitness
  have hLinIndepImg : LinearIndependent ℂ (fun G : s => v (foldThetaVars g M G.1)) := by
    apply LinearIndependent.of_comp
      (LinearMap.funLeft ℂ ℂ (Prod.fst : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} ×
        (Fin g → ℂ) → {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ}))
    convert hli using 1
    funext G p
    simp [LinearMap.funLeft_apply, hWitness, (foldThetaVars_weighted_and_eval (hs G.1 G.2)).2]
  have hinj : Set.InjOn (foldThetaVars g M) s := by
    intro G₁ h₁ G₂ h₂ h
    have := hLinIndepImg.injective (a₁ := ⟨G₁, h₁⟩) (a₂ := ⟨G₂, h₂⟩) (by simp [h])
    exact congrArg Subtype.val this
  have hImageIndependent : LinearIndependent ℂ (fun H : s.image (foldThetaVars g M) => v H.1) := by
    have := LinearIndepOn.image_of_comp (s := (s : Set _)) (foldThetaVars g M) v
      (show LinearIndepOn ℂ (v ∘ foldThetaVars g M) (s : Set _) from hLinIndepImg)
    rw [← Finset.coe_image] at this
    exact this
  have h := hS j hj (s.image (foldThetaVars g M)) (by
    intro H hH
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hH
    exact (foldThetaVars_weighted_and_eval (hs G hG)).1) hImageIndependent
  rwa [Finset.card_image_of_injOn hinj] at h

private theorem continuous_thetaPolyFunction {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ)
    (G : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :
    Continuous (thetaPolyFunction M τ G) := by
  have hp : Continuous fun z => thetaConstantAndSeries M τ z := by
    refine continuous_pi fun v => ?_
    rcases v with c | c
    · exact continuous_const
    · exact (ThetaAnalysis.differentiable_theta_series hτ.2 c).continuous
  exact (MvPolynomial.continuous_eval G).comp hp

private theorem fourierCoeffs_linear_comb {g M l : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ)
    {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    (G : ι → MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ) :
    thetaPolyFourierCoeffs M l τ (∑ i ∈ t, c i • G i) =
      ∑ i ∈ t, c i • thetaPolyFourierCoeffs M l τ (G i) := by
  funext a
  have key : ∀ e : (Fin g → ℝ) → ℂ, Continuous e →
      ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
          thetaPolyFunction M τ (∑ i ∈ t, c i • G i) (fun k => (M : ℂ) * x k) * e x =
        ∑ i ∈ t, c i * ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
          thetaPolyFunction M τ (G i) (fun k => (M : ℂ) * x k) * e x := by
    intro e he
    have hint : ∀ i, IntegrableOn (fun x : Fin g → ℝ =>
        thetaPolyFunction M τ (G i) (fun k => (M : ℂ) * x k) * e x)
        (Set.univ.pi fun _ : Fin g => Set.Icc (0 : ℝ) 1) := by
      intro i
      refine ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc) ?_
      refine Continuous.continuousOn (((continuous_thetaPolyFunction hτ (G i)).comp ?_).mul he)
      exact continuous_pi fun k => continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply k))
    have hEvalSum : ∀ z, thetaPolyFunction M τ (∑ i ∈ t, c i • G i) z =
        ∑ i ∈ t, c i * thetaPolyFunction M τ (G i) z := by
      intro z
      simp [thetaPolyFunction, map_sum, smul_eq_mul]
    have hFunEq : (fun x : Fin g → ℝ =>
        thetaPolyFunction M τ (∑ i ∈ t, c i • G i) (fun k => (M : ℂ) * x k) * e x) =
        fun x => ∑ i ∈ t, c i * (thetaPolyFunction M τ (G i) (fun k => (M : ℂ) * x k) * e x) := by
      funext x
      rw [hEvalSum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [hFunEq, integral_finsetSum _ fun i _ => (hint i).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have he : Continuous fun x : Fin g → ℝ => Complex.exp (-(2 * Real.pi * Complex.I) *
      ∑ k, (((a k : ℕ) : ℤ) : ℂ) * x k) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _
      fun k _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k))))
  have := key _ he
  simp only [thetaPolyFourierCoeffs, scaledFourierCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact this

private theorem linIndep_fourierCoeffs_of_linIndep {g M j l : ℕ} (hM : 0 < M) (hl : 1 ≤ l)
    (hDataZ : fourierCoeffsDetermineThetaPoly)
    (s : Finset (MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ))
    (hs : ∀ G ∈ s, G.IsWeightedHomogeneous (thetaBidegree g M) (j, l))
    (hli : LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} × (Fin g → ℂ) =>
          aeval (thetaConstantAndSeries M p.1.1 p.2) G.1)) :
    LinearIndependent ℂ (fun G : s =>
      fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} =>
        thetaPolyFourierCoeffs M l τ.1 G.1) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  apply hli c
  funext p
  obtain ⟨⟨τ, hτ⟩, z⟩ := p
  have hG : (∑ i : s, c i • i.1).IsWeightedHomogeneous (thetaBidegree g M) (j, l) := by
    rw [← mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hs i.1 i.2))
  have hSumZero : thetaPolyFourierCoeffs M l τ (∑ i : s, c i • i.1) = 0 := by
    rw [fourierCoeffs_linear_comb hτ]
    have := congrFun hc ⟨τ, hτ⟩
    simpa [Finset.sum_apply] using this
  have := congrFun (hDataZ g M j l _ τ hM hl hG hτ hSumZero) z
  simpa [thetaPolyFunction, map_sum, Finset.sum_apply] using this

theorem dimension_bound_from_fourier : dimensionBoundFromFourier := by
  intro hS hDataZ hC g M
  obtain ⟨constS, hSBound⟩ := hS g M
  obtain ⟨constC, hKC⟩ := hC g M
  refine ⟨max 1 (max constS constC), fun j l s hs hli => ?_⟩
  have hbase : (1 : ℝ) ≤ ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) :=
    one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 _)
  have hconst : s.card ≤ 1 →
      (s.card : ℝ) ≤ max 1 (max constS constC) * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := by
    intro h
    have h' : (s.card : ℝ) ≤ 1 := by exact_mod_cast h
    have := le_max_left (1 : ℝ) (max constS constC)
    nlinarith
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine hconst (card_le_one_of_linIndep_const
      (fun (G : MvPolynomial (ThetaCharacteristic g 0 ⊕ ThetaCharacteristic g 0) ℂ)
        (p : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} × (Fin g → ℂ)) =>
          aeval (thetaConstantAndSeries 0 p.1.1 p.2) G) s hli fun G _ p p' => ?_)
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have hp : p = p' :=
        Prod.ext (Subtype.ext (Matrix.ext fun i => Fin.elim0 i)) (funext fun i => Fin.elim0 i)
      rw [hp]
    · have hBaseEq : thetaConstantAndSeries 0 p.1.1 p.2 = thetaConstantAndSeries 0 p'.1.1 p'.2 := by
        funext v
        rcases v with c | c <;> exact (c.1 ⟨0, hg⟩).elim0
      rw [hBaseEq]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine hconst (card_le_one_of_linIndep_const
        (fun (G : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ)
          (p : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ} × (Fin g → ℂ)) =>
            aeval (thetaConstantAndSeries M p.1.1 p.2) G) s hli fun G hG p p' => ?_)
      have hGConst : G = C (G.coeff 0) := by
        by_cases h0 : G = 0
        · simp [h0]
        · exact totalDegree_eq_zero_iff_eq_C.mp
            ((homogeneous_of_bidegree (hs G hG)).totalDegree h0)
      rw [hGConst]
      simp
    · have h := card_le_of_bidegree_zero hj (fun k hk => hSBound k hk) s hs hli
      have hj1 :
          (j : ℝ) ^ (g * (g + 1) / 2) ≤ ((j + 0 + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := by
        calc (j : ℝ) ^ (g * (g + 1) / 2) ≤ ((j + 0 + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) _
          _ ≤ _ :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.le_add_left 1 _) (Nat.le_add_right _ _)
      have hPowNonneg : (0 : ℝ) ≤ (j : ℝ) ^ (g * (g + 1) / 2) := by positivity
      have hK : constS ≤ max 1 (max constS constC) := (le_max_left _ _).trans (le_max_right _ _)
      have hK0 : (0 : ℝ) ≤ max 1 (max constS constC) := le_trans zero_le_one (le_max_left _ _)
      calc (s.card : ℝ) ≤ constS * (j : ℝ) ^ (g * (g + 1) / 2) := h
        _ ≤ max 1 (max constS constC) * (j : ℝ) ^ (g * (g + 1) / 2) :=
            mul_le_mul_of_nonneg_right hK hPowNonneg
        _ ≤ _ := mul_le_mul_of_nonneg_left hj1 hK0
  · have h := hKC j l hl s hs (linIndep_fourierCoeffs_of_linIndep hM hl hDataZ s hs hli)
    have hK : constC ≤ max 1 (max constS constC) := (le_max_right _ _).trans (le_max_right _ _)
    calc (s.card : ℝ) ≤ constC * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := h
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by linarith)

end ArithmeticCore.AbelianHeights2
