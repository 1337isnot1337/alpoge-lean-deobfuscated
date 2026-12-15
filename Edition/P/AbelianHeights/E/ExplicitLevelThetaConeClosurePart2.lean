/- Reading edition
Repeats the limit argument for rescaled reduced theta points and proves a cone closure
statement at an explicit level obtained from reduction constants and frame-level bounds.
-/

module
public import P.AbelianHeights.T.ThetaLevelThresholdInterfacesPart2

public import P.AbelianHeights.T.ThetaStructureRoadmapStatements

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial Filter Topology

private theorem exists_constant_subsequence {β : Type*} [Finite β] (f : ℕ → β) :
    ∃ b, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, f (φ n) = b := by
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber f
  have h : ∃ᶠ n in atTop, f n = b :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hb)
  obtain ⟨φ, hφ, hFreq⟩ := extraction_of_frequently_atTop h
  exact ⟨b, φ, hφ, hFreq⟩

private theorem siegel_action_one2 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticAction2 1 τ = τ := by
  have hOneTopLeft : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j
    simp [toBlocks₂₁, one_apply]
  have hOneBottomRight : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j
    simp [toBlocks₂₂, one_apply]
  simp [symplecticAction2, symplecticNumerator, symplecticDenominator, hOneTopLeft, h12, h21, hOneBottomRight]

private theorem source_siegel_of_limit_of_reduced {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : ℕ → Matrix (Fin g) (Fin g) ℂ} {σ : Matrix (Fin g) (Fin g) ℂ}
    (hsymm : ∀ k, (τ k).IsSymm) (hClosedReduced : ∀ k, isMinkowskiReduced c (τ k))
    (hlim : ∀ i j, Tendsto (fun k => τ k i j) atTop (𝓝 (σ i j))) : sourceSiegel σ := by
  have hIndexEq10 : ∀ i j, Tendsto (fun k => (τ k i j).im) atTop (𝓝 (σ i j).im) := fun i j =>
    (Complex.continuous_im.tendsto _).comp (hlim i j)
  have hsym : σ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((hlim j i).congr fun k => (hsymm k).apply i j) (hlim i j)
  have hdiag : ∀ i, c ≤ (σ i i).im := fun i => ge_of_tendsto' (hIndexEq10 i i) fun k => (hClosedReduced k).1 i
  have hImQuadLe : ∀ m : Fin g → ℝ,
      c * ∑ i, (σ i i).im * m i ^ 2 ≤ m ⬝ᵥ σ.map Complex.im *ᵥ m := by
    intro m
    refine le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => (hIndexEq10 i i).mul_const _)) ?_
      fun k => (hClosedReduced k).2.2.1 m
    simp only [dotProduct, mulVec, Matrix.map_apply]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ => (hIndexEq10 i j).mul tendsto_const_nhds)
  refine ⟨hsym, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [hsym.apply i j]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    have hi' : m i ≠ 0 := hi
    have h1 : 0 < (σ i i).im * m i ^ 2 := mul_pos (hc.trans_le (hdiag i)) (by positivity)
    have h2 : (σ i i).im * m i ^ 2 ≤ ∑ j, (σ j j).im * m j ^ 2 :=
      Finset.single_le_sum (f := fun j => (σ j j).im * m j ^ 2)
        (fun j _ => mul_nonneg (hc.le.trans (hdiag j)) (sq_nonneg _)) (Finset.mem_univ i)
    rw [star_trivial]
    nlinarith [hImQuadLe m]

private noncomputable def halfDiagEntry {g : ℕ} (Δ : Matrix (Fin g) (Fin g) ℂ)
    (p : SymmetricIndex g) : ℂ :=
  if p.1.1 = p.1.2 then Δ p.1.1 p.1.2 / 2 else Δ p.1.1 p.1.2

private theorem sum_symmetricCoords_smul_direction {g : ℕ} {Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) :
    ∑ p, halfDiagEntry Δ p • symmetricDirection p = Δ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, symmetricDirection, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases le_or_gt i j with hij | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
    · by_cases h : i = j
      · subst h
        simp [halfDiagEntry]
        ring
      · simp [halfDiagEntry, h, Ne.symm h]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hNonzero
      have h1 : ¬ (a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact hNonzero rfl
      have h2 : ¬ (b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        obtain rfl : a = b := le_antisymm hab hij
        exact hNonzero rfl
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [halfDiagEntry, hij.ne, hij.ne', hΔ.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hNonzero
      have h1 : ¬ (a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (hab.trans_lt hij) (lt_irrefl _)
      have h2 : ¬ (b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact hNonzero rfl
      simp [h1, h2]
    · simp

private theorem tendsto_thetaConstant_of_tendsto {g M : ℕ} (hsmooth : thetaConstantLocalSmoothness)
    {τ : ℕ → Matrix (Fin g) (Fin g) ℂ} {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : sourceSiegel σ)
    (hsymm : ∀ k, (τ k).IsSymm) (hlim : ∀ i j, Tendsto (fun k => τ k i j) atTop (𝓝 (σ i j)))
    (c : ThetaCharacteristic g M) :
    Tendsto (fun k => thetaConstant M (τ k) c) atTop (𝓝 (thetaConstant M σ c)) := by
  obtain ⟨ε, hε, -, hdiff⟩ := hsmooth g M σ hσ
  have hcont : ContinuousAt (fun t => thetaConstant M (perturbedPeriod σ t) c) 0 :=
    (hdiff c).continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
  have ht : Tendsto (fun k => halfDiagEntry (τ k - σ)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    have h0 : Tendsto (fun k => (τ k - σ) p.1.1 p.1.2) atTop (𝓝 0) := by
      simpa using (hlim p.1.1 p.1.2).sub_const (σ p.1.1 p.1.2)
    unfold halfDiagEntry
    split_ifs
    · simpa using h0.div_const 2
    · exact h0
  have hZeroEq : perturbedPeriod σ 0 = σ := by simp [perturbedPeriod]
  have h := hcont.tendsto.comp ht
  simp only [Function.comp_def, hZeroEq] at h
  refine h.congr fun k => ?_
  rw [perturbedPeriod, sum_symmetricCoords_smul_direction ((hsymm k).sub hσ.1), add_sub_cancel]

private def reducedThetaBounds (g M : ℕ) (c C δ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → isMinkowskiReduced c τ →
    (∃ c' : ThetaCharacteristic g M, δ ≤ ‖thetaConstant M τ c'‖) ∧
    (∀ c' : ThetaCharacteristic g M, ‖thetaConstant M τ c'‖ ≤ C) ∧
    ∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T →
      ‖eval (thetaConstantVector M τ) (characteristicMonomial T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

private theorem exists_limit_theta_representation {g M : ℕ} {c C δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hsmooth : thetaConstantLocalSmoothness) (hBounds17 : reducedThetaBounds g M c C δ)
    (π : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) {ζ : ThetaCharacteristic g M → ℂ}
    (hζ : ∀ c', ‖ζ c'‖ = 1) {T : Finset (ThetaCharacteristic g M)}
    (hComplete5 : isCompleteCharacteristicSystem M (T.map π.toEmbedding))
    {u : ℕ → ThetaCharacteristic g M → ℂ} {x : ThetaCharacteristic g M → ℂ}
    (hDistUXLe : Tendsto u atTop (𝓝 x)) (hNeZero17 : eval x (characteristicMonomial T) ≠ 0)
    {σ : ℕ → Matrix (Fin g) (Fin g) ℂ} (hσ : ∀ n, sourceSiegel (σ n))
    (hReduced15 : ∀ n, isMinkowskiReduced c (σ n)) {μ : ℕ → ℂ}
    (hu : ∀ n c', u n c' = μ n * ((ζ c')⁻¹ * thetaConstant M (σ n) (π c'))) :
    ∃ σ' : Matrix (Fin g) (Fin g) ℂ, sourceSiegel σ' ∧ ∃ μ' : ℂ,
      ∀ c', x c' = μ' * ((ζ c')⁻¹ * thetaConstant M σ' (π c')) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u hDistUXLe)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ ⟨0, rfl⟩)
  have hUBounded : ∀ n c', ‖u n c'‖ ≤ B := fun n c' => (norm_le_pi_norm (u n) c').trans (hB _ ⟨n, rfl⟩)
  have hnorm : ∀ n c', ‖u n c'‖ = ‖μ n‖ * ‖thetaConstant M (σ n) (π c')‖ := fun n c' => by
    rw [hu, norm_mul, norm_mul, norm_inv, hζ, inv_one, one_mul]
  have hμ : ∀ n, ‖μ n‖ ≤ B / δ := fun n => by
    obtain ⟨c1, hc1⟩ := (hBounds17 _ (hσ n) (hReduced15 n)).1
    rw [le_div_iff₀ hδ]
    calc ‖μ n‖ * δ ≤ ‖μ n‖ * ‖thetaConstant M (σ n) c1‖ :=
          mul_le_mul_of_nonneg_left hc1 (norm_nonneg _)
      _ = ‖u n (π.symm c1)‖ := by rw [hnorm, π.apply_symm_apply]
      _ ≤ B := hUBounded _ _
  have hEvalNormEq : ∀ n, ‖eval (u n) (characteristicMonomial T)‖ =
      ‖μ n‖ ^ T.card * ‖eval (thetaConstantVector M (σ n)) (characteristicMonomial (T.map π.toEmbedding))‖ :=
    fun n => by
      simp only [characteristicMonomial, map_prod, eval_X, norm_prod, Finset.prod_map, hnorm,
        Finset.prod_mul_distrib, Finset.prod_const]
      rfl
  set η := ‖eval x (characteristicMonomial T)‖ / 2 with hEtaDef
  have hη : 0 < η := half_pos (norm_pos_iff.mpr hNeZero17)
  have hEvalEventually : ∀ᶠ n in atTop, η < ‖eval (u n) (characteristicMonomial T)‖ := by
    have h : Tendsto (fun n => ‖eval (u n) (characteristicMonomial T)‖) atTop
        (𝓝 ‖eval x (characteristicMonomial T)‖) :=
      (((MvPolynomial.continuous_eval _).tendsto x).comp hDistUXLe).norm
    exact h.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hNeZero17)))
  set K := (B / δ) ^ T.card * C with hKDef
  set R := K / (η * δ) with hRDef
  have hTraceImLe : ∀ n, η < ‖eval (u n) (characteristicMonomial T)‖ → ∑ i, (σ n i i).im ≤ R := fun n hn => by
    set t := ∑ i, (σ n i i).im
    have h1 := (hBounds17 _ (hσ n) (hReduced15 n)).2.2 _ hComplete5
    have hC : 0 ≤ C :=
      (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp ((norm_nonneg _).trans h1)
    have h2 : η < K * Real.exp (-(δ * t)) := calc
      η < ‖eval (u n) (characteristicMonomial T)‖ := hn
      _ = ‖μ n‖ ^ T.card * ‖eval (thetaConstantVector M (σ n)) (characteristicMonomial (T.map π.toEmbedding))‖ :=
        hEvalNormEq n
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * t))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ n) _) h1 (norm_nonneg _)
          (by positivity)
      _ = K * Real.exp (-(δ * t)) := by rw [hKDef, mul_assoc]
    have h3 : η * Real.exp (δ * t) < K := by
      have h := mul_lt_mul_of_pos_right h2 (Real.exp_pos (δ * t))
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
    have h4 : η * (δ * t + 1) ≤ η * Real.exp (δ * t) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hη.le
    rw [hRDef, le_div_iff₀ (mul_pos hη hδ)]
    nlinarith
  set r := 1 / 2 + R / c with hrDef2
  have hEntryBound : ∀ n, ∑ i, (σ n i i).im ≤ R → ∀ i j, ‖σ n i j‖ ≤ r := fun n ht i j => by
    have hii : (σ n i i).im ≤ R :=
      (Finset.single_le_sum (f := fun k => (σ n k k).im)
        (fun k _ => hc.le.trans ((hReduced15 n).1 k)) (Finset.mem_univ i)).trans ht
    have hIndexEq10 : |(σ n i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact ((hReduced15 n).2.1 i j).trans ((min_le_left _ _).trans hii)
    calc ‖σ n i j‖ ≤ |(σ n i j).re| + |(σ n i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ r := add_le_add ((hReduced15 n).2.2.2 i j) hIndexEq10
  let w : ℕ → ℂ × (Fin g → Fin g → ℂ) := fun n => (μ n, fun i j => σ n i j)
  let S : Set (ℂ × (Fin g → Fin g → ℂ)) := Metric.closedBall (0 : ℂ) (B / δ) ×ˢ
    Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Metric.closedBall (0 : ℂ) r
  have hS : IsCompact S := (isCompact_closedBall _ _).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have hFreqMem : ∃ᶠ n in atTop, w n ∈ S := (hEvalEventually.mono fun n hn =>
    ⟨mem_closedBall_zero_iff.mpr (hμ n), fun i _ j _ =>
      mem_closedBall_zero_iff.mpr (hEntryBound n (hTraceImLe n hn) i j)⟩).frequently
  obtain ⟨⟨μ', σ'⟩, -, ψ, hψ, hlim⟩ := hS.tendsto_subseq' hFreqMem
  have hMuLim : Tendsto (fun k => μ (ψ k)) atTop (𝓝 μ') := (continuous_fst.tendsto _).comp hlim
  have hSigmaLim : ∀ i j, Tendsto (fun k => σ (ψ k) i j) atTop (𝓝 (σ' i j)) := fun i j => by
    have hcont : Continuous fun p : ℂ × (Fin g → Fin g → ℂ) => p.2 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    exact (hcont.tendsto _).comp hlim
  have hσ' : sourceSiegel (σ' : Matrix (Fin g) (Fin g) ℂ) :=
    source_siegel_of_limit_of_reduced hc (fun k => (hσ (ψ k)).1) (fun k => hReduced15 (ψ k)) hSigmaLim
  refine ⟨σ', hσ', μ', fun c' => ?_⟩
  have h1 : Tendsto (fun k => u (ψ k) c') atTop (𝓝 (x c')) :=
    ((continuous_apply c').tendsto x).comp (hDistUXLe.comp hψ.tendsto_atTop)
  have h2 : Tendsto (fun k => u (ψ k) c') atTop
      (𝓝 (μ' * ((ζ c')⁻¹ * thetaConstant M σ' (π c')))) := by
    simp only [hu]
    exact hMuLim.mul (tendsto_const_nhds.mul
      (tendsto_thetaConstant_of_tendsto hsmooth hσ' (fun k => (hσ (ψ k)).1) hSigmaLim _))
  exact tendsto_nhds_unique h1 h2

public theorem theta_cone_closure_explicit_level : FaltingsHeightBounds.ClosureLevelFromDecay := by
  intro c₀ L hact hClosedReduced hActBound hsmooth hMBound g
  obtain ⟨hc, hcBound⟩ := hClosedReduced g
  have hM₁ := hMBound g _ hc
  beta_reduce
  generalize L g (c₀ g) = M₁ at hM₁ ⊢
  generalize c₀ g = c at hc hcBound hM₁
  refine ⟨by positivity, fun M hM hdvd x hx ⟨T, hT, hNeZero17⟩ => ?_⟩
  have hM2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have hMLe : M₁ ≤ M := (le_max_left _ _).trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_of_dvd hM hdvd))
  obtain ⟨C, δ, hδ, hBounds17⟩ := hM₁ M hMLe
  obtain ⟨u, hu, hDistUXLe⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ lam hLamBound using hu
  choose γ hγ hFundDomain2 using fun n => hcBound (τ n) (hτ n)
  choose π ζ hζ hComplete5 hspec using fun n => hActBound g M hM2 (γ n) (hγ n)
  choose s A N hs hA heq using fun n => hspec n (τ n) (hτ n)
  have hθ : ∀ n c', thetaConstant M (symplecticAction2 (γ n) (τ n)) (π n c') =
      s n * ζ n c' * thetaConstant M (τ n) c' := fun n c' => by
    simpa [thetaConstant] using heq n 0 c'
  have hpos : 0 < 8 * M ^ 2 := by positivity
  let S : Set ℂ := {z | z ^ (8 * M ^ 2) = 1}
  have hS : S.Finite := (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset
    fun z hz =>
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hpos).mpr hz))
  have : Finite S := hS.to_subtype
  obtain ⟨⟨π₀, zetaZero⟩, φ, hφ, hSubseqEq⟩ :=
    exists_constant_subsequence fun n => (π n, fun c' => (⟨ζ n c', hζ n c'⟩ : S))
  have hPiConst : ∀ n, π (φ n) = π₀ := fun n => congrArg Prod.fst (hSubseqEq n)
  have hZetaConst : ∀ n c', ζ (φ n) c' = zetaZero c' := fun n c' =>
    congrArg (fun p : (ThetaCharacteristic g M ≃ ThetaCharacteristic g M) × (ThetaCharacteristic g M → S) =>
      (p.2 c' : ℂ)) (hSubseqEq n)
  have hZetaNorm : ∀ c', ‖(zetaZero c' : ℂ)‖ = 1 := fun c' => norm_eq_one_of_pow_eq_one (zetaZero c').2 hpos.ne'
  have hZetaNe : ∀ c', (zetaZero c' : ℂ) ≠ 0 := fun c' h => by simpa [h] using hZetaNorm c'
  have key : ∀ n c', u (φ n) c' = lam (φ n) * (s (φ n))⁻¹ *
      ((zetaZero c' : ℂ)⁻¹ * thetaConstant M (symplecticAction2 (γ (φ n)) (τ (φ n))) (π₀ c')) :=
    fun n c' => by
      rw [hLamBound, ← hPiConst n, hθ, hZetaConst]
      have h1 := hs (φ n)
      have h2 := hZetaNe c'
      simp only [Pi.smul_apply, smul_eq_mul, thetaConstantVector]
      field_simp
  have hInvariant : isCompleteCharacteristicSystem M (T.map π₀.toEmbedding) := by
    simpa only [hPiConst 0] using hComplete5 (φ 0) T hT
  obtain ⟨σ', hσ', μ', hx'⟩ := exists_limit_theta_representation hc hδ hsmooth hBounds17 π₀ hZetaNorm hInvariant
    (hDistUXLe.comp hφ.tendsto_atTop) hNeZero17 (fun n => (hact g _ (hγ (φ n)) _ (hτ (φ n))).2.1)
    (fun n => hFundDomain2 (φ n)) key
  let G : symplecticGroup (Fin g) ℤ := ⟨γ (φ 0), hγ (φ 0)⟩
  obtain ⟨-, hAct, hcomp⟩ := hact g (G⁻¹).1 (G⁻¹).2 σ' hσ'
  have hGammaInv : γ (φ 0) * (G⁻¹).1 = 1 := by
    change ((G * G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1
    rw [mul_inv_cancel]
    rfl
  have hActInv : symplecticAction2 (γ (φ 0)) (symplecticAction2 (G⁻¹).1 σ') = σ' := by
    rw [← hcomp _ (hγ (φ 0)), hGammaInv, siegel_action_one2]
  obtain ⟨s'', A'', N'', hs'', -, hSpec⟩ := hspec (φ 0) _ hAct
  refine ⟨_, hAct, μ' * s'', funext fun c' => ?_⟩
  have h := hSpec 0 c'
  simp only [mulVec_zero, zero_dotProduct, mul_zero, Complex.exp_zero, mul_one, hActInv, hPiConst,
    hZetaConst] at h
  rw [hx' c']
  change μ' * ((zetaZero c' : ℂ)⁻¹ * thetaSeries M σ' 0 (π₀ c')) =
    μ' * s'' * thetaSeries M (symplecticAction2 (G⁻¹).1 σ') 0 c'
  rw [h]
  have h2 := hZetaNe c'
  field_simp

end ArithmeticCore.AbelianHeights2
