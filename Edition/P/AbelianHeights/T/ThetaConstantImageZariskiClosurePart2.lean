/- Reading edition
Shows that the theta constant image fills its Zariski closure near generic points, using a
preconnectedness and open-closed argument, then assembles this into a product bound for
the level functions.
-/

module
public import P.AbelianHeights.T.ThetaLevelThresholdInterfacesPart2

public import P.AbelianHeights.T.ThetaStructureRoadmapStatements

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

private theorem card_symmetric_index_eq (g : ℕ) : Fintype.card (SymmetricIndex g) = g * (g + 1) / 2 := by
  have hSumEq37 : ∀ b : Fin g, (∑ a : Fin g, if a ≤ b then 1 else 0) = (b : ℕ) + 1 := fun b => by
    rw [← Finset.card_filter, ← Fin.card_Iic b]
    congr 1
    ext a
    simp
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hcard : Fintype.card (SymmetricIndex g) = ∑ i ∈ Finset.range g, (i + 1) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
    simp_rw [hSumEq37]
    exact Fin.sum_univ_eq_sum_range (fun i => i + 1) g
  have := hsum g
  omega

private theorem aeval_eq_eval2 {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p := rfl

private theorem eval_aeval_eq_eval_comp6 {ι σ : Type} (y : ι → ℂ) (q : σ → MvPolynomial ι ℂ)
    (R : MvPolynomial σ ℂ) : eval y (aeval q R) = eval (fun j => eval y (q j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

private theorem theta_image_subset_zero_locus (g M : ℕ) :
    thetaConstantCone g M ⊆ zeroLocus ℂ (thetaConstantVanishingIdeal g M) :=
  fun _ hx _ hp => hp _ hx

private theorem eval_zero_monomial_product_eq_zero {g M : ℕ} {T : Finset (ThetaCharacteristic g M)}
    (hT : isCompleteCharacteristicSystem M T) : eval 0 (characteristicMonomial T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [characteristicMonomial, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem presentation_dim_le_of_relation {g M d : ℕ} (hTraceEq12 : thetaAlgebraicDependence)
    {h : MvPolynomial (ThetaCharacteristic g M) ℂ} {𝒢 : PrimitiveElementPresentation (ThetaCharacteristic g M) d}
    (h𝒢 : 𝒢.IsGenericProjection (thetaConstantVanishingIdeal g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := hTraceEq12 g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

private theorem continuous_chartPairEval2 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => nestedEval F p.1 p.2 := by
  simp only [nestedEval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem generic_locus_is_preconnected {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : PrimitiveElementPresentation ι d} (hConnected3 : SeparableCoverConnected)
    (h𝒢 : 𝒢.IsGenericProjection P h) :
    IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0}) := by
  obtain ⟨hIrrSpec, hirr, hD, -, -, hNumSpec, hnum, hlift, hsep⟩ := h𝒢
  have hC := (hConnected3 d 𝒢.eqn 𝒢.additional_joint_input_proof hIrrSpec hirr hD hsep).isPreconnected
  let ψ : (Fin d → ℂ) × ℂ → ι → ℂ := fun p i => nestedEval (𝒢.polys i) p.1 p.2 / eval p.1 𝒢.additional_joint_input_proof
  have hψ : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 →
      ψ (𝒢.coordProjection2 x, eval x 𝒢.sep) = x := fun x hx hs => funext fun i => by
    change nestedEval (𝒢.polys i) (𝒢.coordProjection2 x) (eval x 𝒢.sep) / eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof = x i
    rw [div_eq_iff hs, mul_comm]
    exact ((hnum x hx hs).2 i).symm
  have himage : ψ '' {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.additional_joint_input_proof ≠ 0 ∧ nestedEval 𝒢.eqn p.1 p.2 = 0} =
      zeroLocus ℂ P ∩ {x | eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0} := by
    ext x
    constructor
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
      obtain ⟨x, hx, rfl, rfl⟩ := hlift s y hs hy
      rw [hψ x hx hs]
      exact ⟨hx, hs⟩
    · rintro ⟨hx, hs⟩
      exact ⟨(𝒢.coordProjection2 x, eval x 𝒢.sep), ⟨hs, hNumSpec x hx⟩, hψ x hx hs⟩
  rw [← himage]
  refine hC.image ψ (continuousOn_pi.2 fun i => ?_)
  exact (continuous_chartPairEval2 _).continuousOn.div
    ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1

private theorem subset_of_open_closed_in_preconnected {X : Type*} [TopologicalSpace X] {W K : Set X}
    (hW : IsPreconnected W) (hopen : ∀ x ∈ W ∩ K, ∃ O ∈ nhds x, W ∩ O ⊆ K)
    (hclosed : W ∩ closure K ⊆ K) (hNonzero : (W ∩ K).Nonempty) : W ⊆ K := by
  have := isPreconnected_iff_preconnectedSpace.1 hW
  let S : Set W := {y | (y : X) ∈ K}
  have hS : IsClopen S := by
    constructor
    · have hSc : S = Subtype.val ⁻¹' closure K := by
        ext y
        exact ⟨fun hy => subset_closure hy, fun hy => hclosed ⟨y.2, hy⟩⟩
      rw [hSc]
      exact isClosed_closure.preimage continuous_subtype_val
    · rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨O, hO, hOSub2⟩ := hopen y ⟨y.2, hy⟩
      exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
        fun z hz => hOSub2 ⟨z.2, hz⟩
  obtain ⟨x, hxW, hxK⟩ := hNonzero
  have huniv := (isClopen_iff.1 hS).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨⟨x, hxW⟩, hxK⟩)
  intro y hy
  have hyS : (⟨y, hy⟩ : W) ∈ S := huniv ▸ Set.mem_univ _
  exact hyS

private theorem theta_image_locally_full_at_generic {g M d : ℕ} (hInput34 : thetaConstantLocalSmoothness)
    (hOpenMap : ImmersionImageOpenInZeroLocus) {h : MvPolynomial (ThetaCharacteristic g M) ℂ}
    {𝒢 : PrimitiveElementPresentation (ThetaCharacteristic g M) d} (h𝒢 : 𝒢.IsGenericProjection (thetaConstantVanishingIdeal g M) h)
    (hd : d ≤ g * (g + 1) / 2 + 1) (h0 : eval 0 h = 0)
    (hNonvanishing13 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∃ f : Frame g M, thetaFrameDeterminant M τ f ≠ 0)
    {x : ThetaCharacteristic g M → ℂ} (hxK : x ∈ thetaConstantCone g M)
    (hxD : eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (thetaConstantVanishingIdeal g M) ∩ O ⊆ thetaConstantCone g M := by
  obtain ⟨τ, hτ, s, rfl⟩ := hxK
  have hNonzero2 := theta_image_subset_zero_locus g M ⟨τ, hτ, s, rfl⟩
  have hs : s ≠ 0 := by
    rintro rfl
    exact (h𝒢.2.2.2.2.2.2.1 _ hNonzero2 hxD).1 (by rw [zero_smul]; exact h0)
  obtain ⟨ε, hε, hSmooth, hsmooth⟩ := hInput34 g M τ hτ
  obtain ⟨f, hf⟩ := hNonvanishing13 τ hτ
  let θ : ThetaCharacteristic g M → (SymmetricIndex g → ℂ) → ℂ :=
    fun c t => thetaConstant M (perturbedPeriod τ t) c
  let Φ : ℂ × (SymmetricIndex g → ℂ) → ThetaCharacteristic g M → ℂ := fun w c => w.1 * θ c w.2
  have hTranslateZero : perturbedPeriod τ 0 = τ := by simp [perturbedPeriod]
  have hΦ : ∀ w, Φ w = w.1 • thetaConstantVector M (perturbedPeriod τ w.2) := fun w => rfl
  have hPhiZero : Φ (s, 0) = s • thetaConstantVector M τ := by rw [hΦ, hTranslateZero]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero).hasFDerivAt
  have hTwoPiINe : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hFderivTheta : ∀ c p, fderiv ℂ (θ c) 0 (Pi.single p 1) =
      2 * Real.pi * I * normalizedThetaDerivative M τ c p := fun c p => by
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : SymmetricIndex g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : SymmetricIndex g → ℂ)
    have hc := (hdiff c).comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : (θ c ∘ fun z : ℂ => z • (Pi.single p 1 : SymmetricIndex g → ℂ)) =
        fun z => thetaConstant M (τ + z • symmetricDirection p) c := by
      funext z
      simp only [Function.comp, θ, perturbedPeriod]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [normalizedThetaDerivative, hc.deriv]
    field_simp
  have hD : ∀ c (v : SymmetricIndex g → ℂ), fderiv ℂ (θ c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * normalizedThetaDerivative M τ c p) := fun c v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show (Pi.single p (v p) : SymmetricIndex g → ℂ) = v p • Pi.single p 1 by
      ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, hFderivTheta]
  have hPhiDeriv : HasFDerivAt Φ (ContinuousLinearMap.pi fun c =>
      s • (fderiv ℂ (θ c) 0).comp (ContinuousLinearMap.snd ℂ ℂ (SymmetricIndex g → ℂ)) +
        θ c 0 • ContinuousLinearMap.fst ℂ ℂ (SymmetricIndex g → ℂ)) (s, 0) :=
    hasFDerivAt_pi.2 fun c => by
      have h1 : HasFDerivAt (fun w : ℂ × (SymmetricIndex g → ℂ) => w.1)
          (ContinuousLinearMap.fst ℂ ℂ (SymmetricIndex g → ℂ)) (s, 0) := hasFDerivAt_fst
      have h2 := (hdiff c).comp ((s, 0) : ℂ × (SymmetricIndex g → ℂ))
        (hasFDerivAt_snd (𝕜 := ℂ) (p := ((s, 0) : ℂ × (SymmetricIndex g → ℂ))))
      exact h1.mul h2
  have hinj : Function.Injective (fderiv ℂ Φ (s, 0)) := by
    rw [hPhiDeriv.fderiv, injective_iff_map_eq_zero]
    rintro ⟨μ, v⟩ hKerMem
    have hSumEq37 : ∀ c, s * fderiv ℂ (θ c) 0 v + thetaConstant M τ c * μ = 0 := fun c => by
      have := congrFun hKerMem c
      simpa [θ, hTranslateZero] using this
    let u : Option (SymmetricIndex g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have hu : (Matrix.of fun a t : Option (SymmetricIndex g) =>
        t.elim (thetaConstant M τ (f a)) fun p => normalizedThetaDerivative M τ (f a) p) *ᵥ u = 0 := by
      funext a
      rw [Pi.zero_apply, ← hSumEq37 (f a), hD, mulVec, dotProduct, Fintype.sum_option, Finset.mul_sum,
        add_comm]
      simp only [of_apply, Option.elim, u]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero hf hu
    have hμ : μ = 0 := congrFun hu0 none
    have hvZero : v = 0 := funext fun p => by
      have := congrFun hu0 (some p)
      simpa [u, hs, Real.pi_ne_zero, I_ne_zero] using this
    rw [hμ, hvZero]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ Metric.ball 0 ε) :=
    contDiffOn_pi.2 fun c => contDiffOn_fst.mul ((hsmooth c).comp contDiffOn_snd fun w hw => hw.2)
  have hmaps : ∀ w ∈ Set.univ ×ˢ Metric.ball (0 : SymmetricIndex g → ℂ) ε,
      Φ w ∈ zeroLocus ℂ (thetaConstantVanishingIdeal g M) := fun w hw =>
    theta_image_subset_zero_locus g M
      ⟨perturbedPeriod τ w.2, hSmooth _ (mem_ball_zero_iff.1 hw.2), w.1, hΦ w⟩
  have hdim : d ≤ Module.finrank ℂ (ℂ × (SymmetricIndex g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      card_symmetric_index_eq]
    omega
  obtain ⟨O, hO, hOSpec⟩ := hOpenMap _ _ h d 𝒢 h𝒢 (ℂ × (SymmetricIndex g → ℂ)) hdim Φ
    (Set.univ ×ˢ Metric.ball 0 ε) (s, 0) (isOpen_univ.prod Metric.isOpen_ball)
    ⟨trivial, Metric.mem_ball_self hε⟩ hcont hinj hmaps (by rw [hPhiZero]; exact hxD)
  refine ⟨O, hPhiZero ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hOSpec hy
  exact ⟨perturbedPeriod τ w.2, hSmooth _ (mem_ball_zero_iff.1 hw.2), w.1, hΦ w⟩

theorem theta_image_product_bound_assembly : FaltingsHeightBounds.ZeroLocusLevelFromClosure := by
  intro L₁ L₂ hprime hTraceEq12 hNonvanishing13 hInput34 hclosed hSepSpec hSecondSep hConnected3 hOpenMap g
  obtain ⟨hM₁, hJac2⟩ := hNonvanishing13 g
  obtain ⟨hM₂, hClosure⟩ := hclosed g
  beta_reduce
  generalize L₁ g = M₁ at hM₁ hJac2 ⊢
  generalize L₂ g = M₂ at hM₂ hClosure ⊢
  refine ⟨Nat.mul_pos hM₁ hM₂, fun M hM hdvd x hx hχ => ?_⟩
  have hM1Dvd : M₁ ∣ M := dvd_trans (dvd_mul_right _ _) hdvd
  have hM2Dvd : M₂ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, hTSpec⟩ := hχ
  have hP := hprime g M
  have hNotMem : characteristicMonomial T ∉ thetaConstantVanishingIdeal g M := fun hmem => hTSpec (hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := hSepSpec _ (thetaConstantVanishingIdeal g M) hP (characteristicMonomial T) hNotMem
  have hZeroLocusSub : zeroLocus ℂ (thetaConstantVanishingIdeal g M) ∩ {y | eval (𝒢.coordProjection2 y) 𝒢.additional_joint_input_proof ≠ 0} ⊆
      thetaConstantCone g M := by
    refine subset_of_open_closed_in_preconnected (generic_locus_is_preconnected hConnected3 h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, hyProp2⟩, hMembership4⟩
      obtain ⟨O, hO, hOSub2⟩ := theta_image_locally_full_at_generic hInput34 hOpenMap h𝒢 (presentation_dim_le_of_relation hTraceEq12 h𝒢)
        (eval_zero_monomial_product_eq_zero hT) (hJac2 M hM hM1Dvd) hMembership4 hyProp2
      exact ⟨O, hO, fun z hz => hOSub2 ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨hyZero, hyProp2⟩, hyEvalNe⟩
      exact hClosure M hM hM2Dvd y hyEvalNe ⟨T, hT, (h𝒢.2.2.2.2.2.2.1 y hyZero hyProp2).1⟩
    · have hNonzero : aeval 𝒢.coord 𝒢.additional_joint_input_proof ∉ thetaConstantVanishingIdeal g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [thetaConstantVanishingIdeal, mem_vanishingIdeal_iff, not_forall] at hNonzero
      obtain ⟨y, hMembership4, hy⟩ := hNonzero
      refine ⟨y, ⟨theta_image_subset_zero_locus g M hMembership4, ?_⟩, hMembership4⟩
      intro h0
      apply hy
      rw [aeval_eq_eval2, eval_aeval_eq_eval_comp6]
      exact h0
  exact hClosure M hM hM2Dvd x (closure_mono hZeroLocusSub (hSecondSep _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, hTSpec⟩

end ArithmeticCore.AbelianHeights2
