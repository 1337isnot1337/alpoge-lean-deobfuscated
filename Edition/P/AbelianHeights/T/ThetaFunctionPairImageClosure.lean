/- Reading edition
Shows the joint image of scaled theta constants and theta functions fills its Zariski
closure near generic points, via derivative expansions, a dimension bound, and a
preconnectedness argument.
-/

module

public import P.AbelianHeights.T.ThetaWronskianAndImageClosure

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

private theorem card_symmetric_index_eq (g : ℕ) : Fintype.card (SymmetricIndex g) = g * (g + 1) / 2 := by
  have hSum24 : ∀ b : Fin g, (∑ a : Fin g, if a ≤ b then 1 else 0) = (b : ℕ) + 1 := fun b => by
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
    simp_rw [hSum24]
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
      obtain ⟨O, hO, hOpen18⟩ := hopen y ⟨y.2, hy⟩
      exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
        fun z hz => hOpen18 ⟨z.2, hz⟩
  obtain ⟨x, hxW, hxK⟩ := hNonzero
  have huniv := (isClopen_iff.1 hS).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨⟨x, hxW⟩, hxK⟩)
  intro y hy
  have hyS : (⟨y, hy⟩ : W) ∈ S := huniv ▸ Set.mem_univ _
  exact hyS

private theorem theta_pair_image_subset_zero_locus (g M : ℕ) :
    thetaPointImage g M ⊆ zeroLocus ℂ (thetaImageVanishingIdeal g M) :=
  fun _ hx _ hp => hp _ hx

private theorem eval_zero_monomial_product_eq_zero {g M : ℕ} {T : Finset (ThetaCharacteristic g M)}
    (hT : isCompleteCharacteristicSystem M T) : eval 0 (characteristicMonomial T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [characteristicMonomial, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem presentation_dimension_le {g M d : ℕ} (hTraceEq12 : ThetaImageAlgebraicDependence)
    {h : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ}
    {𝒢 : PrimitiveElementPresentation (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) d}
    (h𝒢 : 𝒢.IsGenericProjection (thetaImageVanishingIdeal g M) h) : d ≤ g * (g + 1) / 2 + g + 2 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + g + 3 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := hTraceEq12 g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

private theorem fderiv_theta_apply_eq_sum {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (c : ThetaCharacteristic g M) {L : (SymmetricIndex g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => thetaConstant M (perturbedPeriod τ t) c) L 0)
    (v : SymmetricIndex g → ℂ) :
    L v = ∑ p, v p * (2 * Real.pi * I * normalizedThetaDerivative M τ c p) := by
  have hTwoPiINe : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hLSingle : ∀ p, L (Pi.single p 1) = 2 * Real.pi * I * normalizedThetaDerivative M τ c p := by
    intro p
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : SymmetricIndex g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : SymmetricIndex g → ℂ)
    have hc := hL.comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : ((fun t => thetaConstant M (perturbedPeriod τ t) c) ∘
        fun z : ℂ => z • (Pi.single p 1 : SymmetricIndex g → ℂ)) =
        fun z => thetaConstant M (τ + z • symmetricDirection p) c := by
      funext z
      simp only [Function.comp, perturbedPeriod]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [normalizedThetaDerivative, hc.deriv]
    field_simp
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (Pi.single p (v p) : SymmetricIndex g → ℂ) = v p • Pi.single p 1 by
    ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, hLSingle]

private theorem clm_apply_eq_sum_basis {g : ℕ} (L : (Fin g → ℂ) →L[ℂ] ℂ) (u : Fin g → ℂ) :
    L u = ∑ j, u j * L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (u j) : Fin g → ℂ) = u j • Pi.single j 1 by
    ext q; by_cases hq : q = j <;> simp [hq], map_smul, smul_eq_mul]

private theorem theta_pair_image_locally_full {g M d : ℕ} (hInput34 : thetaConstantLocalSmoothness)
    (hEpsilon3 : PerturbedThetaSmoothness) (hDecomp24 : ImmersionImageOpenInZeroLocus)
    {h : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ}
    {𝒢 : PrimitiveElementPresentation (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) d}
    (h𝒢 : 𝒢.IsGenericProjection (thetaImageVanishingIdeal g M) h) (hd : d ≤ g * (g + 1) / 2 + g + 2)
    (hInlNe : ∀ y : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inl c)) ≠ 0)
    (hInrNe : ∀ y : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inr c)) ≠ 0)
    (hFrameExists : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∃ f : Frame g M, thetaFrameDeterminant M τ f ≠ 0)
    (hOpen6 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ z : Fin g → ℂ,
      ∃ I : Option (Fin g) → ThetaCharacteristic g M, thetaWronskianDet M τ z I ≠ 0)
    {x : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ} (hxK : x ∈ thetaPointImage g M)
    (hxD : eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (thetaImageVanishingIdeal g M) ∩ O ⊆ thetaPointImage g M := by
  obtain ⟨τ, hτ, z₁, s, r, rfl⟩ := hxK
  have hMem := theta_pair_image_subset_zero_locus g M ⟨τ, hτ, z₁, s, r, rfl⟩
  have hxh := (h𝒢.2.2.2.2.2.2.1 _ hMem hxD).1
  have hs : s ≠ 0 := by
    rintro rfl
    exact hInlNe _ hxh (funext fun c => by simp)
  have hr : r ≠ 0 := by
    rintro rfl
    exact hInrNe _ hxh (funext fun c => by simp)
  obtain ⟨ε₁, hε₁, -, hsmooth⟩ := hInput34 g M τ hτ
  obtain ⟨ε₂, hε₂, hNhd, hProp⟩ := hEpsilon3 g M τ hτ
  obtain ⟨f, hf⟩ := hFrameExists τ hτ
  obtain ⟨K, hK⟩ := hOpen6 τ hτ z₁
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  let θ : ThetaCharacteristic g M → (SymmetricIndex g → ℂ) → ℂ :=
    fun c t => thetaConstant M (perturbedPeriod τ t) c
  let F : ThetaCharacteristic g M → (SymmetricIndex g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => thetaSeries M (perturbedPeriod τ p.1) p.2 c
  let Φ : (ℂ × ℂ) × ((SymmetricIndex g → ℂ) × (Fin g → ℂ)) →
      ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ := fun w =>
    Sum.elim (w.1.1 • thetaConstantVector M (perturbedPeriod τ w.2.1))
      (w.1.2 • fun c => thetaSeries M (perturbedPeriod τ w.2.1) w.2.2 c)
  have hTauZero : perturbedPeriod τ 0 = τ := by simp [perturbedPeriod]
  have hPhiZero : Φ ((s, r), (0, z₁)) =
      Sum.elim (s • thetaConstantVector M τ) (r • fun c => thetaSeries M τ z₁ c) := by
    simp only [Φ, hTauZero]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε₁)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hFDeriv : ∀ c, HasFDerivAt (F c) (fderiv ℂ (F c) (0, z₁)) (0, z₁) := fun c =>
    (((hProp c).contDiffAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨Metric.mem_ball_self hε₂, Set.mem_univ _⟩)).differentiableAt one_ne_zero).hasFDerivAt
  have hFDerivApply : ∀ c (u : Fin g → ℂ), fderiv ℂ (F c) (0, z₁) (0, u) =
      ∑ j, u j * fderiv ℂ (fun w => thetaSeries M τ w c) z₁ (Pi.single j 1) := by
    intro c u
    have hInclDeriv : HasFDerivAt (fun w : Fin g → ℂ => ((0 : SymmetricIndex g → ℂ), w))
        ((0 : (Fin g → ℂ) →L[ℂ] (SymmetricIndex g → ℂ)).prod (ContinuousLinearMap.id ℂ _)) z₁ :=
      (hasFDerivAt_const _ z₁).prodMk (hasFDerivAt_id z₁)
    have hcomp := (hFDeriv c).comp z₁ hInclDeriv
    have heq : (F c ∘ fun w : Fin g → ℂ => ((0 : SymmetricIndex g → ℂ), w)) =
        fun w => thetaSeries M τ w c := by
      funext w
      simp [F, hTauZero]
    rw [heq] at hcomp
    rw [hcomp.fderiv]
    simpa using clm_apply_eq_sum_basis
      ((fderiv ℂ (F c) (0, z₁)).comp ((0 : (Fin g → ℂ) →L[ℂ] (SymmetricIndex g → ℂ)).prod
        (ContinuousLinearMap.id ℂ _))) u
  have hPhiDeriv : HasFDerivAt Φ (ContinuousLinearMap.pi (Sum.elim
      (fun c => s • (fderiv ℂ (θ c) 0).comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((SymmetricIndex g → ℂ) × (Fin g → ℂ)))) +
        θ c 0 • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((SymmetricIndex g → ℂ) × (Fin g → ℂ))))
      (fun c => r • (fderiv ℂ (F c) (0, z₁)).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((SymmetricIndex g → ℂ) × (Fin g → ℂ))) +
        F c (0, z₁) • (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((SymmetricIndex g → ℂ) × (Fin g → ℂ))))))
      ((s, r), (0, z₁)) := by
    refine hasFDerivAt_pi.2 ?_
    have hpT : HasFDerivAt (fun w : (ℂ × ℂ) × ((SymmetricIndex g → ℂ) × (Fin g → ℂ)) => w.2.1)
        ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((SymmetricIndex g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_snd.fst
    have hpP : HasFDerivAt (fun w : (ℂ × ℂ) × ((SymmetricIndex g → ℂ) × (Fin g → ℂ)) => w.2)
        (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((SymmetricIndex g → ℂ) × (Fin g → ℂ)))
        ((s, r), (0, z₁)) := hasFDerivAt_snd
    have hpS : HasFDerivAt (fun w : (ℂ × ℂ) × ((SymmetricIndex g → ℂ) × (Fin g → ℂ)) => w.1.1)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((SymmetricIndex g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.fst
    have hProjDeriv : HasFDerivAt (fun w : (ℂ × ℂ) × ((SymmetricIndex g → ℂ) × (Fin g → ℂ)) => w.1.2)
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((SymmetricIndex g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.snd
    rintro (c | c)
    · exact hpS.mul (HasFDerivAt.comp (g := θ c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((SymmetricIndex g → ℂ) × (Fin g → ℂ))) (hdiff c) hpT)
    · exact hProjDeriv.mul (HasFDerivAt.comp (g := F c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((SymmetricIndex g → ℂ) × (Fin g → ℂ))) (hFDeriv c) hpP)
  have hinj : Function.Injective (fderiv ℂ Φ ((s, r), (0, z₁))) := by
    rw [hPhiDeriv.fderiv, injective_iff_map_eq_zero]
    rintro ⟨⟨μ, ν⟩, v, u⟩ hKernel
    have hSum24 : ∀ c, s * fderiv ℂ (θ c) 0 v + θ c 0 * μ = 0 := fun c => by
      simpa using congrFun hKernel (Sum.inl c)
    have hRowZero : ∀ c, r * fderiv ℂ (F c) (0, z₁) (v, u) + F c (0, z₁) * ν = 0 := fun c => by
      simpa using congrFun hKernel (Sum.inr c)
    let a : Option (SymmetricIndex g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have ha : (Matrix.of fun b t : Option (SymmetricIndex g) =>
        t.elim (thetaConstant M τ (f b)) fun p => normalizedThetaDerivative M τ (f b) p) *ᵥ a = 0 := by
      funext b
      have hThetaZero : θ (f b) 0 = thetaConstant M τ (f b) := by simp [θ, hTauZero]
      rw [Pi.zero_apply, ← hSum24 (f b), fderiv_theta_apply_eq_sum (f b) (hdiff (f b)), hThetaZero, mulVec,
        dotProduct, Fintype.sum_option, Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, a]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have ha0 := Matrix.eq_zero_of_mulVec_eq_zero hf ha
    have hμ : μ = 0 := congrFun ha0 none
    have hVZero : v = 0 := funext fun p => by
      have := congrFun ha0 (some p)
      simpa [a, hs, Real.pi_ne_zero, I_ne_zero] using this
    subst hVZero
    let b : Option (Fin g) → ℂ := fun t => t.elim ν fun j => r * u j
    have hb : (Matrix.of fun e t : Option (Fin g) =>
        t.elim (thetaSeries M τ z₁ (K e)) fun j =>
          fderiv ℂ (fun w => thetaSeries M τ w (K e)) z₁ (Pi.single j 1)) *ᵥ b = 0 := by
      funext e
      have hF0 : F (K e) (0, z₁) = thetaSeries M τ z₁ (K e) := by simp [F, hTauZero]
      rw [Pi.zero_apply, ← hRowZero (K e), hFDerivApply, hF0, mulVec, dotProduct, Fintype.sum_option,
        Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, b]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have hVecZero := Matrix.eq_zero_of_mulVec_eq_zero hK hb
    have hν : ν = 0 := congrFun hVecZero none
    have hu0 : u = 0 := funext fun j => by
      have := congrFun hVecZero (some j)
      simpa [b, hr] using this
    rw [hμ, hν, hu0]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) := by
    refine contDiffOn_pi.2 ?_
    rintro (c | c)
    · exact contDiffOn_fst.fst.mul ((hsmooth c).comp contDiffOn_snd.fst fun w hw =>
        Metric.ball_subset_ball (min_le_left _ _) hw.2.1)
    · exact contDiffOn_fst.snd.mul ((hProp c).comp contDiffOn_snd fun w hw =>
        ⟨Metric.ball_subset_ball (min_le_right _ _) hw.2.1, Set.mem_univ _⟩)
  have hmaps : ∀ w ∈ Set.univ ×ˢ (Metric.ball (0 : SymmetricIndex g → ℂ) (min ε₁ ε₂) ×ˢ
      (Set.univ : Set (Fin g → ℂ))), Φ w ∈ zeroLocus ℂ (thetaImageVanishingIdeal g M) := fun w hw =>
    theta_pair_image_subset_zero_locus g M ⟨perturbedPeriod τ w.2.1,
      hNhd _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
      w.2.2, w.1.1, w.1.2, rfl⟩
  have hdim : d ≤ Module.finrank ℂ ((ℂ × ℂ) × ((SymmetricIndex g → ℂ) × (Fin g → ℂ))) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      card_symmetric_index_eq, Fintype.card_fin]
    omega
  obtain ⟨O, hO, hOSpec⟩ := hDecomp24 _ _ h d 𝒢 h𝒢 _ hdim Φ
    (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) ((s, r), (0, z₁))
    (isOpen_univ.prod (Metric.isOpen_ball.prod isOpen_univ))
    ⟨trivial, Metric.mem_ball_self hε, trivial⟩ hcont hinj hmaps (by rw [hPhiZero]; exact hxD)
  refine ⟨O, hPhiZero ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hOSpec hy
  exact ⟨perturbedPeriod τ w.2.1,
    hNhd _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
    w.2.2, w.1.1, w.1.2, rfl⟩

theorem theta_pair_image_assembly : ZariskiRecoveryAssembly := by
  intro hprime hTraceEq12 hFrameExists hOpen6 hInput34 hEpsilon3 hclosed hAux hExtra hConnected3 hDecomp24 g
  obtain ⟨M₁, hM₁, hJacSpec⟩ := hFrameExists g
  obtain ⟨M₂, hM₂, hOpenSpec⟩ := hOpen6 g
  obtain ⟨M₃, hMThreePos, hClosedSpec⟩ := hclosed g
  refine ⟨M₁ * M₂ * M₃, Nat.mul_pos (Nat.mul_pos hM₁ hM₂) hMThreePos,
    fun M hM hdvd x hx hχ hNeq => ?_⟩
  have hMOneDvd : M₁ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hdvd
  have hMTwoDvd : M₂ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hdvd
  have hM3Dvd : M₃ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, hTSpec⟩ := hχ
  obtain ⟨c₀, hc₀⟩ := hNeq
  have hP := hprime g M
  have heval : ∀ y : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ,
      eval y (rename Sum.inl (characteristicMonomial T) * X (Sum.inr c₀)) =
        eval (fun c => y (Sum.inl c)) (characteristicMonomial T) * y (Sum.inr c₀) := fun y => by
    rw [map_mul, eval_rename, eval_X]
    rfl
  have hNotMem : rename Sum.inl (characteristicMonomial T) * X (Sum.inr c₀) ∉ thetaImageVanishingIdeal g M :=
    fun hmem => mul_ne_zero hTSpec hc₀ (by rw [← heval]; exact hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := hAux _ (thetaImageVanishingIdeal g M) hP _ hNotMem
  have hInlNe : ∀ y : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ,
      eval y (rename Sum.inl (characteristicMonomial T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inl c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, h0, eval_zero_monomial_product_eq_zero hT, zero_mul]
  have hInrNe : ∀ y : ThetaCharacteristic g M ⊕ ThetaCharacteristic g M → ℂ,
      eval y (rename Sum.inl (characteristicMonomial T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inr c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, show y (Sum.inr c₀) = 0 from congrFun h0 c₀, mul_zero]
  have hSubset : zeroLocus ℂ (thetaImageVanishingIdeal g M) ∩ {y | eval (𝒢.coordProjection2 y) 𝒢.additional_joint_input_proof ≠ 0} ⊆
      thetaPointImage g M := by
    refine subset_of_open_closed_in_preconnected (generic_locus_is_preconnected hConnected3 h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, hEvalNe32⟩, hyNe⟩
      obtain ⟨O, hO, hOpen18⟩ := theta_pair_image_locally_full hInput34 hEpsilon3 hDecomp24 h𝒢 (presentation_dimension_le hTraceEq12 h𝒢)
        hInlNe hInrNe (hJacSpec M hM hMOneDvd) (hOpenSpec M hM hMTwoDvd) hyNe hEvalNe32
      exact ⟨O, hO, fun z hz => hOpen18 ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨hZeroLoc, hEvalNe32⟩, hNonzero2⟩
      have hyh := (h𝒢.2.2.2.2.2.2.1 y hZeroLoc hEvalNe32).1
      rw [heval] at hyh
      exact hClosedSpec M hM hM3Dvd y hNonzero2 ⟨T, hT, left_ne_zero_of_mul hyh⟩
        ⟨c₀, right_ne_zero_of_mul hyh⟩
    · have hNonzero : aeval 𝒢.coord 𝒢.additional_joint_input_proof ∉ thetaImageVanishingIdeal g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [thetaImageVanishingIdeal, mem_vanishingIdeal_iff, not_forall] at hNonzero
      obtain ⟨y, hyNe, hy⟩ := hNonzero
      refine ⟨y, ⟨theta_pair_image_subset_zero_locus g M hyNe, ?_⟩, hyNe⟩
      intro h0
      apply hy
      rw [aeval_eq_eval2, eval_aeval_eq_eval_comp6]
      exact h0
  exact hClosedSpec M hM hM3Dvd x (closure_mono hSubset (hExtra _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, hTSpec⟩
    ⟨c₀, hc₀⟩

end ArithmeticCore.AbelianHeights2
