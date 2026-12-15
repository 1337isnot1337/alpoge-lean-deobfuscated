/- Reading edition
Studies the image of scaled theta constants together with frame determinants, showing its
differential is injective and that the generic locus of its vanishing variety lies inside
the image.
-/

module

public import P.AbelianHeights.T.ThetaFrameConeIdealAndClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial Topology

variable {g : ℕ}

private theorem card_symmetric_index_eq (g : ℕ) : Fintype.card (SymmetricIndex g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv : Sym2 (Fin g) ≃ {p : Fin g × Fin g // p.1 ≤ p.2}),
    Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem symmetricShift_zero (τ : Matrix (Fin g) (Fin g) ℂ) : perturbedPeriod τ 0 = τ := by
  simp [perturbedPeriod]

private theorem continuous_chartPairEval2 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => nestedEval F p.1 p.2 := by
  simp only [nestedEval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem admissible_set_nonempty {M : ℕ} {T : Finset (ThetaCharacteristic g M)}
    (hT : isCompleteCharacteristicSystem M T) : T.Nonempty := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun _ => by simp)
  exact ⟨c, hc⟩

private theorem theta_frame_image_subset_zero_locus (g M : ℕ) :
    thetaConeSet g M ⊆ zeroLocus ℂ (thetaConeIdeal g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem aeval_eq_eval2 {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p :=
  rfl

private theorem eval_aeval_coord3 {ι : Type} {d : ℕ} (𝒢 : PrimitiveElementPresentation ι d) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval 𝒢.coord R) = eval (𝒢.coordProjection2 x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]; rfl

private def thetaFrameMap (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : ℂ × (SymmetricIndex g → ℂ)) : ThetaCharacteristic g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => w.1 * thetaConstant M (perturbedPeriod τ w.2) c)
    (fun f => w.1 ^ thetaFrameExponent g * thetaFrameDeterminant M (perturbedPeriod τ w.2) f)

private theorem fderiv_single_eq_normalized_derivative {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {c : ThetaCharacteristic g M}
    {L : (SymmetricIndex g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => thetaConstant M (perturbedPeriod τ t) c) L 0) (p : SymmetricIndex g) :
    L (Pi.single p 1) = 2 * Real.pi * I * normalizedThetaDerivative M τ c p := by
  have hThetaLine : (fun t : ℂ => thetaConstant M (τ + t • symmetricDirection p) c) =
      (fun t => thetaConstant M (perturbedPeriod τ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : SymmetricIndex g → ℂ) := by
    funext t
    simp [perturbedPeriod, Pi.single_apply, ite_smul]
  have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : SymmetricIndex g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : SymmetricIndex g → ℂ)
  have h2 : HasFDerivAt (fun t => thetaConstant M (perturbedPeriod τ t) c) L
      ((fun t : ℂ => t • (Pi.single p 1 : SymmetricIndex g → ℂ)) 0) := by
    simpa using hL
  have hd := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [← hThetaLine] at hd
  have hTwoPiI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [normalizedThetaDerivative, hd.deriv, mul_div_cancel₀ _ hTwoPiI]

private theorem fderiv_theta_eq_sum_derivatives {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {c : ThetaCharacteristic g M}
    (hθ : DifferentiableAt ℂ (fun t => thetaConstant M (perturbedPeriod τ t) c) 0)
    (v : SymmetricIndex g → ℂ) :
    fderiv ℂ (fun t => thetaConstant M (perturbedPeriod τ t) c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * normalizedThetaDerivative M τ c p) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← fderiv_single_eq_normalized_derivative hθ.hasFDerivAt p, ← smul_eq_mul, ← map_smul]
  congr 1
  ext q
  by_cases h : q = p
  · subst h; simp
  · simp [h]

private theorem theta_frame_map_fderiv_injective {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {s : ℂ} (hs : s ≠ 0) {f : Frame g M} (hf : thetaFrameDeterminant M τ f ≠ 0)
    (hθ : ∀ c, DifferentiableAt ℂ (fun t => thetaConstant M (perturbedPeriod τ t) c) 0)
    (hΦ : DifferentiableAt ℂ (thetaFrameMap M τ) (s, 0)) :
    Function.Injective (fderiv ℂ (thetaFrameMap M τ) (s, 0)) := by
  set L := fderiv ℂ (thetaFrameMap M τ) (s, 0)
  have hcomp : ∀ (c : ThetaCharacteristic g M) (u : ℂ × (SymmetricIndex g → ℂ)),
      L u (Sum.inl c) = s * ∑ p, u.2 p * (2 * Real.pi * I * normalizedThetaDerivative M τ c p) +
        thetaConstant M τ c * u.1 := by
    intro c u
    have h1 : HasFDerivAt (fun w : ℂ × (SymmetricIndex g → ℂ) =>
        w.1 * thetaConstant M (perturbedPeriod τ w.2) c)
        ((ContinuousLinearMap.proj (Sum.inl c)).comp L) (s, 0) :=
      hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    have hd : HasFDerivAt (fun w : ℂ × (SymmetricIndex g → ℂ) =>
        thetaConstant M (perturbedPeriod τ w.2) c)
        ((fderiv ℂ (fun t => thetaConstant M (perturbedPeriod τ t) c) 0).comp
          (ContinuousLinearMap.snd ℂ ℂ (SymmetricIndex g → ℂ))) (s, 0) :=
      by
        have hsnd : HasFDerivAt (Prod.snd : ℂ × (SymmetricIndex g → ℂ) → SymmetricIndex g → ℂ)
            (ContinuousLinearMap.snd ℂ ℂ (SymmetricIndex g → ℂ)) (s, 0) := hasFDerivAt_snd
        have hThetaDeriv : HasFDerivAt (fun t => thetaConstant M (perturbedPeriod τ t) c)
            (fderiv ℂ (fun t => thetaConstant M (perturbedPeriod τ t) c) 0)
            (Prod.snd ((s, 0) : ℂ × (SymmetricIndex g → ℂ))) := (hθ c).hasFDerivAt
        exact hThetaDeriv.comp _ hsnd
    have h2 := (hasFDerivAt_fst (p := ((s, 0) : ℂ × (SymmetricIndex g → ℂ)))).mul hd
    have h3 := congrArg (fun A => A u) (h1.unique h2)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, symmetricShift_zero] at h3
    rw [h3, fderiv_theta_eq_sum_derivatives (hθ c)]
  have hTwoPiI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (SymmetricIndex g) → ℂ := fun t => t.elim u.1 fun p => s * (2 * Real.pi * I) * u.2 p
  have hDetNeZero : (Matrix.of fun a t : Option (SymmetricIndex g) =>
      t.elim (thetaConstant M τ (f a)) fun p => normalizedThetaDerivative M τ (f a) p).det ≠ 0 := hf
  have hMulVecZero : (Matrix.of fun a t : Option (SymmetricIndex g) =>
      t.elim (thetaConstant M τ (f a)) fun p => normalizedThetaDerivative M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := hcomp (f a) u
    rw [hu] at h
    have hsum : ∑ p, normalizedThetaDerivative M τ (f a) p * (s * (2 * Real.pi * I) * u.2 p) =
        s * ∑ p, u.2 p * (2 * Real.pi * I * normalizedThetaDerivative M τ (f a) p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h + hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hDetNeZero hMulVecZero
  refine Prod.ext (congrFun hw none) (funext fun p => ?_)
  have hp : s * (2 * Real.pi * I) * u.2 p = 0 := congrFun hw (some p)
  exact (mul_eq_zero.1 hp).resolve_left (mul_ne_zero hs hTwoPiI)

private theorem theta_frame_image_locally_full {M : ℕ}
    (hNonvanish9 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∃ f : Frame g M, thetaFrameDeterminant M τ f ≠ 0)
    (hθ : thetaConstantLocalSmoothness) (hW : frameValuesSmooth) (hSmooth16 : ImmersionImageOpenInZeroLocus)
    {T : Finset (ThetaCharacteristic g M)} (hT : isCompleteCharacteristicSystem M T) {d : ℕ}
    (𝒢 : PrimitiveElementPresentation (ThetaCharacteristic g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.IsGenericProjection (thetaConeIdeal g M) (rename Sum.inl (characteristicMonomial T)))
    (hd : d ≤ g * (g + 1) / 2 + 1) {y : ThetaCharacteristic g M ⊕ Frame g M → ℂ}
    (hy : y ∈ thetaConeSet g M) (hD : eval (𝒢.coordProjection2 y) 𝒢.additional_joint_input_proof ≠ 0) :
    ∃ O ∈ 𝓝 y, zeroLocus ℂ (thetaConeIdeal g M) ∩ O ⊆ thetaConeSet g M := by
  have hy0 := theta_frame_image_subset_zero_locus g M hy
  have hh := (h𝒢.2.2.2.2.2.2.1 y hy0 hD).1
  obtain ⟨τ, hτ, s, rfl⟩ := hy
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := admissible_set_nonempty hT
    apply hh
    rw [eval_rename, characteristicMonomial, map_prod]
    exact Finset.prod_eq_zero hc (by simp)
  obtain ⟨ε₁, hε₁, hS₁, hC₁⟩ := hθ g M τ hτ
  obtain ⟨ε₂, hε₂, -, hC₂⟩ := hW g M τ hτ
  obtain ⟨f, hf⟩ := hNonvanish9 τ hτ
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set V : Set (ℂ × (SymmetricIndex g → ℂ)) := Set.univ ×ˢ Metric.ball 0 ε
  have hV : IsOpen V := isOpen_univ.prod Metric.isOpen_ball
  have hw₀ : ((s, 0) : ℂ × (SymmetricIndex g → ℂ)) ∈ V := ⟨trivial, Metric.mem_ball_self hε⟩
  have hV₁ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : SymmetricIndex g → ℂ) ε₁ :=
    fun w hw => Metric.ball_subset_ball (min_le_left _ _) hw.2
  have hV₂ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : SymmetricIndex g → ℂ) ε₂ :=
    fun w hw => Metric.ball_subset_ball (min_le_right _ _) hw.2
  have hcone : ∀ w ∈ V, thetaFrameMap M τ w ∈ thetaConeSet g M :=
    fun w hw => ⟨_, hS₁ w.2 (mem_ball_zero_iff.1 (hV₁ w hw)), w.1, rfl⟩
  have hsmooth : ContDiffOn ℂ 1 (thetaFrameMap M τ) V := by
    refine contDiffOn_pi.2 fun i => ?_
    cases i with
    | inl c =>
      exact contDiffOn_fst.mul ((hC₁ c).comp contDiffOn_snd hV₁)
    | inr f' =>
      exact (contDiffOn_fst.pow _).mul ((hC₂ f').comp contDiffOn_snd hV₂)
  have hball : Metric.ball (0 : SymmetricIndex g → ℂ) ε₁ ∈ 𝓝 0 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁)
  have hθ₀ : ∀ c, DifferentiableAt ℂ (fun t => thetaConstant M (perturbedPeriod τ t) c) 0 :=
    fun c => ((hC₁ c).differentiableOn one_ne_zero 0 (Metric.mem_ball_self hε₁)).differentiableAt
      hball
  have hΦ : DifferentiableAt ℂ (thetaFrameMap M τ) (s, 0) :=
    (hsmooth.differentiableOn one_ne_zero _ hw₀).differentiableAt (hV.mem_nhds hw₀)
  have hEvalPair : thetaFrameMap M τ (s, 0) = Sum.elim (fun c => s * thetaConstant M τ c)
      (fun f => s ^ thetaFrameExponent g * thetaFrameDeterminant M τ f) := by
    simp only [thetaFrameMap, symmetricShift_zero]
  have hdim : d ≤ Module.finrank ℂ (ℂ × (SymmetricIndex g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      card_symmetric_index_eq]
    omega
  obtain ⟨O, hO, hOpen13⟩ := hSmooth16 _ _ _ d 𝒢 h𝒢 (ℂ × (SymmetricIndex g → ℂ)) hdim
    (thetaFrameMap M τ) V (s, 0) hV hw₀ hsmooth
    (theta_frame_map_fderiv_injective hs hf hθ₀ hΦ)
    (fun w hw => theta_frame_image_subset_zero_locus g M (hcone w hw)) (by rwa [hEvalPair])
  rw [hEvalPair] at hO
  refine ⟨O, hO, fun z hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := hOpen13 hz
  rw [← hwz]
  exact hcone w hw

private theorem frame_presentation_dim_le (hFrame24 : algebraicDependenceInCone) {M : ℕ}
    {h : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ} {d : ℕ}
    (𝒢 : PrimitiveElementPresentation (ThetaCharacteristic g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.IsGenericProjection (thetaConeIdeal g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hlt
  have hle : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, hEstimate⟩ := hFrame24 g M fun i => 𝒢.coord (Fin.castLE hle i)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hle) R) (fun h0 => hR ?_) ?_
  · exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact hEstimate

private theorem generic_locus_subset_theta_frame_image {M : ℕ}
    (hNonvanish9 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∃ f : Frame g M, thetaFrameDeterminant M τ f ≠ 0)
    (hFrame24 : algebraicDependenceInCone) (hθ : thetaConstantLocalSmoothness) (hW : frameValuesSmooth)
    (hDense4 : ∀ x ∈ closure (thetaConeSet g M),
      (∃ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T ∧
        eval (fun c => x (Sum.inl c)) (characteristicMonomial T) ≠ 0) → x ∈ thetaConeSet g M)
    (hTransitive2 : SeparableCoverConnected) (hSmooth16 : ImmersionImageOpenInZeroLocus)
    {T : Finset (ThetaCharacteristic g M)} (hT : isCompleteCharacteristicSystem M T) {d : ℕ}
    (𝒢 : PrimitiveElementPresentation (ThetaCharacteristic g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.IsGenericProjection (thetaConeIdeal g M) (rename Sum.inl (characteristicMonomial T))) :
    zeroLocus ℂ (thetaConeIdeal g M) ∩ {y | eval (𝒢.coordProjection2 y) 𝒢.additional_joint_input_proof ≠ 0} ⊆
      thetaConeSet g M := by
  have hd := frame_presentation_dim_le hFrame24 𝒢 h𝒢
  obtain ⟨hDegree, hirr, hD0, hind, -, hFEq, hnum, hsurj, hsep⟩ := id h𝒢
  set RestrictsWithDiagonal := {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.additional_joint_input_proof ≠ 0 ∧ nestedEval 𝒢.eqn p.1 p.2 = 0}
  have hconn : IsConnected RestrictsWithDiagonal := hTransitive2 d 𝒢.eqn 𝒢.additional_joint_input_proof hDegree hirr hD0 hsep
  have : ConnectedSpace RestrictsWithDiagonal := isConnected_iff_connectedSpace.1 hconn
  let inv : (Fin d → ℂ) × ℂ → ThetaCharacteristic g M ⊕ Frame g M → ℂ :=
    fun p i => nestedEval (𝒢.polys i) p.1 p.2 / eval p.1 𝒢.additional_joint_input_proof
  have hinv : ∀ y ∈ zeroLocus ℂ (thetaConeIdeal g M), eval (𝒢.coordProjection2 y) 𝒢.additional_joint_input_proof ≠ 0 →
      inv (𝒢.coordProjection2 y, eval y 𝒢.sep) = y := by
    intro y hy hD
    funext i
    change nestedEval (𝒢.polys i) (𝒢.coordProjection2 y) (eval y 𝒢.sep) / eval (𝒢.coordProjection2 y) 𝒢.additional_joint_input_proof = y i
    rw [← (hnum y hy hD).2 i, mul_div_cancel_left₀ _ hD]
  have hcov : ∀ p ∈ RestrictsWithDiagonal, inv p ∈ zeroLocus ℂ (thetaConeIdeal g M) ∧
      𝒢.coordProjection2 (inv p) = p.1 := by
    rintro ⟨t, u⟩ ⟨hD, hF⟩
    obtain ⟨y, hy, hc, hs⟩ := hsurj t u hD hF
    subst hc hs
    rw [hinv y hy hD]
    exact ⟨hy, rfl⟩
  have hcont : Continuous fun p : RestrictsWithDiagonal => inv p.1 :=
    continuous_pi fun i => ((continuous_chartPairEval2 _).comp continuous_subtype_val).div
      ((MvPolynomial.continuous_eval _).comp (continuous_fst.comp continuous_subtype_val))
      fun p => p.2.1
  let S : Set RestrictsWithDiagonal := {p | inv p.1 ∈ thetaConeSet g M}
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have h1 : inv p.1 ∈ closure (thetaConeSet g M) := hcont.closure_preimage_subset _ hp
    obtain ⟨hz, hc⟩ := hcov p.1 p.2
    have hh := (hnum _ hz (by rw [hc]; exact p.2.1)).1
    rw [eval_rename] at hh
    exact hDense4 _ h1 ⟨T, hT, hh⟩
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨-, hc⟩ := hcov p.1 p.2
    obtain ⟨O, hO, hOpen13⟩ := theta_frame_image_locally_full hNonvanish9 hθ hW hSmooth16 hT 𝒢 h𝒢 hd hp
      (by rw [hc]; exact p.2.1)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hO] with q hq
    exact hOpen13 ⟨(hcov q.1 q.2).1, hq⟩
  have hSNonempty : S.Nonempty := by
    have hnot := hind 𝒢.additional_joint_input_proof hD0
    simp only [thetaConeIdeal, mem_vanishingIdeal_iff, not_forall] at hnot
    obtain ⟨z, hz, hEvalNe⟩ := hnot
    rw [aeval_eq_eval2, eval_aeval_coord3] at hEvalNe
    have hSMem := theta_frame_image_subset_zero_locus g M hz
    refine ⟨⟨(𝒢.coordProjection2 z, eval z 𝒢.sep), hEvalNe, hFEq z hSMem⟩, ?_⟩
    change inv (𝒢.coordProjection2 z, eval z 𝒢.sep) ∈ thetaConeSet g M
    rw [hinv z hSMem hEvalNe]
    exact hz
  have hS : S = Set.univ := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left hSNonempty.ne_empty
  rintro y ⟨hy, hSep⟩
  have hmem : (⟨(𝒢.coordProjection2 y, eval y 𝒢.sep), hSep, hFEq y hy⟩ : RestrictsWithDiagonal) ∈ S := hS ▸ Set.mem_univ _
  change inv (𝒢.coordProjection2 y, eval y 𝒢.sep) ∈ thetaConeSet g M at hmem
  rwa [hinv y hy hSep] at hmem

theorem theta_frame_image_assembly : zeroLocusFromInputs := by
  intro hPrime hFrame24 hFirstLevel hθ hW hEvalConv hExistence hClosed hTransitive2 hSmooth16 g
  obtain ⟨M₁, hM₁, hNonvanish9⟩ := hFirstLevel g
  obtain ⟨M₂, hM₂, hDense4⟩ := hEvalConv g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hMLarge x hx ⟨T, hT, hχ⟩ => ?_⟩
  have hDvdAux2 := hDense4 M hM (dvd_trans (dvd_mul_left _ _) hMLarge)
  refine hDvdAux2 x ?_ ⟨T, hT, hχ⟩
  have hh : rename Sum.inl (characteristicMonomial T) ∉ thetaConeIdeal g M := by
    intro hmem
    have h0 := hx _ hmem
    rw [aeval_eq_eval2, eval_rename] at h0
    exact hχ h0
  obtain ⟨d, 𝒢, h𝒢⟩ := hExistence _ _ (hPrime g M) _ hh
  exact closure_mono (generic_locus_subset_theta_frame_image
    (hNonvanish9 M hM (dvd_trans (dvd_mul_right _ _) hMLarge)) hFrame24 hθ hW hDvdAux2 hTransitive2 hSmooth16 hT 𝒢 h𝒢)
    (hClosed _ _ _ d 𝒢 (hPrime g M) h𝒢 hx)

end ArithmeticCore.AbelianHeights2
