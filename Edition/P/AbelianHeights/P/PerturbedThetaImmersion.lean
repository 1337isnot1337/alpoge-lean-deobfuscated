/- Reading edition
Shows the perturbed theta map, varying period, argument and two scalars, is continuously
differentiable with injective derivative when a Wronskian determinant and frame Jacobian
are nonzero, yielding an immersion.
-/

module

public import P.AbelianHeights.P.PerturbedThetaLocalStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem symmetricShift_zero (τ : Matrix (Fin g) (Fin g) ℂ) : perturbedPeriod τ 0 = τ := by
  simp [perturbedPeriod]

private theorem apply_eq_sum_mul_apply_single {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : (ι → ℂ) →L[ℂ] ℂ) (v : ι → ℂ) : D v = ∑ j, v j * D (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext k
  by_cases h : k = j
  · subst h; simp
  · simp [h]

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

private theorem perturbedThetaMap_inl_eq (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M) :
    (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => perturbedThetaMap M τ w (Sum.inl c)) =
      fun w => w.2.2.1 * thetaConstant M (perturbedPeriod τ w.1) c := by
  funext w
  simp only [perturbedThetaMap, scaledThetaConstantsAndValues, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, thetaConstantVector]

private theorem perturbedThetaMap_inr_eq (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M) :
    (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => perturbedThetaMap M τ w (Sum.inr c)) =
      fun w => w.2.2.2 * thetaSeries M (perturbedPeriod τ w.1) w.2.1 c := by
  funext w
  simp only [perturbedThetaMap, scaledThetaConstantsAndValues, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]

private theorem contDiffOn_perturbedThetaMap {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ}
    (hC : ∀ c : ThetaCharacteristic g M, ContDiffOn ℂ 1
      (fun p : (SymmetricIndex g → ℂ) × (Fin g → ℂ) => thetaSeries M (perturbedPeriod τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ)) :
    ContDiffOn ℂ 1 (perturbedThetaMap M τ) (Metric.ball 0 ε ×ˢ Set.univ) := by
  refine contDiffOn_pi.2 fun i => ?_
  have hs : ContDiffOn ℂ 1 (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  have hr : ContDiffOn ℂ 1 (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (Metric.ball 0 ε ×ˢ Set.univ) := by fun_prop
  cases i with
  | inl c =>
    rw [perturbedThetaMap_inl_eq]
    have hmaps : Set.MapsTo
        (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, (0 : Fin g → ℂ)))
        (Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        thetaConstant M (perturbedPeriod τ w.1) c)
        (Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def, thetaConstant] using (hC c).comp hp hmaps
    exact hs.mul hθ
  | inr c =>
    rw [perturbedThetaMap_inr_eq]
    have hmaps : Set.MapsTo
        (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)))
        (Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ))) :=
      fun w hw => ⟨hw.1, trivial⟩
    have hp : ContDiffOn ℂ 1
        (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
        (Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := by
      fun_prop
    have hθ : ContDiffOn ℂ 1 (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        thetaSeries M (perturbedPeriod τ w.1) w.2.1 c)
        (Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
      by simpa only [Function.comp_def] using (hC c).comp hp hmaps
    exact hr.mul hθ

private theorem perturbedThetaMap_fderiv_injective {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {z₀ : Fin g → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hC : ∀ c : ThetaCharacteristic g M, ContDiffOn ℂ 1
      (fun p : (SymmetricIndex g → ℂ) × (Fin g → ℂ) => thetaSeries M (perturbedPeriod τ p.1) p.2 c)
      (Metric.ball 0 ε ×ˢ Set.univ))
    {f : Frame g M} (hf : thetaFrameDeterminant M τ f ≠ 0)
    {J : Option (Fin g) → ThetaCharacteristic g M} (hIndexJ : thetaWronskianDet M τ z₀ J ≠ 0) :
    Function.Injective (fderiv ℂ (perturbedThetaMap M τ) (0, z₀, 1, 1)) := by
  set w₀ : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (0, z₀, 1, 1)
  have hopen : IsOpen (Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ
      (Set.univ : Set (Fin g → ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hφ : ∀ (c : ThetaCharacteristic g M) (z : Fin g → ℂ), DifferentiableAt ℂ
      (fun p : (SymmetricIndex g → ℂ) × (Fin g → ℂ) => thetaSeries M (perturbedPeriod τ p.1) p.2 c)
      (0, z) := fun c z =>
    ((hC c).differentiableOn one_ne_zero _ ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (hopen.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have hOpen : IsOpen (Metric.ball (0 : SymmetricIndex g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) := Metric.isOpen_ball.prod isOpen_univ
  have hΦ : DifferentiableAt ℂ (perturbedThetaMap M τ) w₀ :=
    ((contDiffOn_perturbedThetaMap hC).differentiableOn one_ne_zero _
      ⟨Metric.mem_ball_self hε, trivial⟩).differentiableAt
      (hOpen.mem_nhds ⟨Metric.mem_ball_self hε, trivial⟩)
  have hψ : ∀ c : ThetaCharacteristic g M,
      DifferentiableAt ℂ (fun t => thetaConstant M (perturbedPeriod τ t) c) 0 := fun c => by
    have hDiffAt : DifferentiableAt ℂ (fun t : SymmetricIndex g → ℂ => (t, (0 : Fin g → ℂ))) 0 := by
      fun_prop
    have h := (hφ c 0).comp (0 : SymmetricIndex g → ℂ) hDiffAt
    simpa only [Function.comp_def, id_eq, thetaConstant] using h
  set L := fderiv ℂ (perturbedThetaMap M τ) w₀
  have hs : HasFDerivAt (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.1)
      (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (SymmetricIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (SymmetricIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have hr : HasFDerivAt (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => w.2.2.2)
      (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (SymmetricIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ ∘L ContinuousLinearMap.snd ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
        ContinuousLinearMap.snd ℂ (SymmetricIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).hasFDerivAt
  have hFDeriv : HasFDerivAt (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ => (w.1, w.2.1))
      ((ContinuousLinearMap.fst ℂ (SymmetricIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (SymmetricIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ :=
    ((ContinuousLinearMap.fst ℂ (SymmetricIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
        (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
          ContinuousLinearMap.snd ℂ (SymmetricIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))).hasFDerivAt
  have hForall : ∀ (u : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : ThetaCharacteristic g M),
      L u (Sum.inl c) = fderiv ℂ (fun t => thetaConstant M (perturbedPeriod τ t) c) 0 u.1 +
        thetaConstant M τ c * u.2.2.1 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    rw [perturbedThetaMap_inl_eq] at h1
    have hThetaDeriv : HasFDerivAt (fun t => thetaConstant M (perturbedPeriod τ t) c)
        (fderiv ℂ (fun t => thetaConstant M (perturbedPeriod τ t) c) 0) w₀.1 := (hψ c).hasFDerivAt
    have hfst : HasFDerivAt (Prod.fst : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ → _)
        (ContinuousLinearMap.fst ℂ (SymmetricIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)) w₀ := hasFDerivAt_fst
    have hDeriv27 := hThetaDeriv.comp w₀ hfst
    have hd : HasFDerivAt (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        thetaConstant M (perturbedPeriod τ w.1) c)
        ((fderiv ℂ (fun t => thetaConstant M (perturbedPeriod τ t) c) 0).comp
          (ContinuousLinearMap.fst ℂ (SymmetricIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ))) w₀ := by
      simpa only [Function.comp_def] using hDeriv27
    have h3 := congrArg (fun A => A u) (h1.unique (hs.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, w₀, symmetricShift_zero, one_mul] at h3
    rw [h3]
  have hL2 : ∀ (u : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) (c : ThetaCharacteristic g M),
      L u (Sum.inr c) = fderiv ℂ (fun p : (SymmetricIndex g → ℂ) × (Fin g → ℂ) =>
        thetaSeries M (perturbedPeriod τ p.1) p.2 c) (0, z₀) (u.1, u.2.1) +
        thetaSeries M τ z₀ c * u.2.2.2 := by
    intro u c
    have h1 := hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inr c)
    rw [perturbedThetaMap_inr_eq] at h1
    have hDeriv27 := (hφ c z₀).hasFDerivAt.comp w₀ hFDeriv
    have hd : HasFDerivAt (fun w : (SymmetricIndex g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
        thetaSeries M (perturbedPeriod τ w.1) w.2.1 c)
        ((fderiv ℂ (fun p : (SymmetricIndex g → ℂ) × (Fin g → ℂ) =>
          thetaSeries M (perturbedPeriod τ p.1) p.2 c) (0, z₀)).comp
          ((ContinuousLinearMap.fst ℂ (SymmetricIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)).prod
            (ContinuousLinearMap.fst ℂ (Fin g → ℂ) (ℂ × ℂ) ∘L
              ContinuousLinearMap.snd ℂ (SymmetricIndex g → ℂ) ((Fin g → ℂ) × ℂ × ℂ)))) w₀ := by
      simpa only [Function.comp_def] using hDeriv27
    have h3 := congrArg (fun A => A u) (h1.unique (hr.mul hd))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.prod_apply, smul_eq_mul, w₀,
      symmetricShift_zero, one_mul] at h3
    rw [h3]
  have hz : ∀ c : ThetaCharacteristic g M, fderiv ℂ (fun z => thetaSeries M τ z c) z₀ =
      (fderiv ℂ (fun p : (SymmetricIndex g → ℂ) × (Fin g → ℂ) =>
        thetaSeries M (perturbedPeriod τ p.1) p.2 c) (0, z₀)).comp
        (ContinuousLinearMap.inr ℂ (SymmetricIndex g → ℂ) (Fin g → ℂ)) := by
    intro c
    have h := (hφ c z₀).hasFDerivAt.comp z₀
      (ContinuousLinearMap.inr ℂ (SymmetricIndex g → ℂ) (Fin g → ℂ)).hasFDerivAt
    have he : (fun z => thetaSeries M τ z c) =
        (fun p : (SymmetricIndex g → ℂ) × (Fin g → ℂ) =>
          thetaSeries M (perturbedPeriod τ p.1) p.2 c) ∘ Prod.mk (0 : SymmetricIndex g → ℂ) := by
      funext z
      simp [symmetricShift_zero]
    rw [he]
    exact h.fderiv
  have hTwoPiI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (SymmetricIndex g) → ℂ := fun t => t.elim u.2.2.1 fun p => 2 * Real.pi * I * u.1 p
  have hMulVecZero : (Matrix.of fun a t : Option (SymmetricIndex g) =>
      t.elim (thetaConstant M τ (f a)) fun p => normalizedThetaDerivative M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := hForall u (f a)
    rw [hu, apply_eq_sum_mul_apply_single] at h
    have hsum : ∑ p, u.1 p * fderiv ℂ (fun t => thetaConstant M (perturbedPeriod τ t) (f a)) 0
        (Pi.single p 1) = ∑ p, normalizedThetaDerivative M τ (f a) p * (2 * Real.pi * I * u.1 p) :=
      Finset.sum_congr rfl fun p _ => by rw [fderiv_single_eq_normalized_derivative (hψ (f a)).hasFDerivAt p]; ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h - hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hf hMulVecZero
  have hs0 : u.2.2.1 = 0 := congrFun hw none
  have hUFirstZero : u.1 = 0 := funext fun p =>
    (mul_eq_zero.1 (congrFun hw (some p))).resolve_left hTwoPiI
  set v : Option (Fin g) → ℂ := fun t => t.elim u.2.2.2 fun j => u.2.1 j
  have hMatrix : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (thetaSeries M τ z₀ (J s)) fun j =>
        fderiv ℂ (fun w => thetaSeries M τ w (J s)) z₀ (Pi.single j 1)) *ᵥ v = 0 := by
    funext a
    have h := hL2 u (J a)
    rw [hu, hUFirstZero] at h
    have hFDerivEq : fderiv ℂ (fun p : (SymmetricIndex g → ℂ) × (Fin g → ℂ) =>
        thetaSeries M (perturbedPeriod τ p.1) p.2 (J a)) (0, z₀) ((0 : SymmetricIndex g → ℂ), u.2.1) =
        ∑ j, fderiv ℂ (fun w => thetaSeries M τ w (J a)) z₀ (Pi.single j 1) * u.2.1 j := by
      have e1 : fderiv ℂ (fun p : (SymmetricIndex g → ℂ) × (Fin g → ℂ) =>
          thetaSeries M (perturbedPeriod τ p.1) p.2 (J a)) (0, z₀) ((0 : SymmetricIndex g → ℂ), u.2.1) =
          fderiv ℂ (fun w => thetaSeries M τ w (J a)) z₀ u.2.1 := by
        rw [hz (J a)]
        rfl
      rw [e1, apply_eq_sum_mul_apply_single]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, v, Pi.zero_apply]
      at h ⊢
    linear_combination -h - hFDerivEq
  have hZero2 := Matrix.eq_zero_of_mulVec_eq_zero hIndexJ hMatrix
  have hr0 : u.2.2.2 = 0 := congrFun hZero2 none
  have hUSecondZero : u.2.1 = 0 := funext fun j => congrFun hZero2 (some j)
  exact Prod.ext hUFirstZero (Prod.ext hUSecondZero (Prod.ext hs0 hr0))

theorem immersion_from_wronskian_inputs : ImmersionFromWronskianInputs := by
  intro hFirstLevel exists_second_level hThird g
  obtain ⟨M₁, hM₁, hF⟩ := hFirstLevel g
  obtain ⟨M₂, hM₂, hDvdF⟩ := exists_second_level g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hdvd τ z₀ hτ => ?_⟩
  obtain ⟨ε, hε, hS, hC⟩ := hThird g M τ hτ
  obtain ⟨f, hf⟩ := hF M hM ((dvd_mul_right M₁ M₂).trans hdvd) τ hτ
  obtain ⟨J, hIndexJ⟩ := hDvdF M hM ((dvd_mul_left M₂ M₁).trans hdvd) τ hτ z₀
  exact ⟨ε, hε, hS, contDiffOn_perturbedThetaMap hC, perturbedThetaMap_fderiv_injective hε hC hf hIndexJ⟩

end ArithmeticCore.AbelianHeights2
