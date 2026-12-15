/- Reading edition
Defines graded families of smooth nowhere-vanishing vector maps with homogeneous doubling
relations, and shows that proportional values on Zariski-dense point sets force an affine
linear change of variables relating two families.
-/

import P.Siegel.H.HolomorphicFormsAndPolynomialDerivatives

set_option autoImplicit false

noncomputable section
namespace Siegel2.ConeMap
open Filter Topology MvPolynomial

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]

structure StructuralData (φ : E → ι → ℂ) : Prop where
  smooth : ContDiff ℂ 1 φ
  hNondegen : ∀ (z : E) (s : ℂ) (v : E), s • φ z + fderiv ℂ φ z v = 0 → s = 0 ∧ v = 0
  doubling : ∀ (w : E) (a b : ι), ∃ Q, IsForm2 8 Q ∧ ∀ z, φ ((2 : ℂ) • z - w) a * φ ((2 : ℂ) • z + w) b = Q (φ z)

def HasDenseRange {T : Type} (φ : E → ι → ℂ) (p : T → E) (K : ℕ) : Prop :=
  ∀ k ≤ K, ∀ G, IsForm2 k G → (∀ a, G (φ (p a)) = 0) → ∀ z, G (φ z) = 0

def cone2 (φ : E → ι → ℂ) (q : ℂ × E) : ι → ℂ := q.1 • φ q.2

omit [FiniteDimensional ℂ E] in
theorem StructuralData.exists_coord_ne_zero2 {φ : E → ι → ℂ} (h : StructuralData φ) (z : E) : ∃ a, φ z a ≠ 0 := by
  by_contra hc
  push Not at hc
  have : φ z = 0 := funext hc
  exact one_ne_zero (h.hNondegen z 1 0 (by simp [this])).1

omit [FiniteDimensional ℂ E] in
theorem StructuralData.differentiable3 {φ : E → ι → ℂ} (h : StructuralData φ) : Differentiable ℂ φ := h.smooth.differentiable one_ne_zero

omit [FiniteDimensional ℂ E] in
theorem StructuralData.cone_strict_deriv_injective {φ : E → ι → ℂ} (h : StructuralData φ) (q : ℂ × E) (hq : q.1 ≠ 0) :
    ∃ D : (ℂ × E) →L[ℂ] ι → ℂ, HasStrictFDerivAt (cone2 φ) D q ∧ Function.Injective D := by
  have h1 : HasStrictFDerivAt φ (fderiv ℂ φ q.2) q.2 := h.smooth.contDiffAt.hasStrictFDerivAt one_ne_zero
  have h2 := h1.comp q (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := q))
  have h3 := (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := q)).smul h2
  refine ⟨_, h3, (injective_iff_map_eq_zero _).2 fun v hWitness => ?_⟩
  have hv' : v.1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • v.2) = 0 := by
    rw [map_smul, add_comm]
    simpa using hWitness
  obtain ⟨e1, e2⟩ := h.hNondegen _ _ _ hv'
  exact Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)

theorem eq_smul_of_cross_mul_eq {x y : ι → ℂ} {a : ι} (ha : y a ≠ 0) (h : ∀ b, y a * x b = y b * x a) :
    x = (x a / y a) • y := by
  ext b
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h b

theorem exists_local_differentiable_correspondence {κ T : Type} [Fintype κ] {φ φ' : E → ι → ℂ} (h : StructuralData φ) (h' : StructuralData φ') {p p' : T → E}
    {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (hd : HasDenseRange φ p K) (hd' : HasDenseRange φ' p' K)
    (hProportional : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (a : T) (s : ℂ) (ψ : E → ℂ × E), s ≠ 0 ∧ ψ (p a) = (s, p' a) ∧ DifferentiableAt ℂ ψ (p a) ∧
      ∀ᶠ z in 𝓝 (p a), cone2 φ' (ψ z) = φ z := by
  classical
  obtain ⟨D₁, hD1Spec, hi₁⟩ := h.cone_strict_deriv_injective (1, 0) one_ne_zero
  obtain ⟨L, hL⟩ := exists_left_inverse_of_injective3 hi₁
  let e : (ℂ × E) ≃L[ℂ] κ → ℂ := ContinuousLinearEquiv.ofFinrankEq hdim
  let t : (ι → ℂ) →L[ℂ] κ → ℂ := (e : (ℂ × E) →L[ℂ] κ → ℂ).comp L
  let W : ι → (ι → ℂ) →L[ℂ] Option κ → ℂ := fun i =>
    ContinuousLinearMap.pi fun o => o.elim (ContinuousLinearMap.proj i) fun j =>
      (ContinuousLinearMap.proj j).comp t
  have hWNone : ∀ i x, W i x none = x i := fun _ _ => rfl
  have hWs : ∀ i x j, W i x (some j) = t x j := fun _ _ _ => rfl
  obtain ⟨r₁, hr₁, -, -⟩ := exists_differentiable_local_inverse (t.hasStrictFDerivAt.comp (1, 0) hD1Spec)
    (fun u v huv => by
      have : e (L (D₁ u)) = e (L (D₁ v)) := huv
      rw [hL, hL] at this
      exact e.injective this) hdim
  have hWronsk : ∀ i, ∃ (l : ℕ) (Q : MvPolynomial (Option κ) ℂ), l ≤ k ∧ Q.IsHomogeneous l ∧
      (∀ z, eval (W i (φ z)) Q = 0) ∧ ∃ z, eval (W i (φ z)) (pderiv none Q) ≠ 0 := by
    intro i
    obtain ⟨F, hF0, hF, hFRel⟩ := hrel (W i)
    refine exists_relation_with_nonzero_derivative3 (fun z => W i (φ z)) (fun l P hP h0 hWitness => ?_) k F hF0 hF hFRel
    refine eq_zero_of_pderiv_eq_zero_of_vanishes_near h0 (hr₁.mono fun u hu => ⟨W i (cone2 φ (r₁ u)), hu, ?_⟩)
    rw [cone2, map_smul, eval_smul_of_isHomogeneous32 hP, hWitness, mul_zero]
  choose l Q hl hQ hQEval9 hQAux6 using hWronsk
  have hProdEvalDeriv : IsForm2 (∑ i, (l i - 1)) fun x => ∏ i, eval (W i x) (pderiv none (Q i)) :=
    IsForm2.abelianProd Finset.univ fun i => isForm_comp_linear (hQ i).pderiv (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
  have hsum : ∑ i, (l i - 1) ≤ K := by
    refine le_trans ?_ hK
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => l i - 1) k fun i _ => (Nat.sub_le _ _).trans (hl i)
    simpa using this
  obtain ⟨z₁, hz₁⟩ := exists_prod_ne_zero Finset.univ (fun i z => eval (W i (φ z)) (pderiv none (Q i)))
    (fun i => by
      have := (differentiable_eval_mvPolynomial (pderiv none (Q i))).comp ((W i).differentiable.comp h.differentiable3)
      exact this) hQAux6
  obtain ⟨a, ha⟩ : ∃ a, ∏ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz₁ (hd _ hsum _ hProdEvalDeriv hc z₁)
  have ha' : ∀ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 ha i (Finset.mem_univ i)
  have hEvalZero : ∀ i (q : ℂ × E), eval (W i (cone2 φ' q)) (Q i) = 0 := by
    intro i q
    have hf := isForm_comp_linear (hQ i) (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
    have := hd' _ ((hl i).trans hk) _ hf (fun c => by
      obtain ⟨s, hs, hScalarEq3⟩ := hProportional c
      have h1 := hQEval9 i (p c)
      rw [hScalarEq3, map_smul, eval_smul_of_isHomogeneous32 (hQ i)] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hs)) q.2
    rw [cone2, map_smul, eval_smul_of_isHomogeneous32 (hQ i)]
    exact mul_eq_zero_of_right _ this
  obtain ⟨s, hs, hScalarEq3⟩ := hProportional a
  have hx : cone2 φ' (s, p' a) = φ (p a) := hScalarEq3.symm
  have hG : ∀ i, HasStrictFDerivAt (fun x => eval (W i x) (Q i))
      ((polyGradient (Q i) (W i (φ (p a)))).comp (W i)) (φ (p a)) := fun i =>
    (hasStrictFDerivAt_poly_eval (Q i) _).comp _ (W i).hasStrictFDerivAt
  have hKerTrivial : ∀ v, t v = 0 → (∀ i, polyGradient (Q i) (W i (φ (p a))) (W i v) = 0) → v = 0 := by
    intro v hWitness hq
    ext i
    have := hq i
    rw [polyGradient_apply, Fintype.sum_option] at this
    simp only [hWs, hWitness, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hWNone] at this
    exact (mul_eq_zero.1 this).resolve_left (ha' i)
  have hΨ := (t.hasStrictFDerivAt (x := φ (p a))).prodMk (hasStrictFDerivAt_pi.2 hG)
  obtain ⟨U, hU, hinj⟩ := exists_injOn_of_strict_deriv_injective hΨ ((injective_iff_map_eq_zero _).2 fun v hWitness =>
    hKerTrivial v (congrArg Prod.fst hWitness) fun i => congrFun (congrArg Prod.snd hWitness) i)
  obtain ⟨D', hD', hi'⟩ := h'.cone_strict_deriv_injective (s, p' a) hs
  have hInjComp : Function.Injective (t.comp D') := by
    refine (injective_iff_map_eq_zero _).2 fun v hWitness => ?_
    refine (injective_iff_map_eq_zero _).1 hi' v (hKerTrivial _ hWitness fun i => ?_)
    have h1 : HasFDerivAt (fun x => eval (W i x) (Q i)) ((polyGradient (Q i) (W i (φ (p a)))).comp (W i))
        (cone2 φ' (s, p' a)) := by rw [hx]; exact (hG i).hasFDerivAt
    have h2 := h1.comp (s, p' a) hD'.hasFDerivAt
    have h3 : ((fun x => eval (W i x) (Q i)) ∘ cone2 φ') = fun _ => 0 := by
      funext q
      rw [Function.comp_apply]
      exact hEvalZero i q
    rw [h3] at h2
    exact (ContinuousLinearMap.ext_iff.1 (h2.unique (hasFDerivAt_const (0 : ℂ) _)) v)
  obtain ⟨r, hr, hr0, hrd⟩ := exists_differentiable_local_inverse (t.hasStrictFDerivAt.comp (s, p' a) hD') hInjComp hdim
  simp only [hx] at hr hr0 hrd
  have hDiffAtComp : DifferentiableAt ℂ (fun z => t (φ z)) (p a) := t.differentiableAt.comp _ (h.differentiable3 _)
  have hψ : DifferentiableAt ℂ (fun z => r (t (φ z))) (p a) := hrd.comp (p a) hDiffAtComp
  refine ⟨a, s, fun z => r (t (φ z)), hs, hr0, hψ, ?_⟩
  have e1 : ∀ᶠ z in 𝓝 (p a), φ z ∈ U := (h.differentiable3 _).continuousAt.eventually hU
  have e2 : ∀ᶠ z in 𝓝 (p a), cone2 φ' (r (t (φ z))) ∈ U := by
    have c1 : Tendsto (fun z => r (t (φ z))) (𝓝 (p a)) (𝓝 (s, p' a)) := hr0 ▸ hψ.continuousAt
    have c2 : Tendsto (cone2 φ') (𝓝 (s, p' a)) (𝓝 (φ (p a))) := hx ▸ hD'.continuousAt
    exact (c2.comp c1).eventually hU
  filter_upwards [e1, e2, hDiffAtComp.continuousAt.eventually hr] with z h1 h2 h3
  refine hinj h2 h1 (Prod.ext h3 (funext fun i => ?_))
  exact (hEvalZero i _).trans (hQEval9 i z).symm

theorem exists_affine_projective_equivalence {κ T : Type} [Fintype κ] [AddCommGroup T] {φ φ' : E → ι → ℂ} (h : StructuralData φ) (h' : StructuralData φ')
    (p p' : T →+ E) {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (hKGe3 : 16 ≤ K) (hd : HasDenseRange φ p K) (hd' : HasDenseRange φ' p' K)
    (hProportional : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (R : E →L[ℂ] E) (b : E), ∀ z, ∃ s : ℂ, s ≠ 0 ∧ φ' (R z + b) = s • φ z := by
  obtain ⟨a, s, ψ, hs, hPsiAtPoint, hPsiSpec, hψ⟩ := exists_local_differentiable_correspondence h h' hdim hrel hk hK hd hd' hProportional
  obtain ⟨b₀, hb₀⟩ := h.exists_coord_ne_zero2 ((2 : ℂ) • p a + p a)
  obtain ⟨b₁, hb₁⟩ := h'.exists_coord_ne_zero2 ((2 : ℂ) • p' a + p' a)
  obtain ⟨a₁, ha₁⟩ := h'.exists_coord_ne_zero2 (p' a)
  choose Q hQ hQEval8 using fun i => h.doubling (p a) i b₀
  choose Q' hQ' hExpansion11 using fun i => h'.doubling (p' a) i b₁
  have hG : ∀ i j z, Q' i (φ' z) * Q j (φ' z) - Q' j (φ' z) * Q i (φ' z) = 0 := by
    intro i j
    refine hd' 16 hKGe3 _ (((hQ' i).mul (hQ j)).sub2 ((hQ' j).mul (hQ i))) fun c => ?_
    obtain ⟨u, hu, huEq⟩ := hProportional c
    obtain ⟨r, -, hrEq⟩ := hProportional (c + c - a)
    rw [map_sub, map_add, map_sub, map_add, ← two_smul ℂ, ← two_smul ℂ] at hrEq
    have hi := hQEval8 i (p c)
    have hj := hQEval8 j (p c)
    rw [huEq, (hQ i).smul_eq_pow_mul, hrEq] at hi
    rw [huEq, (hQ j).smul_eq_pow_mul, hrEq] at hj
    simp only [Pi.smul_apply, smul_eq_mul] at hi hj
    refine mul_left_cancel₀ (pow_ne_zero 8 hu) ?_
    show u ^ 8 * (Q' i (φ' (p' c)) * Q j (φ' (p' c)) - Q' j (φ' (p' c)) * Q i (φ' (p' c))) = _
    rw [← hExpansion11 i, ← hExpansion11 j]
    linear_combination
      (φ' ((2 : ℂ) • p' c - p' a) j * φ' ((2 : ℂ) • p' c + p' a) b₁) * hi -
        (φ' ((2 : ℂ) • p' c - p' a) i * φ' ((2 : ℂ) • p' c + p' a) b₁) * hj
  have hc := h.differentiable3.continuous
  have hc' := h'.differentiable3.continuous
  have hx : s • φ' (p' a) = φ (p a) := by
    have := hψ.self_of_nhds
    rwa [hPsiAtPoint] at this
  have t0 : Tendsto ψ (𝓝 (p a)) (𝓝 (s, p' a)) := hPsiAtPoint ▸ hPsiSpec.continuousAt
  have t1 : Tendsto (fun z => (ψ z).2) (𝓝 (p a)) (𝓝 (p' a)) := (continuous_snd.tendsto _).comp t0
  have hTwoSmulSub : ∀ w : E, (2 : ℂ) • w - w = w := fun w => by rw [two_smul, add_sub_cancel_right]
  have t2 : Tendsto (fun z => (2 : ℂ) • z - p a) (𝓝 (p a)) (𝓝 (p a)) := by
    have : Continuous fun z : E => (2 : ℂ) • z - p a := by fun_prop
    simpa only [hTwoSmulSub] using this.tendsto (p a)
  have hTendstoReflect : Tendsto (fun z => (2 : ℂ) • (ψ z).2 - p' a) (𝓝 (p a)) (𝓝 (p' a)) := by
    simpa only [hTwoSmulSub] using (t1.const_smul (2 : ℂ)).sub_const (p' a)
  have hTendstoDenom : Tendsto (fun z => φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 (φ' (p' a) a₁)) :=
    (((continuous_apply a₁).comp hc').tendsto _).comp hTendstoReflect
  have hTendstoRatio : Tendsto (fun z => φ ((2 : ℂ) • z - p a) a₁ / φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 s) := by
    have := ((((continuous_apply a₁).comp hc).tendsto _).comp t2).div hTendstoDenom ha₁
    convert this using 2
    · rfl
    · simp only [Function.comp, ← hx, Pi.smul_apply, smul_eq_mul]
      field_simp
  have n0 : ∀ᶠ z in 𝓝 (p a), φ ((2 : ℂ) • z + p a) b₀ ≠ 0 := by
    have : Continuous fun z : E => φ ((2 : ℂ) • z + p a) b₀ := by fun_prop
    exact this.continuousAt.eventually_ne hb₀
  have n1 : ∀ᶠ z in 𝓝 (p a), φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁ ≠ 0 := by
    have : Continuous fun z : E => φ' ((2 : ℂ) • z + p' a) b₁ := by fun_prop
    exact t1.eventually (this.continuousAt.eventually_ne hb₁)
  obtain ⟨D', hD', hi'⟩ := h'.cone_strict_deriv_injective (s, p' a) hs
  obtain ⟨U, hU, hinj⟩ := exists_injOn_of_strict_deriv_injective hD' hi'
  have hEventuallyReflect : ∀ᶠ z in 𝓝 (p a), (ψ ((2 : ℂ) • z - p a)).2 = (2 : ℂ) • (ψ z).2 - p' a := by
    filter_upwards [hψ, t2.eventually hψ, n0, n1, hTendstoDenom.eventually_ne ha₁, (t0.comp t2).eventually hU,
      (hTendstoRatio.prodMk_nhds hTendstoReflect).eventually hU] with z e1 e2 m0 m1 hMem95 u1 hMemSecond
    refine congrArg Prod.snd (hinj u1 hMemSecond (e2.trans (eq_smul_of_cross_mul_eq hMem95 fun j => ?_)))
    have g := hG a₁ j (ψ z).2
    rw [← hExpansion11 a₁, ← hExpansion11 j] at g
    have hi := hQEval8 a₁ z
    have hj := hQEval8 j z
    rw [← e1, cone2, (hQ _).smul_eq_pow_mul] at hi hj
    refine mul_left_cancel₀ (mul_ne_zero m0 m1) ?_
    linear_combination (ψ z).1 ^ 8 * g +
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁ * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hj -
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) j * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hi
  have tr : Tendsto (fun u : E => p a + u) (𝓝 0) (𝓝 (p a)) := by
    simpa using (continuous_const_add (p a)).tendsto (0 : E)
  have hDiffAtShift : DifferentiableAt ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0 := by
    have h1 : DifferentiableAt ℂ ψ (p a + 0) := by rwa [add_zero]
    exact ((h1.comp (0 : E) (differentiableAt_id.const_add (p a))).snd).sub_const _
  have hLocalLimit := eventually_eq_linear_of_doubling hDiffAtShift.hasFDerivAt (by simp [hPsiAtPoint]) ((tr.eventually hEventuallyReflect).mono fun u hu => by
    have e : (2 : ℂ) • (p a + u) - p a = p a + (2 : ℂ) • u := by rw [smul_add, two_smul]; abel
    rw [e] at hu
    show (ψ (p a + (2 : ℂ) • u)).2 - p' a = (2 : ℂ) • ((ψ (p a + u)).2 - p' a)
    rw [hu, smul_sub, two_smul ℂ (p' a)]; abel)
  set R := fderiv ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0
  have hWronsk : ∀ i j u, φ (p a + u) i * φ' (R u + p' a) j - φ (p a + u) j * φ' (R u + p' a) i = 0 := by
    intro i j
    have d1 := h.differentiable3
    have d2 := h'.differentiable3
    refine eq_zero_of_eventually_eq_zero (a := 0) (by fun_prop) ?_
    filter_upwards [hLocalLimit, tr.eventually hψ] with u e1 e2
    rw [← e1, sub_add_cancel, ← e2, cone2]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨R, p' a - R (p a), fun z => ?_⟩
  obtain ⟨i, hi⟩ := h.exists_coord_ne_zero2 z
  obtain ⟨j, hj⟩ := h'.exists_coord_ne_zero2 (R z + (p' a - R (p a)))
  have hProportional2 : φ' (R z + (p' a - R (p a))) = (φ' (R z + (p' a - R (p a))) i / φ z i) • φ z := by
    refine eq_smul_of_cross_mul_eq hi fun c => ?_
    have := hWronsk i c (z - p a)
    rw [add_sub_cancel, map_sub, show R z - R (p a) + p' a = R z + (p' a - R (p a)) by abel] at this
    exact sub_eq_zero.1 this
  refine ⟨_, fun h0 => hj ?_, hProportional2⟩
  rw [hProportional2, h0, zero_smul, Pi.zero_apply]

end Siegel2.ConeMap
