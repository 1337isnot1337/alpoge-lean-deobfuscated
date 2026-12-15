/- Reading edition
Proves that a dense graph between theta-embedded covers yields a compatible real linear
lift, unique on the covers and conjugation-equivariant, and that mutually inverse graphs
give a compatible linear isomorphism.
-/

import P.Periods.D.DuplicationFormulaAndGraphClosure

section

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix MvPolynomial Filter Topology

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : ThetaEmbeddedCover g q m C Γ} {Y' : ThetaEmbeddedCover g q m' C' Γ}
  {S : Set (C × C')} {G : Fin m' → MvPolynomial (Fin m) ℂ}

private theorem eval_aeval_eq_eval {ι κ : Type} (x : κ → ℂ) (H : ι →
    MvPolynomial κ ℂ) (Q : MvPolynomial ι ℂ) :
    eval x (aeval H Q) = eval (fun i => eval x (H i)) Q := by
  induction Q using MvPolynomial.induction_on <;> simp_all

private theorem differentiable_polynomial_eval {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι →
    ℂ} (h : Differentiable ℂ f)
    (Q : MvPolynomial ι ℂ) : Differentiable ℂ fun z => eval (f z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p p' a b => simpa only [map_add] using a.fun_add b
  | mul_X p i a => simpa only [map_mul, eval_X] using a.fun_mul (differentiable_pi.1 h i)

private theorem ThetaEmbeddedCover.IsGraph.hEvalZero7 (h : Y.IsGraph Y' d S) {r : ℕ}
    (hr : r ≤ densityDegreeBound g q d)
    {Q : MvPolynomial (Fin m) ℂ} (hQ : Q.IsHomogeneous r)
    (z : ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → eval (Y.includePointVariables a) Q = 0)
      (a : RealCoordinatePair (Fin g)) :
    eval (Y.includePointVariables a) Q = 0 := by
  refine h.dense r hr Q hQ (fun a ⟨p, hp, e⟩ => ?_) a
  obtain ⟨a', e'⟩ := Y'.cover.surjective p.2
  exact z a a' (by rwa [← e, e'])

private theorem ThetaEmbeddedCover.IsGraph.exists_proportional_image (h : Y.IsGraph Y' d S) (hG : Y.matchesPackedMasks Y' d S G)
    (a : RealCoordinatePair (Fin g)) :
    ∃ a', ∃ c : ℂ, (fun i => eval (Y.includePointVariables a) (G i)) = c • Y'.includePointVariables a' := by
  by_contra! k
  obtain ⟨f, Λ, M⟩ := Y'.invariant_system_of_spanning_sections.exists_importedModel
  obtain ⟨P, hP⟩ := Y'.cover.siegelProof.exists_period_map_equiv
  obtain ⟨Q, Q₁, Q₂, Q₃⟩ := M.exists_homogeneous_chart_numerator Y'.invariant_system_of_spanning_sections (y := fun i => eval (Y.includePointVariables a) (G i))
    (fun e => k 0 0 (e.trans (zero_smul _ _).symm)) fun z c e => by
      obtain ⟨a', rfl⟩ := P.surjective z
      obtain ⟨u, -, hu⟩ := M.value a'
      rw [hP, hu, smul_smul] at e
      exact k a' _ e
  refine Q₃ ((eval_aeval_eq_eval _ G Q).symm.trans (h.hEvalZero7 ?_ (Q₁.aeval G hG.1) (fun b b' hb =>
    ?_) a))
  · rw [densityDegreeBound, mul_comm d]
    omega
  · obtain ⟨c, hc⟩ := hG.2.2 b b' hb
    rw [eval_aeval_eq_eval, funext hc, eval_scale_of_homogeneous Q₁]
    exact mul_eq_zero_of_right _ (Q₂ _)

private theorem ThetaEmbeddedCover.exists_double_certificate_index (Y : ThetaEmbeddedCover g q m C Γ) :
    ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    (∀ i, (D i).IsHomogeneous 4) ∧ ∀ a i,
      eval (Y.includePointVariables a) (D i) = Y.includePointVariables (2 • a) i := by
  obtain ⟨D, hD⟩ := Y.invariant_system_of_spanning_sections.exists_double_certificate_index
  exact ⟨D, fun i => (hD i).1, fun a i => ((hD i).2 _).symm.trans (congrArg _ (smul_comm _ _ _))⟩

private theorem ThetaEmbeddedCover.IsGraph.exists_double_certificate_index (h : Y.IsGraph Y' d S) (hG : Y.matchesPackedMasks Y' d S G)
    {a a' : RealCoordinatePair (Fin g)}
    {c : ℂ} (c₀ : c ≠ 0) (e : ∀ i, eval (Y.includePointVariables a) (G i) = c * Y'.includePointVariables a' i) :
    ∃ c' : ℂ, ∀ i, eval (Y.includePointVariables (2 • a)) (G i) = c' * Y'.includePointVariables (2 • a') i := by
  obtain ⟨D, D₁, D₂⟩ := Y.exists_double_certificate_index
  obtain ⟨D', D₃, D₄⟩ := Y'.exists_double_certificate_index
  have v : ∀ {b b'} {u : ℂ}, (∀ i, eval (Y.includePointVariables b) (G i) = u * Y'.includePointVariables b' i) → ∀ i j,
      eval (Y.includePointVariables b) (aeval D (G i) * aeval G (D' j)) =
        eval (Y.includePointVariables (2 • b)) (G i) * (u ^ 4 * Y'.includePointVariables (2 • b') j) := fun hb i j => by
    rw [map_mul, eval_aeval_eq_eval, eval_aeval_eq_eval, funext (D₂ _), funext hb, eval_scale_of_homogeneous (D₃ j),
      D₄]
  have w : ∀ i j, (aeval D (G i) * aeval G (D' j)).IsHomogeneous (4 * d + d * 4) := fun i j =>
    ((hG.1 i).aeval D D₁).mul ((D₃ j).aeval G hG.1)
  refine (exists_scalar_iff_cross_mul_eq (ThetaEmbeddedCover.point_coordinates_ne_zero _)).2 fun i j => ?_
  have := h.hEvalZero7 (by rw [densityDegreeBound]; omega) ((w i j).sub (w j i)) (fun b b' hb => by
    obtain ⟨u, hu⟩ := hG.2.2 b b' hb
    obtain ⟨u', hu'⟩ :=
      hG.2.2 (2 • b) (2 • b') (by simpa only [map_nsmul, Prod.smul_mk] using h.double _ hb)
    rw [map_sub, v hu, v hu, hu', hu']
    ring) a
  rw [map_sub, v e, v e] at this
  exact mul_left_cancel₀ (pow_ne_zero 4 c₀) (by linear_combination this)

private theorem ThetaEmbeddedCover.IsGraph.nonempty_lift_int (h : Y.IsGraph Y' d S) (hG : Y.matchesPackedMasks Y' d S G) :
    ∃ U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g), (∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a,
      periodMap Y'.cover.Ω (U a) = T *ᵥ periodMap Y.cover.Ω a) ∧
      ∀ a, ∃ c : ℂ, ∀ i, eval (Y.includePointVariables a) (G i) = c * Y'.includePointVariables (U a) i := by
  obtain ⟨f, Λ, M⟩ := Y.invariant_system_of_spanning_sections.exists_importedModel
  obtain ⟨f', Λ', M'⟩ := Y'.invariant_system_of_spanning_sections.exists_importedModel
  obtain ⟨P, hP⟩ := Y.cover.siegelProof.exists_period_map_equiv
  obtain ⟨P', hP'⟩ := Y'.cover.siegelProof.exists_period_map_equiv
  choose u u₀ hu using M.value
  choose u' uPrimeZero hu' using M'.value
  rw [← hP] at hu
  rw [← hP'] at hu'
  have e : ∀ a i, eval (f (P a)) (G i) = u a ^ d * eval (Y.includePointVariables a) (G i) := fun a i => by
    rw [hu]
    exact eval_scale_of_homogeneous (hG.1 i) _ _
  have up : ∀ {a a'} {c : ℂ}, (∀ i, eval (Y.includePointVariables a) (G i) = c * Y'.includePointVariables a' i) →
      (fun i => eval (f (P a)) (G i)) = (u a ^ d * c / u' a') • f' (P' a') :=
        fun {a a' c} k => funext fun i => by
    rw [e, k, hu', smul_smul, div_mul_cancel₀ _ (uPrimeZero a'), ← mul_assoc]
    rfl
  have down : ∀ {a a'} {c : ℂ}, (fun i => eval (f (P a)) (G i)) = c • f' (P' a') →
      ∀ i, eval (Y.includePointVariables a) (G i) = c * u' a' / u a ^ d * Y'.includePointVariables a' i :=
        fun {a a' c} k i => by
    have := congrFun k i
    rw [e, hu', smul_smul] at this
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (u₀ a)), mul_comm]
    exact this
  obtain ⟨T, hT⟩ := M'.embeds.exists_linear_lift_of_doubling_map (Φ := fun z i => eval (f z) (G i))
    (differentiable_pi.2 fun i => differentiable_polynomial_eval M.embeds.differentiable _)
    (fun z => by
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', c, k⟩ := h.exists_proportional_image hG a
      exact ⟨_, _, up (congrFun k)⟩)
    (fun z => by
      obtain ⟨i, hi⟩ := hG.2.1
      have := e 0 i
      rw [map_zero P] at this
      exact mul_ne_zero (pow_ne_zero _ (u₀ 0)) hi (this.symm.trans (congrFun z i)))
    (by
      obtain ⟨c, k⟩ := hG.2.2 0 0 (by rw [map_zero, map_zero]; exact h.zero)
      exact ⟨_, by simpa only [map_zero] using up k⟩)
    fun z w c c₀ k => by
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨a', rfl⟩ := P'.surjective w
      obtain ⟨c', k'⟩ :=
        h.exists_double_certificate_index hG (div_ne_zero (mul_ne_zero c₀ (uPrimeZero a')) (pow_ne_zero _ (u₀ a))) (down k)
      exact ⟨_, by simpa only [map_nsmul] using up k'⟩
  refine ⟨P'.symm.toLinearMap ∘ₗ T.restrictScalars ℝ ∘ₗ P.toLinearMap, ⟨LinearMap.toMatrix' T,
    fun a => ?_⟩, fun a => ?_⟩
  · rw [← hP, ← hP', LinearMap.toMatrix'_mulVec]
    exact P'.apply_symm_apply _
  · obtain ⟨c, k⟩ := hT (P a)
    exact ⟨_, down (k.trans (congrArg (fun w => c • f' w) (P'.apply_symm_apply _).symm))⟩

theorem ThetaEmbeddedCover.IsGraph.exists_linear_form_of_span (h : Y.IsGraph Y' d S) (hG : Y.matchesPackedMasks Y' d S G) :
    ∃ U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g), (∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a,
      periodMap Y'.cover.Ω (U a) = T *ᵥ periodMap Y.cover.Ω a) ∧
      (∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0) ∧ Y.matchesPackedMasks Y' d (Y.evalGraphClosure Y' U) G := by
  obtain ⟨U, hU, k⟩ := h.nonempty_lift_int hG
  have ker : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0 := fun a ha => by
    obtain ⟨c, hc⟩ := ThetaEmbeddedCover.cover_eq_iff_proportional.1 (ha.trans (map_zero _).symm)
    have c₀ : c ≠ 0 := fun z => Y.point_coordinates_ne_zero a (funext fun i => by simp [hc, z])
    have e : ∀ i, eval (Y.includePointVariables a) (G i) = c ^ d * eval (Y.includePointVariables 0) (G i) := fun i => by
      rw [funext hc, eval_scale_of_homogeneous (hG.1 i)]
    obtain ⟨u, hu⟩ := k a
    obtain ⟨w, hw⟩ := k 0
    obtain ⟨j, hj⟩ := hG.2.1
    have u₀ : u ≠ 0 := fun z => mul_ne_zero (pow_ne_zero d c₀) hj (by rw [← e, hu, z, zero_mul])
    refine (ThetaEmbeddedCover.cover_eq_iff_proportional.2 ⟨c ^ d * w / u, fun i => ?_⟩).trans (map_zero _)
    rw [div_mul_eq_mul_div, eq_div_iff u₀, mul_comm, ← hu, e, hw, map_zero U, mul_assoc]
  refine ⟨U, hU, ker, hG.1, hG.2.1, fun a a' ⟨b, hb⟩ => ?_⟩
  obtain ⟨e, e'⟩ := Prod.mk.inj hb
  have := ker (a - b) (by rw [map_sub, e, sub_self])
  rw [map_sub, map_sub, sub_eq_zero, e'] at this
  obtain ⟨c, hc⟩ := ThetaEmbeddedCover.cover_eq_iff_proportional.1 this
  obtain ⟨u, hu⟩ := k a
  exact ⟨u * c, fun i => by rw [hu, hc, mul_assoc]⟩

end PeriodLatticeRealization

end

section

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix MvPolynomial Filter Topology

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : ThetaEmbeddedCover g q m C Γ} {Y' : ThetaEmbeddedCover g q m' C' Γ}
  {S : Set (C × C')}

private theorem eventually_ne_zero3 {Q : MvPolynomial (Fin m) ℂ} (h : eval (Y.includePointVariables 0) Q ≠ 0) :
    ∀ᶠ a in 𝓝 0, eval (Y.includePointVariables a) Q ≠ 0 := by
  have c : Continuous Y.includePointVariables := continuous_pi fun i =>
    (IsThetaForm.continuous2 (Y.invariant_system_of_spanning_sections.isTheta i).1).comp (continuous_const_smul 16)
  exact ((MvPolynomial.continuous_eval Q).comp c).continuousAt.eventually_ne h

private theorem scalar_ne_zero {ι : Type} {x y : ι → ℂ} {c : ℂ} (h : ∀ i,
    x i = c * y i) {i} (k : x i ≠ 0) :
    c ≠ 0 := by
  rintro rfl
  exact k (by rw [h, zero_mul])

private theorem exists_scalar_of_conjugate_action {σ : Γ} {a b : RealCoordinatePair (Fin g)}
    (k : Y.action σ (Y.cover.map a) = Y.cover.map b) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d →
      σ.1 (eval (Y.includePointVariables a) Q) = c * eval (Y.includePointVariables b) (map (σ.1 : ℂ →+* ℂ) Q) := by
  obtain ⟨c, hc⟩ := ThetaEmbeddedCover.action_eq_iff_proportional.1 k
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ThetaEmbeddedCover.point_coordinates_ne_zero (Y := Y) a)
  refine ⟨c ^ d, pow_ne_zero _ (scalar_ne_zero hc (i := i) ((map_ne_zero σ.1).2 hi)), fun Q hQ =>
    ?_⟩
  rw [← eval_scale_of_homogeneous (hQ.map _), ← funext hc]
  exact map_eval (σ.1 : ℂ →+* ℂ) (Y.includePointVariables a) Q

private theorem matchesPackedMasks_map_conj (h : Y.IsGraph Y' d S) {G} (hG : Y.matchesPackedMasks Y' d S G) (σ : Γ) :
    Y.matchesPackedMasks Y' d S fun i => map (σ.1 : ℂ →+* ℂ) (G i) := by
  refine ⟨fun i => (hG.1 i).map _, ?_, fun a a' ha => ?_⟩
  · obtain ⟨i, hi⟩ := hG.2.1
    obtain ⟨c, -, hc⟩ := exists_scalar_of_conjugate_action (Y := Y) (d := d) (σ := σ) (a := 0) (b := 0) (by simp)
    refine ⟨i, fun k => hi ?_⟩
    rw [← map_eq_zero σ.1, hc _ (hG.1 i), k, mul_zero]
  · have hs := h.bounded_images_form_sublattice σ⁻¹ _ ha
    obtain ⟨b, hb⟩ := Y.cover.surjective (Y.action σ⁻¹ (Y.cover.map a))
    obtain ⟨b', hb'⟩ := Y'.cover.surjective (Y'.action σ⁻¹ (Y'.cover.map a'))
    rw [← hb, ← hb'] at hs
    obtain ⟨c, hc⟩ := hG.2.2 b b' hs
    obtain ⟨c₁, h₀, h₁⟩ := exists_scalar_of_conjugate_action (Y := Y) (d := d) (σ := σ) (a := b) (b := a)
      (by rw [hb, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
    obtain ⟨c₂, h₂⟩ := (ThetaEmbeddedCover.action_eq_iff_proportional (Y := Y') (σ := σ) (a := b') (b := a')).1
      (by rw [hb', ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply])
    refine ⟨c₁⁻¹ * (σ.1 c * c₂), fun i => ?_⟩
    rw [mul_assoc, mul_assoc, ← h₂, ← map_mul, ← hc, h₁ _ (hG.1 i), inv_mul_cancel_left₀ h₀]

private theorem replacement_minor_eq_lead_mul_sum (h : Y.IsGraph Y' d S) {G H} (hG : Y.matchesPackedMasks Y' d S G)
    (hH : Y.matchesPackedMasks Y' d S H) (a i j) :
    eval (Y.includePointVariables a) (G i) * eval (Y.includePointVariables a) (H j) =
      eval (Y.includePointVariables a) (G j) * eval (Y.includePointVariables a) (H i) := by
  have := h.dense (d + d) (by unfold densityDegreeBound; omega) (G i * H j - G j * H i)
    (((hG.1 i).mul (hH.1 j)).sub ((hG.1 j).mul (hH.1 i))) (fun b ⟨p, hp, e⟩ => ?_) a
  · simpa only [map_sub, map_mul, sub_eq_zero] using this
  · obtain ⟨b', hb'⟩ := Y'.cover.surjective p.2
    have hp' : (Y.cover.map b, Y'.cover.map b') ∈ S := by rwa [hb', ← e]
    obtain ⟨c, hc⟩ := hG.2.2 b b' hp'
    obtain ⟨c', hc'⟩ := hH.2.2 b b' hp'
    simp only [map_sub, map_mul, hc, hc']
    ring

private theorem cover_map_eq_of_two_lifts (h : Y.IsGraph Y' d S) {G H}
    {U W : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)}
    (hG : Y.matchesPackedMasks Y' d S G) (hH : Y.matchesPackedMasks Y' d S H) (hCompat2 : Y.matchesPackedMasks Y' d (Y.evalGraphClosure Y' U) G)
    (hSecondCoord : Y.matchesPackedMasks Y' d (Y.evalGraphClosure Y' W) H) (a) : Y'.cover.map (U a) = Y'.cover.map (W a) := by
  obtain ⟨i, hi⟩ := hG.2.1
  obtain ⟨j, hj⟩ := hH.2.1
  refine DFunLike.congr_fun (add_hom_eq_of_eventually_eq_near_zero
    (u := Y'.cover.map.comp U.toAddMonoidHom)
    (v := Y'.cover.map.comp W.toAddMonoidHom) ?_) a
  filter_upwards [eventually_ne_zero3 hi, eventually_ne_zero3 hj] with b hb hb'
  change Y'.cover.map (U b) = Y'.cover.map (W b)
  obtain ⟨c, hc⟩ := hCompat2.2.2 b (U b) ⟨b, rfl⟩
  obtain ⟨c', hc'⟩ := hSecondCoord.2.2 b (W b) ⟨b, rfl⟩
  refine ThetaEmbeddedCover.cover_eq_iff_proportional.2 ((exists_scalar_iff_cross_mul_eq (ThetaEmbeddedCover.point_coordinates_ne_zero _)).2 fun r
    s => ?_)
  have := replacement_minor_eq_lead_mul_sum h hG hH b r s
  rw [hc, hc, hc', hc'] at this
  apply mul_left_cancel₀ (mul_ne_zero (scalar_ne_zero hc hb) (scalar_ne_zero hc' hb'))
  linear_combination this

theorem ThetaEmbeddedCover.IsGraph.exists_compatible_lift2 (h : Y.IsGraph Y' d S) :
    ∃ U G, Y.IsCompatibleLift2 Y' U ∧ Y.matchesPackedMasks Y' d S G ∧ Y.matchesPackedMasks Y' d (Y.evalGraphClosure Y' U) G := by
  obtain ⟨G, hG⟩ := h.existsImage
  obtain ⟨U, lin, ker, hU⟩ := h.exists_linear_form_of_span hG
  refine ⟨U, G, ⟨lin, ker, fun σ n a a' _ _ k => ?_⟩, hG, hU⟩
  obtain ⟨W, -, -, hW⟩ := h.exists_linear_form_of_span (matchesPackedMasks_map_conj h hG σ)
  have e := cover_map_eq_of_two_lifts h hG (matchesPackedMasks_map_conj h hG σ) hU hW
  let Φ : C →+ C' := Y.cover.map.liftOfSurjective Y.cover.surjective
    ⟨Y'.cover.map.comp U.toAddMonoidHom, fun x hx => ker x hx⟩
  have hΦ : ∀ x, Φ (Y.cover.map x) = Y'.cover.map (U x) := fun x =>
    AddMonoidHom.liftOfRightInverse_comp_apply ..
  obtain ⟨i, hi⟩ := hG.2.1
  rw [← hΦ a', ← k]
  refine DFunLike.congr_fun (add_hom_eq_of_eventually_eq_near_zero
    (u := (Y'.action σ).toAddMonoidHom.comp (Y'.cover.map.comp U.toAddMonoidHom))
    (v := Φ.comp ((Y.action σ).toAddMonoidHom.comp Y.cover.map)) ?_) a
  filter_upwards [eventually_ne_zero3 hi] with b hb
  obtain ⟨b', hb'⟩ := Y.cover.surjective (Y.action σ (Y.cover.map b))
  change Y'.action σ (Y'.cover.map (U b)) = Φ (Y.action σ (Y.cover.map b))
  rw [← hb', hΦ, e b']
  obtain ⟨c, hc⟩ := hU.2.2 b (U b) ⟨b, rfl⟩
  obtain ⟨c', hc'⟩ := hW.2.2 b' (W b') ⟨b', rfl⟩
  obtain ⟨c₁, -, h₁⟩ := exists_scalar_of_conjugate_action (d := d) hb'.symm
  have c₀ : σ.1 c ≠ 0 := (map_ne_zero σ.1).2 (scalar_ne_zero hc hb)
  refine ThetaEmbeddedCover.action_eq_iff_proportional.2 ⟨(σ.1 c)⁻¹ * (c₁ * c'), fun j => ?_⟩
  rw [mul_assoc, mul_assoc, ← hc', ← h₁ _ (hG.1 j), hc, map_mul, inv_mul_cancel_left₀ c₀]

private theorem eq_zero_of_cover_map_vanishes {W : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)} (h : ∀ a,
    Y.cover.map (W a) = 0) :
    W = 0 := by
  have key : ∀ x : ℝ, (∀ t : ℝ, ∃ z : ℤ, t * x = z) → x = 0 := by
    intro x hx
    by_contra x₀
    obtain ⟨z, hz⟩ := hx (2 * x)⁻¹
    have : (2 * z : ℤ) = 1 := by
      have : (2 * z : ℝ) = 1 := by rw [← hz]; field_simp
      exact_mod_cast this
    omega
  refine LinearMap.ext fun a => Prod.ext (funext fun i => key _ fun t => ?_) (funext fun i =>
    key _ fun t => ?_)
  · obtain ⟨l, hl⟩ := Y.cover.integral _ (h (t • a))
    exact ⟨l.1 i, by simpa [integerToRealPair] using congrArg (fun v => v.1 i) hl⟩
  · obtain ⟨l, hl⟩ := Y.cover.integral _ (h (t • a))
    exact ⟨l.2 i, by simpa [integerToRealPair] using congrArg (fun v => v.2 i) hl⟩

private theorem comp_eq_id_of_inverse_generic_maps (h : Y.IsGraph Y' d S) {G H} {U W : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair
    (Fin g)}
    (hG : Y.matchesPackedMasks Y' d S G) (hH : Y'.matchesPackedMasks Y d (Prod.swap ⁻¹' S) H)
      (hCompat2 : Y.matchesPackedMasks Y' d (Y.evalGraphClosure Y' U) G)
    (hSecondCoord : Y'.matchesPackedMasks Y d (Y'.evalGraphClosure Y W) H) : W ∘ₗ U = LinearMap.id := by
  have ev : ∀ (x : Fin m → ℂ) i, eval x (aeval G (H i)) = eval (fun j => eval x (G j)) (H i) :=
    fun x i => by
    rw [aeval_eq_bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    exact aeval_bind₁ ..
  have minor : ∀ a i j, eval (Y.includePointVariables a) (aeval G (H i)) * Y.includePointVariables a j =
      eval (Y.includePointVariables a) (aeval G (H j)) * Y.includePointVariables a i := fun a i j => by
    have := h.dense (d * d + 1) (by
      unfold densityDegreeBound; omega) (aeval G (H i) * X j - aeval G (H j) * X i)
      ((((hH.1 i).aeval G hG.1).mul (isHomogeneous_X _ j)).sub (((hH.1 j).aeval G hG.1).mul
        (isHomogeneous_X _ i)))
      (fun b ⟨p, hp, e⟩ => ?_) a
    · simpa only [map_sub, map_mul, sub_eq_zero, eval_X] using this
    · obtain ⟨b', hb'⟩ := Y'.cover.surjective p.2
      have hp' : (Y.cover.map b, Y'.cover.map b') ∈ S := by rwa [hb', ← e]
      obtain ⟨c, hc⟩ := hG.2.2 b b' hp'
      obtain ⟨c', hc'⟩ := hH.2.2 b' b hp'
      simp only [map_sub, map_mul, eval_X, ev, hc, eval_scale_of_homogeneous (hH.1 _), hc']
      ring
  obtain ⟨i, hi⟩ := hG.2.1
  obtain ⟨j, hj⟩ := hH.2.1
  have h₀ : eval (Y.includePointVariables 0) (aeval G (H j)) ≠ 0 := by
    obtain ⟨c, hc⟩ := hCompat2.2.2 0 (U 0) ⟨0, rfl⟩
    simp only [ev, hc, eval_scale_of_homogeneous (hH.1 _), map_zero]
    exact mul_ne_zero (pow_ne_zero _ (scalar_ne_zero hc hi)) hj
  have e : Y.cover.map.comp (W ∘ₗ U).toAddMonoidHom = Y.cover.map := by
    refine add_hom_eq_of_eventually_eq_near_zero ?_
    filter_upwards [eventually_ne_zero3 h₀] with b hb
    obtain ⟨c, hc⟩ := hCompat2.2.2 b (U b) ⟨b, rfl⟩
    obtain ⟨c', hc'⟩ := hSecondCoord.2.2 (U b) (W (U b)) ⟨U b, rfl⟩
    have hWitness : ∀ r, eval (Y.includePointVariables b) (aeval G (H r)) = c ^ d * c' * Y.includePointVariables
      (W (U b)) r := fun r => by
      simp only [ev, hc, eval_scale_of_homogeneous (hH.1 _), hc', mul_assoc]
    refine ThetaEmbeddedCover.cover_eq_iff_proportional.2 ((exists_scalar_iff_cross_mul_eq (ThetaEmbeddedCover.point_coordinates_ne_zero _)).2 fun r
      s => ?_)
    have := minor b r s
    rw [hWitness, hWitness, mul_assoc, mul_assoc _ _ (Y.includePointVariables b r)] at this
    exact mul_left_cancel₀ (scalar_ne_zero hWitness hb) this
  rw [← sub_eq_zero]
  refine eq_zero_of_cover_map_vanishes (Y := Y) fun a => ?_
  rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
  exact DFunLike.congr_fun e a

theorem ThetaEmbeddedCover.IsGraph.exists_differential_equiv_rat (h : Y.IsGraph Y' d S) (h' : Y'.IsGraph Y d
    (Prod.swap ⁻¹' S)) :
    ∃ U : RealCoordinatePair (Fin g) ≃ₗ[ℝ] RealCoordinatePair (Fin g), Y.IsCompatibleLift2 Y' U ∧ Y'.IsCompatibleLift2 Y U.symm := by
  obtain ⟨U, G, hU, hG, hCompat2⟩ := h.exists_compatible_lift2
  obtain ⟨W, H, hW, hH, hSecondCoord⟩ := h'.exists_compatible_lift2
  exact ⟨LinearEquiv.ofLinearMap U W (comp_eq_id_of_inverse_generic_maps h' hH hG hSecondCoord hCompat2) (comp_eq_id_of_inverse_generic_maps h hG hH hCompat2 hSecondCoord), hU, hW⟩

end PeriodLatticeRealization

end
