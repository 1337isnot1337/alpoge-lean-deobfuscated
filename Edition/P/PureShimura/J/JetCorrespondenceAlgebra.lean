/- Reading edition
Develops iterated directional derivatives along vector fields, their linearity, inverse
and analyticity rules, and shows jet correspondences form a subring closed under
inversion, pullbacks and vanishing transfer.
-/

import P.PureShimura.V.VectorFieldJetsAndConjugationAxioms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.JetCorrespondenceAlgebra
open Complex Filter Topology
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : ι → E → E} {σ : ℂ ≃+* ℂ} {τ : ι → ι} {p p' : E}
  {F F' G G' : E → ℂ} {x : ι}

theorem iterDeriv_cons2 (w : List ι) : aevalTower_aeval_scaled V (x :: w) F = coordWeight V x (aevalTower_aeval_scaled V w F) := rfl
theorem iterDeriv_append2 (w : List ι) : aevalTower_aeval_scaled V (w ++ [x]) F = aevalTower_aeval_scaled V w (coordWeight V x F) := List.foldr_append
theorem derivAlong_congr (h : F =ᶠ[𝓝 p] G) : coordWeight V x F =ᶠ[𝓝 p] coordWeight V x G := (h.fderiv (𝕜 := ℂ)).mono fun q e => congrArg (· (V x q)) e
theorem iterDeriv_congr (h : F =ᶠ[𝓝 p] G) (w : List ι) : aevalTower_aeval_scaled V w F =ᶠ[𝓝 p] aevalTower_aeval_scaled V w G := by
  induction w with
  | nil => exact h
  | cons x w ih => exact derivAlong_congr ih
theorem derivAlong_const (a : ℂ) : coordWeight V x (fun _ => a) = 0 := funext fun q => by simp [coordWeight]
theorem eventually_differentiableAt_pair (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ F q ∧ DifferentiableAt ℂ G q :=
  (h.eventually_analyticAt.and k.eventually_analyticAt).mono fun _ a => ⟨a.1.differentiableAt, a.2.differentiableAt⟩
theorem coordWeight_add (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) : coordWeight V x (F + G) =ᶠ[𝓝 p] coordWeight V x F + coordWeight V x G :=
  (eventually_differentiableAt_pair h k).mono fun q a => congrArg (· (V x q)) (fderiv_add a.1 a.2)
theorem derivAlong_neg : coordWeight V x (-F) = -coordWeight V x F := funext fun q => congrArg (· (V x q)) (fderiv_neg (𝕜 := ℂ) (f := F) (x := q))
theorem coordWeight_mul (h : AnalyticAt ℂ F p) (k : AnalyticAt ℂ G p) : coordWeight V x (F * G) =ᶠ[𝓝 p] F * coordWeight V x G + G * coordWeight V x F :=
  (eventually_differentiableAt_pair h k).mono fun q a => congrArg (· (V x q)) (fderiv_mul a.1 a.2)
theorem derivAlong_inv (h : AnalyticAt ℂ F p) (n : F p ≠ 0) : coordWeight V x F⁻¹ =ᶠ[𝓝 p] -(F⁻¹ * F⁻¹ * coordWeight V x F) := by
  have e := h.continuousAt.eventually_ne n
  have o : F * F⁻¹ =ᶠ[𝓝 p] fun _ => 1 := e.mono fun q a => mul_inv_cancel₀ a
  filter_upwards [e, (coordWeight_mul (V := V) (x := x) h (h.inv n)).symm.trans (derivAlong_congr o)] with q a b
  rw [derivAlong_const] at b
  have b : F q * coordWeight V x F⁻¹ q + (F q)⁻¹ * coordWeight V x F q = 0 := b
  show _ = -((F q)⁻¹ * (F q)⁻¹ * coordWeight V x F q)
  linear_combination (F q)⁻¹ * b - coordWeight V x F⁻¹ q * mul_inv_cancel₀ a
theorem IsGaloisJetCorrespondence.val (h : IsGaloisJetCorrespondence V σ τ p p' F F') : σ (F p) = F' p' := h.2.2 []
theorem IsGaloisJetCorrespondence.congr (h : IsGaloisJetCorrespondence V σ τ p p' F F') (a : F =ᶠ[𝓝 p] G) (b : F' =ᶠ[𝓝 p'] G') : IsGaloisJetCorrespondence V σ τ p p' G G' :=
  ⟨h.1.congr a, h.2.1.congr b, fun w => by rw [← (iterDeriv_congr a w).eq_of_nhds, ← (iterDeriv_congr b _).eq_of_nhds, h.2.2]⟩

variable [FiniteDimensional ℂ E] (hAnalytic2 : ∀ x p, AnalyticAt ℂ (V x) p)
include hAnalytic2
theorem derivAlong_analyticAt (h : AnalyticAt ℂ F p) : AnalyticAt ℂ (coordWeight V x F) p :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ h.fderiv (hAnalytic2 x p)
theorem iterDeriv_analyticAt (h : AnalyticAt ℂ F p) (w : List ι) : AnalyticAt ℂ (aevalTower_aeval_scaled V w F) p := by
  induction w with
  | nil => exact h
  | cons x w ih => exact derivAlong_analyticAt hAnalytic2 ih
theorem IsGaloisJetCorrespondence.coordWeight (h : IsGaloisJetCorrespondence V σ τ p p' F F') (x : ι) : IsGaloisJetCorrespondence V σ τ p p' (coordWeight V x F) (coordWeight V (τ x) F') :=
  ⟨derivAlong_analyticAt hAnalytic2 h.1, derivAlong_analyticAt hAnalytic2 h.2.1, fun w => by rw [← iterDeriv_append2, ← iterDeriv_append2, h.2.2, List.map_append]; rfl⟩
omit hAnalytic2 in
theorem jetCorrespondence_closure (T : Set ((E → ℂ) × (E → ℂ))) (h : ∀ a ∈ T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧
    ∀ x, ∃ b ∈ Subring.closure T, coordWeight V x a.1 =ᶠ[𝓝 p] b.1 ∧ coordWeight V (τ x) a.2 =ᶠ[𝓝 p'] b.2) :
    ∀ a ∈ Subring.closure T, IsGaloisJetCorrespondence V σ τ p p' a.1 a.2 := by
  have k : ∀ a ∈ Subring.closure T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧
      ∀ x, ∃ b ∈ Subring.closure T, coordWeight V x a.1 =ᶠ[𝓝 p] b.1 ∧ coordWeight V (τ x) a.2 =ᶠ[𝓝 p'] b.2 := fun a ha => by
    induction ha using Subring.closure_induction with
    | mem a ha => exact h a ha
    | zero => exact ⟨analyticAt_const, analyticAt_const, map_zero σ, fun x =>
        ⟨0, zero_mem _, .of_eq (derivAlong_const 0), .of_eq (derivAlong_const 0)⟩⟩
    | one => exact ⟨analyticAt_const, analyticAt_const, map_one σ, fun x =>
        ⟨0, zero_mem _, .of_eq (derivAlong_const 1), .of_eq (derivAlong_const 1)⟩⟩
    | add a b _ _ u v =>
      refine ⟨u.1.add v.1, u.2.1.add v.2.1, (map_add σ _ _).trans (congrArg₂ _ u.2.2.1 v.2.2.1), fun x => ?_⟩
      obtain ⟨c, c0, c1, c2⟩ := u.2.2.2 x
      obtain ⟨d, d0, d1, d2⟩ := v.2.2.2 x
      exact ⟨c + d, add_mem c0 d0, (coordWeight_add u.1 v.1).trans (c1.add d1), (coordWeight_add u.2.1 v.2.1).trans (c2.add d2)⟩
    | neg a _ u =>
      refine ⟨u.1.neg, u.2.1.neg, (map_neg σ _).trans (congrArg _ u.2.2.1), fun x => ?_⟩
      obtain ⟨c, c0, c1, c2⟩ := u.2.2.2 x
      exact ⟨-c, neg_mem c0, (EventuallyEq.of_eq derivAlong_neg).trans c1.neg, (EventuallyEq.of_eq derivAlong_neg).trans c2.neg⟩
    | mul a b a0 exists_injective_family_of_distinct_fibers u v =>
      refine ⟨u.1.mul v.1, u.2.1.mul v.2.1, (map_mul σ _ _).trans (congrArg₂ _ u.2.2.1 v.2.2.1), fun x => ?_⟩
      obtain ⟨c, c0, c1, c2⟩ := u.2.2.2 x
      obtain ⟨d, d0, d1, d2⟩ := v.2.2.2 x
      exact ⟨a * d + b * c, add_mem (mul_mem a0 d0) (mul_mem exists_injective_family_of_distinct_fibers c0),
        (coordWeight_mul u.1 v.1).trans ((EventuallyEq.rfl.mul d1).add (EventuallyEq.rfl.mul c1)),
        (coordWeight_mul u.2.1 v.2.1).trans ((EventuallyEq.rfl.mul d2).add (EventuallyEq.rfl.mul c2))⟩
  refine fun a ha => ⟨(k a ha).1, (k a ha).2.1, fun w => ?_⟩
  have : ∃ b ∈ Subring.closure T, aevalTower_aeval_scaled V w a.1 =ᶠ[𝓝 p] b.1 ∧ aevalTower_aeval_scaled V (w.map τ) a.2 =ᶠ[𝓝 p'] b.2 := by
    induction w with
    | nil => exact ⟨a, ha, .rfl, .rfl⟩
    | cons x w ih =>
      obtain ⟨b, exists_injective_family_of_distinct_fibers, b1, b2⟩ := ih
      obtain ⟨c, c0, c1, c2⟩ := (k b exists_injective_family_of_distinct_fibers).2.2.2 x
      exact ⟨c, c0, (derivAlong_congr b1).trans c1, (derivAlong_congr b2).trans c2⟩
  obtain ⟨b, exists_injective_family_of_distinct_fibers, b1, b2⟩ := this
  rw [b1.eq_of_nhds, b2.eq_of_nhds, (k b exists_injective_family_of_distinct_fibers).2.2.1]
theorem adjoin_eq_ev (a : (E → ℂ) × (E → ℂ)) (h1 : AnalyticAt ℂ a.1 p) (h2 : AnalyticAt ℂ a.2 p') (h3 : σ (a.1 p) = a.2 p')
    (h : ∀ x, ∃ b ∈ Subring.closure (insert a {a | IsGaloisJetCorrespondence V σ τ p p' a.1 a.2}),
      coordWeight V x a.1 =ᶠ[𝓝 p] b.1 ∧ coordWeight V (τ x) a.2 =ᶠ[𝓝 p'] b.2) :
    ∀ b ∈ Subring.closure (insert a {a | IsGaloisJetCorrespondence V σ τ p p' a.1 a.2}), IsGaloisJetCorrespondence V σ τ p p' b.1 b.2 :=
  jetCorrespondence_closure _ (by
    rintro b (rfl | hb)
    · exact ⟨h1, h2, h3, h⟩
    · exact ⟨hb.1, hb.2.1, IsGaloisJetCorrespondence.val hb, fun x => ⟨(_, _), Subring.subset_closure (Or.inr (IsGaloisJetCorrespondence.coordWeight hAnalytic2 hb x)), .rfl, .rfl⟩⟩)
theorem const (a : ℂ) : ∀ b ∈ Subring.closure (insert ((fun _ => a : E → ℂ), (fun _ => σ a : E → ℂ))
    {a | IsGaloisJetCorrespondence V σ τ p p' a.1 a.2}), IsGaloisJetCorrespondence V σ τ p p' b.1 b.2 :=
  adjoin_eq_ev hAnalytic2 _ analyticAt_const analyticAt_const rfl fun _ => ⟨0, zero_mem _, .of_eq (derivAlong_const _), .of_eq (derivAlong_const _)⟩
theorem IsGaloisJetCorrespondence.inv2 (h : IsGaloisJetCorrespondence V σ τ p p' F F') (n : F p ≠ 0) : IsGaloisJetCorrespondence V σ τ p p' F⁻¹ F'⁻¹ :=
  have n' : F' p' ≠ 0 := IsGaloisJetCorrespondence.val h ▸ (map_ne_zero σ).2 n
  have m := Subring.subset_closure (Set.mem_insert (F⁻¹, F'⁻¹) {a : (E → ℂ) × (E → ℂ) | IsGaloisJetCorrespondence V σ τ p p' a.1 a.2})
  adjoin_eq_ev hAnalytic2 (F⁻¹, F'⁻¹) (h.1.inv n) (h.2.1.inv n') ((map_inv₀ σ _).trans (congrArg _ (IsGaloisJetCorrespondence.val h))) (fun x =>
    ⟨-((F⁻¹, F'⁻¹) * (F⁻¹, F'⁻¹) * (_, _)), neg_mem (mul_mem (mul_mem m m) (Subring.subset_closure (Or.inr (IsGaloisJetCorrespondence.coordWeight hAnalytic2 h x)))),
      derivAlong_inv h.1 n, derivAlong_inv h.2.1 n'⟩) _ m

omit hAnalytic2 in
theorem joinedRays (h : AnalyticAt ℂ F p) (z : ∀ w : List E, aevalTower_aeval_scaled (fun v _ => v) w F p = 0) : F =ᶠ[𝓝 p] 0 := by
  obtain ⟨r, hrPos, hr⟩ := Metric.eventually_nhds_iff_ball.1 h.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds p hrPos] with q hq
  have l : ∀ t : ℂ, HasDerivAt (fun t : ℂ => p + t • (q - p)) (q - p) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
  have hLineTendsto : Tendsto (fun t : ℂ => p + t • (q - p)) (𝓝 0) (𝓝 p) := by simpa using (l 0).continuousAt.tendsto
  have a : AnalyticOnNhd ℂ (fun t : ℂ => F (p + t • (q - p))) (Metric.closedBall 0 1) := fun t ht =>
    (hr _ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.1 ht)).trans_lt
        (mem_ball_iff_norm.1 hq))).comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  have it : ∀ k, iteratedDeriv k (fun t : ℂ => F (p + t • (q - p))) =ᶠ[𝓝 0]
      fun t => aevalTower_aeval_scaled (fun v _ => v) (List.replicate k (q - p)) F (p + t • (q - p)) := fun k => by
    induction k with
    | zero => exact .rfl
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv.trans ((hLineTendsto.eventually (iterDeriv_analyticAt (fun _ _ => analyticAt_const) h _).eventually_analyticAt).mono
        fun t ht => (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (l t)).deriv)
  have a0 := a 0 (Metric.mem_closedBall_self zero_le_one)
  have := a.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected
    (Metric.mem_closedBall_self zero_le_one) (analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun m =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero a0).2 fun k _ => by
        rw [(it k).eq_of_nhds, zero_smul, add_zero, z])) (mem_closedBall_zero_iff.2 norm_one.le)
  simpa using this
theorem eventually_zero_of_derivs_vanish (s : Function.Surjective fun x => V x p) (h : AnalyticAt ℂ F p) (z : ∀ w, aevalTower_aeval_scaled V w F p = 0) : F =ᶠ[𝓝 p] 0 := by
  have := FiniteDimensional.complete ℂ E
  let b := Module.finBasis ℂ E
  choose X hX using fun i => s (b i)
  let M : E → E →L[ℂ] E := fun q => ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (V (X i) q)
  have hMApply : ∀ q v, M q v = ∑ i, b.repr v i • V (X i) q := fun q v => by simp [M]
  have hMp : M p = 1 := ContinuousLinearMap.ext fun v => by
    rw [hMApply]
    exact (Finset.sum_congr rfl fun i _ => congrArg _ (hX i)).trans (b.sum_repr v)
  have hMAnalytic : AnalyticAt ℂ M p := Finset.analyticAt_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℂ E E (LinearMap.toContinuousLinearMap (b.coord i))).analyticAt _).comp (hAnalytic2 _ p)
  have Mi : AnalyticAt ℂ (fun q => Ring.inverse (M q)) p := (analyticAt_inverse (1 : (E →L[ℂ] E)ˣ)).comp_of_eq hMAnalytic hMp
  have hMUnit : ∀ᶠ q in 𝓝 p, IsUnit (M q) := hMAnalytic.continuousAt.eventually (Units.isOpen.mem_nhds (hMp ▸ isUnit_one))
  have m := fun (u : E → ℂ) w (a : AnalyticAt ℂ u p) => Subring.subset_closure (s := {a : (E → ℂ) × (E → ℂ) |
    a.1 = 0 ∧ ∃ u w, AnalyticAt ℂ u p ∧ a.2 = u * aevalTower_aeval_scaled V w F}) (a := (0, u * aevalTower_aeval_scaled V w F)) ⟨rfl, u, w, a, rfl⟩
  have k := jetCorrespondence_closure (V := fun (v : E) (_ : E) => v) (σ := .refl ℂ) (τ := id) (p := p) (p' := p) _ (by
    rintro ⟨_, _⟩ ⟨rfl, u, w, a, rfl⟩
    have j := iterDeriv_analyticAt hAnalytic2 h w
    refine ⟨analyticAt_const, a.mul j, ((congrArg (u p * ·) (z w)).trans (mul_zero _)).symm, fun v => ⟨_, add_mem
      (sum_mem fun i (_ : i ∈ Finset.univ) => m (u * fun q => b.repr (Ring.inverse (M q) v) i) (X i :: w) (a.mul
        ((((LinearMap.toContinuousLinearMap (b.coord i)).comp (ContinuousLinearMap.apply ℂ E v)).analyticAt _).comp Mi)))
      (m _ w (derivAlong_analyticAt (V := fun (v : E) (_ : E) => v) (x := v) (fun _ _ => analyticAt_const) a)),
      .of_eq ((derivAlong_const 0).trans (by simp [Prod.fst_sum])), (coordWeight_mul a j).trans (hMUnit.mono fun q hq => ?_)⟩⟩
    have e : v = ∑ i, b.repr (Ring.inverse (M q) v) i • V (X i) q :=
      (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hq) v).symm.trans (hMApply q _)
    have e' := congrArg (fderiv ℂ (aevalTower_aeval_scaled V w F) q) e
    simp only [map_sum, map_smul, smul_eq_mul] at e'
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, iterDeriv_cons2, coordWeight, id, e',
      Finset.mul_sum, mul_assoc, mul_comm (aevalTower_aeval_scaled V w F q)]) _ (m 1 [] analyticAt_const)
  refine joinedRays h fun w => ?_
  have e := k.2.2 w
  rw [List.map_id, show (1 : E → ℂ) * aevalTower_aeval_scaled V [] F = F from one_mul F] at e
  rw [← e]
  have : aevalTower_aeval_scaled (fun (v : E) (_ : E) => v) w 0 = 0 := by
    clear e
    induction w with
    | nil => rfl
    | cons x w ih => rw [iterDeriv_cons2, ih]; exact derivAlong_const 0
  exact congrFun this p
theorem IsGaloisJetCorrespondence.eventually_zero_of_transfer (h : IsGaloisJetCorrespondence V σ τ p p' F F') (s : Function.Surjective fun x => V (τ x) p') (z : F =ᶠ[𝓝 p] 0) : F' =ᶠ[𝓝 p'] 0 :=
  eventually_zero_of_derivs_vanish (V := fun x => V (τ x)) (fun _ => hAnalytic2 _) s h.2.1 fun w => by
    have : aevalTower_aeval_scaled V w 0 = 0 := by
      induction w with
      | nil => rfl
      | cons x w ih => rw [iterDeriv_cons2, ih]; exact derivAlong_const 0
    have e := h.2.2 w
    rw [(iterDeriv_congr z w).eq_of_nhds, this] at e
    exact (congrFun (List.foldr_map (f := τ) (g := scaleFactor5.coordWeight V) (l := w) (init := F')) p').symm.trans (e.symm.trans (map_zero σ))
theorem pull {Φ : E → E} (a : AnalyticAt ℂ Φ p) (e : Φ p = p') (h : ∀ x, ∀ᶠ q in 𝓝 p, fderiv ℂ Φ q (V x q) = V (τ x) (Φ q))
    (f : AnalyticAt ℂ F p') : IsGaloisJetCorrespondence V (.refl ℂ) τ p p' (F ∘ Φ) F :=
  jetCorrespondence_closure {a | AnalyticAt ℂ a.2 p' ∧ a.1 = a.2 ∘ Φ} (by
    rintro ⟨H, G⟩ ⟨g, r⟩
    obtain rfl : H = G ∘ Φ := r
    refine ⟨g.comp_of_eq a e, g, congrArg G e, fun x => ⟨(_, _), Subring.subset_closure ⟨derivAlong_analyticAt hAnalytic2 g, rfl⟩, ?_, .rfl⟩⟩
    filter_upwards [h x, a.eventually_analyticAt, (e ▸ a.continuousAt.tendsto).eventually g.eventually_analyticAt] with q u v w
    exact (DFunLike.congr_fun (fderiv_comp q w.differentiableAt v.differentiableAt) _).trans (congrArg (fderiv ℂ G (Φ q)) u))
    (F ∘ Φ, F) (Subring.subset_closure ⟨f, rfl⟩)

omit hAnalytic2 in
theorem jet_correspondence_ring_laws : JetCorrespondenceRingLaws := fun _ _ _ _ _ _ hAnalytic2 _ _ _ _ =>
  ⟨⟨_, fun a => ⟨const hAnalytic2 0 a, fun h => Subring.subset_closure (Or.inr h)⟩⟩,
    fun a => const hAnalytic2 a _ (Subring.subset_closure (Or.inl rfl)),
    fun _ _ h => ⟨IsGaloisJetCorrespondence.coordWeight hAnalytic2 h, IsGaloisJetCorrespondence.inv2 hAnalytic2 h, fun _ _ => IsGaloisJetCorrespondence.congr h, IsGaloisJetCorrespondence.eventually_zero_of_transfer hAnalytic2 h⟩,
    fun T h a ha => jetCorrespondence_closure T h a (Subring.subset_closure ha), fun _ a e h _ => pull hAnalytic2 a e h⟩

end PureShimura2.scaleFactor5.JetCorrespondenceAlgebra
