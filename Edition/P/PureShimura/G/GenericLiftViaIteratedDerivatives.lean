/- Reading edition
Combines graph size bounds for iterated derivatives, basis change identities and
holomorphy of coordinate compositions to establish the bounded generic lift property for
automorphic functions.
-/

import P.PureShimura.I.IteratedDerivativeRealization
import P.PureShimura.P.ProjectorLiftDeterminantCocycle
import P.PureShimura.A.AnalyticMatricesAndEigenprojections

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.LocalLiftData
open Matrix Filter Topology Metric
open PureShimura2.N.ComplexStructureProjections (minusProj_idempotent ResidueVector)
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain)
variable {D : Datum2} (K : LocalAlgebraicChart D) {y : Vec2 D.n ℝ} {f : ComplexFunction2 D} {k : ℕ}

abbrev adGraphBound (y : Vec2 D.n ℝ) (k : ℕ) := hasGraphSizeBound (fun x z : ℂ × Vec2 D.n ℂ => (0, ad D.L ℂ x.2 *ᵥ z.2))
  {x | D.pm y *ᵥ x.2 = 0 ∧ x.1 = (D.bracket2 y * ad D.L ℂ x.2).trace} (1, 0) k
abbrev basisDirection (l : Fin D.n) : ℂ × Vec2 D.n ℂ := (0, Pi.single l 1)
abbrev transformedBasisDirection (i : Fin K.N) : ℂ × Vec2 D.n ℂ := (0, K.B *ᵥ Pi.single i 1)
theorem hat_derivs_satisfy_adGraphBound (valuation_criterion_of_bound : valuationModelCriterion) (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) (h : isChartAnalyticAt D f y) :
    adGraphBound y k fun w => aevalTower_aeval_scaled K.V w (K.hat k f) (s, K.cd y) := by
  obtain ⟨hAnalytic2, li, cm, -, r⟩ := valuation_criterion_of_bound D K
  obtain ⟨i, e⟩ := (r y hy).2 s
  have v := fun x => hAnalytic2 x (s, K.cd y)
  have a := analyticAt_iteratedDeriv2 v (((e k f).1 s0).1 h)
  have c : ∀ x w F, aevalTower_aeval_scaled K.V (x :: w) F = coordWeight K.V x (aevalTower_aeval_scaled K.V w F) := fun _ _ _ => rfl
  refine ⟨fun u w => ⟨fun x z => ?_, fun t x => ?_⟩, fun u x z w => ?_, fun x m w => ?_, fun w => ?_⟩
  · simp only [iterDeriv_append]
    refine Eq.trans (congrArg (aevalTower_aeval_scaled K.V u · _) (funext fun q => ?_)) (iterDeriv_add_eventuallyEq v (a (x :: w)) (a (z :: w)) u).eq_of_nhds
    rw [c, coordWeight, (li q).1.map_add, map_add]; rfl
  · simp only [iterDeriv_append]
    refine Eq.trans (congrArg (aevalTower_aeval_scaled K.V u · _) (funext fun q => ?_)) (congrFun (iterated_smul t u) _)
    rw [c, coordWeight, (li q).1.map_smul, map_smul]; rfl
  · simp only [iterDeriv_append]
    exact sub_eq_iff_eq_add'.2 (eq_add_neg_of_add_eq ((iterDeriv_add_eventuallyEq v (a _) (a _) u).symm.trans (iterated_congr
      ((a w).eventually_analyticAt.mono fun q b => add_eq_of_eq_add_neg (sub_eq_iff_eq_add'.1 (cm x z q _ b))) u)).eq_of_nhds)
  · beta_reduce
    rw [c, coordWeight, show x = (x.1, 0) + (0, x.2) by simp, (li _).1.map_add, i _ m.1, ← (li _).1.map_add, m.2, Prod.mk_add_mk,
      add_neg_cancel, add_zero, Prod.mk_zero_zero, (li _).1.map_zero, map_zero]
  · rw [iterDeriv_append]
    refine (iterated_congr ((e k f).2 h _) w).eq_of_nhds.trans
      (Eq.trans (congrArg (aevalTower_aeval_scaled K.V w · _) (funext fun q => ?_)) (congrFun (iterated_smul (k : ℂ) w) _))
    simp only [LocalAlgebraicChart.hat, LocalAlgebraicChart.directionalDerivative11, coordWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.mk_zero_zero, (li _).1.map_zero, map_zero]
    ring
theorem map_mulVec_comp2 (σ : ℂ ≃+* ℂ) (G : SquareMatrix D.n ℂ) (v : Vec2 D.n ℂ) : G.map σ *ᵥ (σ ∘ v) = σ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec (σ : ℂ →+* ℂ) G v j).symm
include K in
theorem adGraphBound_transfer (hBlockEnd : ConjugationDataLaws) (d : HasBoundedDuplicationModel D) {ν} (h : adGraphBound d.y' k ν) : adGraphBound d.y k fun w => d.σ.symm (ν (w.map d.τ)) := by
  refine ⟨fun u w => ⟨fun x z => ?_, fun t x => ?_⟩, fun u x z w => ?_, fun x m w => ?_, fun w => ?_⟩ <;>
    simp only [List.map_append, List.map_cons]
  · rw [show d.τ (x + z) = d.τ x + d.τ z from Prod.ext (map_add d.σ _ _)
      ((congrArg d.h.mulVec (funext fun _ => map_add d.σ _ _)).trans (mulVec_add d.h (d.σ ∘ x.2) (d.σ ∘ z.2))), (h.lin _ _).map_add, map_add]
  · rw [show d.τ (t • x) = d.σ t • d.τ x from Prod.ext (map_mul d.σ _ _)
      ((congrArg d.h.mulVec (funext fun _ => map_mul d.σ _ _)).trans (mulVec_smul d.h (d.σ t) (d.σ ∘ x.2))), (h.lin _ _).map_smul, smul_eq_mul, map_mul, d.σ.symm_apply_apply, smul_eq_mul]
  · rw [← map_sub, h.swapLabel, map_neg]
    simp only [HasBoundedDuplicationModel.τ, map_zero]
    rw [mulVec_mulVec, ← d.ok.2.2.1.2, ← mulVec_mulVec, ← map_mulVec_comp2, show ad D.L ℂ (d.σ ∘ x.2) = (ad D.L ℂ x.2).map d.σ by
      ext i j; simp [ad, Matrix.sum_apply]]
  · obtain ⟨a, b⟩ := (hBlockEnd D K d).2.2.1 x.2
    rw [h.iso (d.τ x) ⟨a.1 m.1, (congrArg _ m.2).trans (b m.1)⟩, map_zero]
  · rw [show d.τ (1, 0) = (1, 0) from Prod.ext (map_one d.σ)
      ((congrArg d.h.mulVec (funext fun _ => map_zero d.σ)).trans (mulVec_zero _)), List.map_nil, h.snocMul, map_mul, map_natCast]
theorem sum_smul_unitB (v : Fin K.N → ℂ) : ∑ i, v i • transformedBasisDirection K i = (0, K.B *ᵥ v) := by
  conv_rhs => rw [pi_eq_sum_univ' v, mulVec_sum]
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_zero, Finset.sum_const_zero, mulVec_smul, and_self]
theorem height_bound_of_growth_and_placement (ch : N.BoundedFrobeniusPrime) (hy : y ∈ D.X) (x : ℂ × Vec2 D.n ℂ) : x ∈ Submodule.span ℂ (insert (1, 0)
    ({x | D.pm y *ᵥ x.2 = 0 ∧ x.1 = (D.bracket2 y * ad D.L ℂ x.2).trace} ∪ Set.range (transformedBasisDirection K))) := by
  have d := (((ch D).1 _ base_point_mem_domain).2 y hy).2.2.1
  have q : D.pm y * D.pm y = D.pm y := minusProj_idempotent (ResidueVector hy)
  obtain ⟨η, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) x.2
  obtain ⟨z, hz⟩ : ∃ z, z = x.2 - K.B *ᵥ K.A *ᵥ η := ⟨_, rfl⟩
  rw [show x = (x.1 - (D.bracket2 y * ad D.L ℂ z).trace) • (1, 0) + (((D.bracket2 y * ad D.L ℂ z).trace, z) + ∑ i, (K.A *ᵥ η) i • transformedBasisDirection K i) by
    rw [sum_smul_unitB]; simp [hz]]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl))) (add_mem (Submodule.subset_span
    (.inr (.inl ⟨?_, rfl⟩))) (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (.inr (.inr ⟨i, rfl⟩)))))
  rw [hz, ← e, mulVec_mulVec, K.exists_fourth_roots.2, ← sub_mulVec, mulVec_mulVec, mul_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_sub _ 1 (D.pm y), q,
    mul_one, sub_self, zero_mul, add_zero, sub_self, zero_mulVec]
variable (k f y) in
def derivativeSlotSum (h : SquareMatrix D.n ℂ) (σ : ℂ ≃+* ℂ) (w : List (Fin K.N)) : ℂ :=
  slotDegree (fun l i => (h⁻¹ * K.B) l i) w fun u => σ (aevalTower_aeval_scaled K.V (u.map basisDirection) (K.hat k f) (1, K.cd y))
theorem slice (valuation_criterion_of_bound : valuationModelCriterion) {F : ℂ × (Fin K.N → ℂ) → ℂ} {s v} (a : AnalyticAt ℂ F (s, v)) (w : List (Fin K.N)) :
    aevalTower_aeval_scaled singleDirections w (fun v => F (s, v)) v = aevalTower_aeval_scaled K.V (w.map (transformedBasisDirection K)) F (s, v) := (pull (W := singleDirections) (β := transformedBasisDirection K)
  (fun x => (valuation_criterion_of_bound D K).1 x _) rfl _ (hasFDerivAt_prodMk_right s) (fun _ _ => (((valuation_criterion_of_bound D K).2.1 _).2 _).symm) a w).eq_of_nhds
theorem unitB_eq_sum_conj_basis {h : SquareMatrix D.n ℂ} (u : IsUnit h.det) (i : Fin K.N) :
    transformedBasisDirection K i = ∑ l, (h⁻¹ * K.B) l i • ((0, h *ᵥ Pi.single l 1) : ℂ × Vec2 D.n ℂ) := by
  refine Prod.ext (by simp [Prod.fst_sum]) (funext fun j => ?_)
  have := congrFun (congrFun (mul_nonsing_inv_cancel_left h K.B u) j) i
  simpa [Prod.snd_sum, mul_apply (M := h), mul_comm] using this.symm
theorem change_support_weight_bound (ch : N.BoundedFrobeniusPrime) (valuation_criterion_of_bound : valuationModelCriterion) (hBlockEnd : ConjugationDataLaws) (c : HasBoundedDuplicationModel D) (h : isChartAnalyticAt D f c.y) :
    (∀ l l', l.Perm l' → derivativeSlotSum K c.y f k c.h c.σ l = derivativeSlotSum K c.y f k c.h c.σ l') ∧ ∀ f', isChartAnalyticAt D f' c.y' →
      (∀ w, aevalTower_aeval_scaled K.V (w.map (transformedBasisDirection K)) (K.hat k f') (c.s, K.cd c.y') = derivativeSlotSum K c.y f k c.h c.σ w) → K.J c k f f' := by
  obtain ⟨d, d1, d2, d3, hDProp, -⟩ := (hBlockEnd D K c).2.2.2.2.2.2.1
  have i : ∀ w : List (ℂ × Vec2 D.n ℂ), (w.map c.τ).map d.τ = w := fun w => List.map_map.trans (List.map_id'' (fun x => by
    simp only [Function.comp_apply, HasBoundedDuplicationModel.τ, d1, hDProp]
    rw [map_mulVec_comp2, mulVec_mulVec, nonsing_inv_mul _ c.ok.2.2.1.1, one_mulVec]
    exact Prod.ext (c.σ.symm_apply_apply _) (funext fun _ => c.σ.symm_apply_apply _)) w)
  have F := adGraphBound_transfer K hBlockEnd d (d3 ▸ hat_derivs_satisfy_adGraphBound (k := k) K valuation_criterion_of_bound c.ok.1 one_ne_zero h :)
  rw [d1, d2, d3, RingEquiv.symm_symm] at F
  have e := fun w => (multilinear_map_expand (a := c.τ ∘ basisDirection) (fun i => (unitB_eq_sum_conj_basis K c.ok.2.2.1.1 i).trans (Finset.sum_congr rfl fun l _ => by
    simp only [Function.comp_apply, HasBoundedDuplicationModel.τ, map_zero]
    congr 3; ext j; simp [Pi.single_apply, apply_ite c.σ])) w F.lin).trans
      (show _ = derivativeSlotSum K c.y f k c.h c.σ w by simp only [← List.map_map, i]; rfl)
  have b : ∀ v, D.pm D.y₀ *ᵥ K.B *ᵥ v = K.B *ᵥ v := fun v => by rw [mulVec_mulVec, K.op.2.2.2.2]
  have o := fun y m s f n => (((((valuation_criterion_of_bound D K).2.2.2.2 y m).2 s).2 k f).1 n).1
  refine ⟨fun l l' p => (e l).symm.trans ((F.sym (fun i j => Prod.ext rfl ?_) p).trans (e l')), fun f' h' z =>
    ⟨o _ c.ok.1 _ _ one_ne_zero h, o _ c.ok.2.1 _ _ c.ok.2.2.2.1 h', fun w => ?_⟩⟩
  · exact ((congrArg _ (b _).symm).trans (mulVec_mulVec _ _ _)).trans
      ((congrArg (· *ᵥ _) (N.ComplexStructureProjections.ad_mul_minusProj_eq_zero (ResidueVector base_point_mem_domain) (b _))).trans (zero_mulVec _))
  · have := F.ext (hat_derivs_satisfy_adGraphBound K valuation_criterion_of_bound c.ok.2.1 c.ok.2.2.2.1 h') (height_bound_of_growth_and_placement K ch c.ok.2.1) (fun w => (e w).trans (z w).symm) (w.map c.τ)
    rwa [i] at this
theorem differentiable_comp_coords (hy : y ∈ D.X) {S : (Fin K.N → ℂ) → ℂ} (a : AnalyticAt ℂ S (K.cd y)) : isChartAnalyticAt D (fun x => S (K.cd x)) y :=
  have e : ∀ x ∈ D.X, K.A *ᵥ D.co D.y₀ x = K.cd x := fun x m => by
    rw [← (K.bij.2 x m).2.2, mulVec_mulVec, K.exists_fourth_roots.1, one_mulVec]
  ⟨_, a.comp_of_eq ((LinearMap.toContinuousLinearMap K.A.mulVecLin).analyticAt _) (e y hy),
    eventually_mem_nhdsWithin.mono fun x m => congrArg S (e x m).symm⟩
theorem lift_rel_of_analytic_coordinate_fn (ch : N.BoundedFrobeniusPrime) (valuation_criterion_of_bound : valuationModelCriterion) (hBlockEnd : ConjugationDataLaws) (c : HasBoundedDuplicationModel D) (h : isChartAnalyticAt D f c.y) {S : (Fin K.N → ℂ) → ℂ}
    (a : AnalyticAt ℂ S (K.cd c.y')) (z : (∀ l l', l.Perm l' → derivativeSlotSum K c.y f k c.h c.σ l = derivativeSlotSum K c.y f k c.h c.σ l') →
      ∀ w, aevalTower_aeval_scaled singleDirections w S (K.cd c.y') = derivativeSlotSum K c.y f k c.h c.σ w) : K.J c k f fun x => (c.s ^ k)⁻¹ * S (K.cd x) := by
  obtain ⟨hSupportBound, hWeightLe⟩ := change_support_weight_bound (k := k) K ch valuation_criterion_of_bound hBlockEnd c h
  have h' := differentiable_comp_coords K c.ok.2.1 (S := fun v => (c.s ^ k)⁻¹ * S v) (analyticAt_const.mul a)
  refine hWeightLe _ h' fun w => ?_
  rw [← slice K valuation_criterion_of_bound ((((((valuation_criterion_of_bound D K).2.2.2.2 _ c.ok.2.1).2 _).2 k _).1 c.ok.2.2.2.1).1 h'), ← z hSupportBound]
  refine (iterated_congr (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ c.ok.2.1).1) fun v m => ?_) w).eq_of_nhds
  change c.s ^ k * (_ * S (K.cd (K.pt v))) = S v
  rw [(K.bij.1 v m).2, mul_inv_cancel_left₀ (pow_ne_zero _ c.ok.2.2.2.1)]

theorem bounded_generic_lift_holds (ch : N.BoundedFrobeniusPrime) (basisExists2 : AlgebraicDerivativeBounds) (valuation_criterion_of_bound : valuationModelCriterion) (hBlockEnd : ConjugationDataLaws) : BoundedGenericLift2 := by
  intro D K k f y hy pf
  classical
  have h : isChartAnalyticAt D f y := (((((valuation_criterion_of_bound D K).2.2.2.2 y hy).2 1).2 k f).1 one_ne_zero).2
    (let ⟨_, _, i, e, a⟩ := pf; (a i).1.congr e.symm)
  obtain ⟨b, hMetricBound, hInvScaleBound⟩ := basisExists2 _ _ K.V (valuation_criterion_of_bound D K).1 _ _ pf (Finset.univ.image basisDirection)
  have m : ∀ u : List (Fin D.n), ∀ x ∈ u.map basisDirection, x ∈ Finset.univ.image basisDirection := fun u =>
    List.forall_mem_map.2 fun l _ => Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have hLocalBound : ∀ R : ℝ, ∃ C, 0 ≤ C ∧ ∀ g σ, ∑ i, ∑ l, ‖(g⁻¹ * K.B) l i‖ + ∑ z ∈ b, ‖σ z‖ ≤ R → Control C (derivativeSlotSum K y f k g σ) := fun R => by
    obtain ⟨C, hC⟩ := hInvScaleBound R
    refine ⟨(|R| + 1) * |C|, by positivity, fun g σ r w => ?_⟩
    have r1 := fun i => Finset.single_le_sum (f := fun i => ∑ l, ‖(g⁻¹ * K.B) l i‖) (fun _ _ => by positivity) (Finset.mem_univ i)
    have r2 : 0 ≤ ∑ z ∈ b, ‖σ z‖ := by positivity
    refine (norm_slotSum_le (M := |R| + 1) (R := |C| ^ (w.length + 1) * w.length.factorial) (fun i => by linarith [r1 i, le_abs_self R])
      (by positivity) (by positivity) w fun u e => (hC σ (fun z n => ((Finset.single_le_sum (f := fun z => ‖σ z‖)
        (fun _ _ => norm_nonneg _) n).trans (le_add_of_nonneg_left (by positivity))).trans r) _ (m u)).trans ?_).trans ?_
    · rw [List.length_map, e, ← abs_pow]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
    · rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (Nat.le_succ _)) (by positivity)
  have fx : ∀ c : HasBoundedDuplicationModel D, c.y = y → c.y' = y → c.h = 1 → c.s = 1 → (∀ z ∈ b, c.σ z = z) → K.J c k f f := fun c e1 e2 e3 hSOne3 z => by
    refine (change_support_weight_bound K ch valuation_criterion_of_bound hBlockEnd c (e1 ▸ h)).2 f (e2 ▸ h) fun w => ?_
    rw [e1, e2, e3, hSOne3]
    refine (multilinear_map_expand (unitB_eq_sum_conj_basis K (h := 1) (by simp)) w (hat_derivs_satisfy_adGraphBound K valuation_criterion_of_bound hy one_ne_zero h).lin).trans (congrArg _ (funext fun u => ?_))
    simp only [one_mulVec]
    exact (RingHom.eqOn_set_closure (f := (c.σ : ℂ →+* ℂ)) (g := .id ℂ) z (hMetricBound _ (m u))).symm
  refine ⟨?_, ⟨b, fx⟩, fun c e t => ?_⟩
  · rintro c rfl
    obtain ⟨C, C0, hC⟩ := hLocalBound _
    obtain ⟨r, hRPos10, S, s1, -⟩ := exists_analytic_with_prescribed_derivs C0 (K.cd c.y')
    obtain ⟨a, j⟩ := s1 _ (hC c.h c.σ le_rfl)
    exact ⟨_, lift_rel_of_analytic_coordinate_fn K ch valuation_criterion_of_bound hBlockEnd c h (a _ (mem_ball_self hRPos10)) j⟩
  obtain ⟨C, C0, hC⟩ := hLocalBound (∑ i, ∑ l, ‖((1 : SquareMatrix D.n ℂ)⁻¹ * K.B) l i‖ + ∑ z ∈ b, ‖z‖ + 1)
  obtain ⟨r, hRPos10, S, s1, s2⟩ := exists_analytic_with_prescribed_derivs C0 (K.cd y)
  have t1 : ∀ z, Tendsto (fun σ : ℂ ≃+* ℂ => σ z) hProd5 (𝓝 z) := fun z => tendsto_iff_comap.2 (inf_le_right.trans (iInf_le _ z))
  have t2 : ∀ l i, Tendsto (fun σ => ((c σ).h⁻¹ * K.B) l i) hProd5 (𝓝 (((1 : SquareMatrix D.n ℂ)⁻¹ * K.B) l i)) := fun l i =>
    (((continuous_id.matrix_mul continuous_const).matrix_elem l i).tendsto _).comp (((continuousAt_matrix_inv _
      (by rw [det_one]; exact NormedRing.inverse_continuousAt 1)).tendsto).comp t)
  have B := (((tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun l _ => (t2 l i).norm).add
    (tendsto_finset_sum b fun z _ => (t1 z).norm)).eventually_le_const (lt_add_one _)).mono fun σ => hC _ σ
  have B₀ := hC 1 (.refl ℂ) (lt_add_one _).le
  let c₁ : HasBoundedDuplicationModel D := ⟨.refl ℂ, y, y, 1, 1, hy, hy, N.ComplexStructureProjections.one_mem8, one_ne_zero, by
    rw [mul_one, one_mul]; exact EntrywiseAnalyticAt.P.digitCombo_idempotent hy⟩
  have u := (((hBlockEnd D K c₁).2.2.2.1 k f f (fx c₁ rfl rfl rfl rfl fun _ _ => rfl)).2.2.2.1 _).1
    (lift_rel_of_analytic_coordinate_fn K ch valuation_criterion_of_bound hBlockEnd c₁ h ((s1 _ B₀).1 _ (mem_ball_self hRPos10)) (s1 _ B₀).2)
  refine ⟨_, (u.and eventually_mem_nhdsWithin).and ((K.hAnalytic2.2 y hy).tendsto.eventually (ball_mem_nhds _ hRPos10)),
    fun σ => S (derivativeSlotSum K y f k (c σ).h σ) ∘ K.cd, (e.and B).mono fun σ ⟨⟨e1, e2, e3, hSOne3⟩, a⟩ =>
      ⟨?_, fun x n => differentiable_comp_coords K n.1.2 ((s1 _ a).1 _ n.2)⟩, (((s2 _ _ _ _ B B₀ fun w => tendsto_contract t2 w fun u => t1 _).comp
        K.cd).mono fun x n => n.2).congr_right fun x n => (n.1.1.trans (by simp [c₁])).symm⟩
  have := lift_rel_of_analytic_coordinate_fn (k := k) K ch valuation_criterion_of_bound hBlockEnd (c σ) (e2 ▸ h) (S := S (derivativeSlotSum K y f k (c σ).h σ)) (e3 ▸ (s1 _ a).1 _ (mem_ball_self hRPos10))
    (by rw [e1, e2, e3]; exact (s1 _ a).2)
  simpa only [hSOne3, one_pow, inv_one, one_mul, Function.comp_def] using this

end PureShimura2.scaleFactor5.LocalLiftData
