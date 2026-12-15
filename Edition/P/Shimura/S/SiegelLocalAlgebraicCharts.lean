/- Reading edition
Studies the lower projection on period graphs, an algebra of invariant analytic functions,
and shows Siegel theta coordinates give local algebraic charts stable under products.
-/

import P.Shimura.L.LocalChartsFinitenessOfOptimal
import P.Shimura.F.FiniteTypeInvariantAlgebra
import P.Shimura.B.BlockAnalyticity
import P.PureShimura.D.DischargedHypothesesAssembly
import P.MixedShimura.E.ExponentialGrowthBoundsAndAlgebraicRelations

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.G
open Matrix MvPolynomial Filter Topology Metric PureShimura2 MixedShimura3.A
open Function (Injective ne_iff)
open Siegel2 (CoordinateFamily SymplecticIndex periodGraphInclusion)
open Siegel2.AnalyticUniformization (archimedeanSum Point3 sym act5 isAlgebraicOver polyEvalAt hNoPrimeFactor Uniform2 LocalChartModel)
open Siegel2.F (embed2)
open HermitianTransfer.AnalyticFrames (EntrywiseAnalyticAt)
open PureShimura2.G (eval_sumElim_rename_inl eval_rename2)

def lo (G : ℕ) : Matrix (Fin G) (SymplecticIndex G) ℂ := fromCols 0 1
theorem lo_mul_periodGraph {G : ℕ} (T : CoordinateFamily G) : lo G * periodGraphInclusion T = 1 := by simp [lo, periodGraphInclusion, fromCols_mul_fromRows]
theorem lo_mul_periodGraph_mul {G : ℕ} {n : Type} (T : CoordinateFamily G) (A : Matrix (Fin G) n ℂ) : lo G * (periodGraphInclusion T * A) = A := by
  rw [← Matrix.mul_assoc, lo_mul_periodGraph, Matrix.one_mul]

section
variable {G n : ℕ} (U : Uniform2 G (Fin n)) (f : archimedeanSum G → Fin n)
def invariantAlgebra : Subalgebra ℂ (Point3 G → ℂ) where
  carrier := {φ | AnalyticOnNhd ℂ φ U.Ω ∧ (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (act5 γ v) = φ v) ∧ isAlgebraicOver U.Ω (fun v p => U.x v (f p)) φ}
  mul_mem' a b := ⟨a.1.mul b.1, fun γ c v h => congrArg₂ (· * ·) (a.2.1 γ c v h) (b.2.1 γ c v h),
    ((FunctionalTranscendence.theta_translate_norm_bounds2 _ _ _ _).2.2.1 _ _ a.2.2 b.2.2).2⟩
  add_mem' a b := ⟨a.1.add b.1, fun γ c v h => congrArg₂ (· + ·) (a.2.1 γ c v h) (b.2.1 γ c v h),
    ((FunctionalTranscendence.theta_translate_norm_bounds2 _ _ _ _).2.2.1 _ _ a.2.2 b.2.2).1⟩
  algebraMap_mem' c := ⟨analyticOnNhd_const, fun _ _ _ _ => rfl, show isAlgebraicOver _ _ fun _ => c by simpa only [eval_C] using (FunctionalTranscendence.theta_translate_norm_bounds2 _ _ U.Ω _).2.1 (C c)⟩
variable {U f} (cn : IsPreconnected U.Ω) {v₁ : Point3 G} (m1 : v₁ ∈ U.Ω) (ch : ∀ v ∈ U.Ω, Injective (fderiv ℂ (fun y p => U.x y (f p)) v))
include cn m1 ch
theorem exists_point_of_algebraic_vanishing (fl : Siegel2.AlgebraicLocusFromLocalCharts) {κ : Type} [Fintype κ] {ψ : Point3 G → κ → ℂ} {i : Fin n → κ} (e : ∀ v k, ψ v (i k) = U.x v k)
    (h : ∀ k, (ψ · k) ∈ invariantAlgebra U f) (z : κ → ℂ) (r : ∀ p, (∀ v ∈ U.Ω, eval (ψ v) p = 0) → eval z p = 0) : ∃ v ∈ U.Ω, ψ v = z := by
  obtain ⟨P, -, hP⟩ := MixedShimura2.AnalyticUniformization.P.zariski_closure_is_submonoid fl FunctionalTranscendence.analytic_inverse_function FunctionalTranscendence.binary_field_input2 G κ ⟨U.Γ, U.Ω, ψ, U.isOpen, U.boundary_condition_of_approx, fun γ c v m => ⟨(U.exists_stabilize_of_monotone γ c v m).1,
    funext fun k => (h k).2.1 γ c v m⟩, fun v m => .pi fun k => (h k).1 v m, fun v m => ⟨i ∘ f, by simpa only [Function.comp, e] using ch v m⟩,
    fun K c => (U.proper _ (c.image (rhoLinear i).continuous)).imp fun _ a => ⟨a.1, a.2.1, fun v m k => a.2.2 v m ⟨_, k, funext (e v)⟩⟩⟩
    (i ∘ f) cn ⟨v₁, m1, by simpa only [Function.comp, e] using ch _ m1⟩ fun k => by simpa only [Function.comp, e] using (h k).2.2
  exact hP.le fun p m => r p fun v a => hP.ge ⟨v, a, rfl⟩ p m
theorem finitely_generated (fl : Siegel2.AlgebraicLocusFromLocalCharts) (sp : Siegel2.F.LevelThreeSpecialSetSpec) (sep : MixedShimura2.AnalyticUniformization.SeparatedByPoints U) (hx : ∀ k, (U.x · k) ∈ invariantAlgebra U f) : ∃ (k : ℕ) (ψ : Point3 G → Fin k → ℂ),
    (∀ i, (ψ · i) ∈ invariantAlgebra U f) ∧ ∀ φ ∈ invariantAlgebra U f, ∃ p, ∀ v ∈ U.Ω, φ v = eval (ψ v) p := by
  let res : (Point3 G → ℂ) →ₐ[ℂ] U.Ω → ℂ := Pi.algHom ℂ _ fun y => Pi.evalAlgHom ℂ _ y.1
  let R := (invariantAlgebra U f).map res
  let ev : U.Ω → R →ₐ[ℂ] ℂ := fun y => (Pi.evalAlgHom ℂ _ y).comp R.val
  have : Nonempty U.Ω := ⟨⟨_, m1⟩⟩
  have : NoZeroDivisors R := ⟨by
    rintro ⟨_, φ, a, rfl⟩ ⟨_, φ', b, rfl⟩ e
    refine or_iff_not_imp_left.2 fun n => Subtype.ext (funext fun y => ?_)
    obtain ⟨v, n⟩ := ne_iff.1 (mt Subtype.ext n)
    exact b.1.eqOn_zero_of_preconnected_of_eventuallyEq_zero cn v.2 ((((a.1 v v.2).continuousAt.eventually_ne n).and
      (U.isOpen.mem_nhds v.2)).mono fun w u => (mul_eq_zero.1 (congrFun (congrArg Subtype.val e) ⟨w, u.2⟩)).resolve_left u.1) y.2⟩
  have := NoZeroDivisors.to_isDomain R
  obtain ⟨k, F, s⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (finiteType_of_special (ev := ev) (x := fun k => ⟨_, _, hx k, rfl⟩) (by
    rintro ⟨_, φ, a, rfl⟩ z r
    obtain ⟨v, m, rfl⟩ := exists_point_of_algebraic_vanishing cn m1 ch fl (ψ := fun v o => Option.elim o (φ v) (U.x v)) (i := some) (fun _ _ => rfl)
      (fun o => o.rec a hx) z fun p h => r p (Subtype.ext (funext fun y => (comp_aeval_apply _ (ev y) p).trans
        ((congrArg (eval · p) (funext fun o => o.rec rfl fun _ => rfl)).trans (h y y.2))))
    exact ⟨⟨v, m⟩, fun o => o.rec rfl fun _ => rfl⟩) (by
    rintro ⟨_, φ, a, rfl⟩ y y' e
    obtain ⟨γ, c, e⟩ := sep y y.2 y' y'.2 (funext e)
    exact (a.2.1 γ c y y.2).symm.trans (congrArg φ e.symm)) (by
    rintro ⟨_, φ, a, rfl⟩ ρ
    obtain ⟨K, b1, b2, first_index_card_le_two_pow_T⟩ := U.proper _ (isCompact_univ_pi fun _ => isCompact_closedBall 0 ρ)
    refine (b2.exists_bound_of_continuousOn (a.1.mono b1).continuousOn).imp fun b h y u => ?_
    obtain ⟨γ, c, e⟩ := first_index_card_le_two_pow_T y y.2 fun i _ => mem_closedBall_zero_iff.2 (u i)
    exact (congrArg norm (a.2.1 γ c y y.2)).ge.trans (h _ e)) sp)
  choose ψ a b using fun i => (F (X i)).2
  refine ⟨k, fun v i => ψ i v, a, fun φ h => (s ⟨_, φ, h, rfl⟩).imp fun p e v m => (congrArg (ev ⟨v, m⟩) e).symm.trans ?_⟩
  exact AlgHom.congr_fun (algHom_ext (f := (ev ⟨v, m⟩).comp F) (g := aeval fun i => ψ i v) fun i =>
    (congrFun (b i) ⟨v, m⟩).symm.trans (aeval_X (fun i => ψ i v) i).symm) p
theorem exists_coordinate_fields (j : Siegel2.AnalyticUniformization.ActionCocycleIdentities) : ∃ vecField : archimedeanSum G → Point3 G → Point3 G, (∀ v ∈ U.Ω, (∀ z, ∃ r : archimedeanSum G → ℂ, z = ∑ k, r k • vecField k v) ∧
    ∀ k, AnalyticAt ℂ (vecField k) v ∧ fderiv ℂ (fun y p => U.x y (f p)) v (vecField k v) = Pi.single k 1) ∧
    ∀ k, ∀ φ ∈ invariantAlgebra U f, (fun v => fderiv ℂ φ v (vecField k v)) ∈ invariantAlgebra U f := by
  set ξ := fun y p => U.x y (f p)
  have hXiAnalytic : AnalyticOnNhd ℂ ξ U.Ω := fun v m => .pi fun p => analyticAt_pi_iff.1 (U.hAnalytic2 v m) _
  let J := fun v => LinearMap.toMatrix' (fderiv ℂ ξ v).toLinearMap
  have e : ∀ v w, J v *ᵥ w = fderiv ℂ ξ v w := fun v w => LinearMap.toMatrix'_mulVec _ _
  have d : ∀ v ∈ U.Ω, IsUnit (J v).det := fun v m => (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1
    (funext (e v) ▸ ch v m :))
  have a1 : ∀ v ∈ U.Ω, ∀ k, AnalyticAt ℂ (fun v => (J v)⁻¹ *ᵥ Pi.single k 1) v ∧ fderiv ℂ ξ v ((J v)⁻¹ *ᵥ Pi.single k 1) = Pi.single k 1 :=
    fun v m k => ⟨.pi fun p => by
      simp only [mulVec_single_one]
      exact EntrywiseAnalyticAt.inv2 (f := J) (fun k p => analyticAt_pi_iff.1
        (((ContinuousLinearMap.apply ℂ (Point3 G) (Pi.single p 1 : Point3 G)).analyticAt _).comp (hXiAnalytic v m).fderiv) k) (d v m).ne_zero p k,
      by rw [← e, mulVec_mulVec, mul_nonsing_inv _ (d v m), one_mulVec]⟩
  refine ⟨fun k v => (J v)⁻¹ *ᵥ Pi.single k 1, fun v m => ⟨fun z => ⟨J v *ᵥ z, ?_⟩, a1 v m⟩, fun k φ h => ⟨fun v m =>
    ((ContinuousLinearMap.id ℂ (Point3 G →L[ℂ] ℂ)).analyticAt_bilinear _).comp ((h.1 v m).fderiv.prod (a1 v m k).1), fun γ c v m => ?_, ?_⟩⟩
  · simp only [← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ', mulVec_mulVec, nonsing_inv_mul _ (d v m), one_mulVec]
  · have m' := (U.exists_stabilize_of_monotone γ c v m).1
    have i : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Point3 G → E}, AnalyticAt ℂ F (act5 γ v) →
        (∀ y ∈ U.Ω, F (act5 γ y) = F y) → ∀ w, fderiv ℂ F (act5 γ v) (fderiv ℂ (act5 γ) v w) = fderiv ℂ F v w := fun a b w => by
      rw [← EventuallyEq.fderiv_eq (mem_of_superset (U.isOpen.mem_nhds m) b), fderiv_fun_comp v a.differentiableAt
        ((j G v).2 γ (U.boundary_condition_of_approx γ c v m)).1.differentiableAt]
      rfl
    beta_reduce
    rw [← i (h.1 _ m') (h.2.1 γ c), ch _ m' ((i (hXiAnalytic _ m') (fun y u => congrArg (· ∘ f) (U.exists_stabilize_of_monotone γ c y u).2) _).trans
      ((a1 v m k).2.trans (a1 _ m' k).2.symm))]
  · obtain ⟨ψ, b1, b2, first_index_card_le_two_pow_T⟩ := FunctionalTranscendence.analytic_inverse_function _ ξ _ (hXiAnalytic _ m1) (ch _ m1)
    obtain ⟨r, hrPos, hBall⟩ := Metric.eventually_nhds_iff_ball.1 ((b1.eventually_analyticAt.and first_index_card_le_two_pow_T).and
      (b1.continuousAt.eventually (b2.self_of_nhds.symm ▸ U.isOpen.mem_nhds m1 :)))
    have hCompAnalytic : AnalyticOnNhd ℂ (φ ∘ ψ) (ball (ξ v₁) r) := fun z u => (h.1 _ (hBall z u).2).comp (hBall z u).1.1
    refine (FunctionalTranscendence.adjoint_trace_bound.1 _ _ _ (Pi.single k 1) isOpen_ball hCompAnalytic (h.2.2.imp fun P p => ⟨p.1, fun z u =>
      (congrArg (polyEvalAt P · (φ (ψ z))) (hBall z u).1.2.symm).trans (p.2 _ (hBall z u).2)⟩)).imp fun P p => ⟨p.1,
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun v m => MixedShimura2.AnalyticUniformization.P.analyticAt_eval_constraint (hXiAnalytic v m)
        (((ContinuousLinearMap.id ℂ (Point3 G →L[ℂ] ℂ)).analyticAt_bilinear _).comp ((h.1 v m).fderiv.prod (a1 v m k).1)) P) cn m1 ?_⟩
    filter_upwards [b2.eventually_nhds, U.isOpen.mem_nhds m1, (hXiAnalytic _ m1).continuousAt.eventually (ball_mem_nhds _ hrPos)] with y c1 c2 finiteness_branch_of_auxiliary_results
    refine (congrArg (polyEvalAt P _) ?_).trans (p.2 _ finiteness_branch_of_auxiliary_results)
    rw [← EventuallyEq.fderiv_eq (f₁ := (φ ∘ ψ) ∘ ξ) (f := φ) (c1.mono fun _ u => congrArg φ u),
      fderiv_comp y (hCompAnalytic _ finiteness_branch_of_auxiliary_results).differentiableAt (hXiAnalytic y c2).differentiableAt]
    exact congrArg _ (a1 y c2 k).2
end

theorem frame_of_model (a : OptimalSubvarietyInputs) (j : Gate) {g r M L c₀} (Y : MixedShimura2.AnalyticUniformization.ThetaCoordinateChange g r M L c₀) :
    HasAnalyticFrame Y.U.Ω (fun v => embed2 (MixedShimura2.co M) c₀ (sym v)) (fun v => periodGraphInclusion (sym v) * lo (g + r)) (periodGraphInclusion (0 : CoordinateFamily (g + r)) * lo (g + r)) 1 := by
  obtain ⟨hFullMem, hFullSpec⟩ := Y.full.all
  have m1 := Y.C.sub Y.C.mem
  have ch := hFullMem ▸ Y.C.chart2
  have hx : ∀ k, (Y.U.x · k) ∈ invariantAlgebra Y.U Y.C.f := fun k => ⟨fun v m => analyticAt_pi_iff.1 (Y.U.hAnalytic2 v m) k,
    fun γ c v m => congrFun (Y.U.exists_stabilize_of_monotone γ c v m).2 k, hFullMem ▸ Y.C.exists_poly_eval_ne_zero k⟩
  obtain ⟨k, ψ, a1, a2⟩ := finitely_generated Y.mu.conn m1 ch a.G.f.hMonomialLift a.G.f.hField2 Y.mu.sep hx
  obtain ⟨vecField, b1, b2⟩ := exists_coordinate_fields Y.mu.conn m1 ch j.action_identities_hold
  have hψ : ∀ o, (fun v => Sum.elim (Y.U.x v) (ψ v) o) ∈ invariantAlgebra Y.U Y.C.f := fun o => o.rec hx a1
  choose p hp using fun k o => a2 _ (b2 k _ (hψ o))
  choose blockIndex5 hB using Y.full.projective_chart_result_of_embedding
  refine ⟨Y.U.isOpen, _, inferInstance, .inl ∘ Y.ι, fun v => Sum.elim (Y.U.x v) (ψ v), fun v => (Y.C.baseForm v)⁻¹, vecField,
    fun k o => rename .inr (p k o), fun k => of fun i l => -X (.inl (blockIndex5 k i l)),
    exists_point_of_algebraic_vanishing Y.mu.conn m1 ch a.G.f.hMonomialLift (i := .inl) (fun _ _ => rfl) hψ, fun v m => ?_⟩
  have d := (Y.C.ne v (hFullMem.ge m)).2
  have e1 : Y.C.baseForm v * periodGraphInclusion (0 : CoordinateFamily (g + r)) = periodGraphInclusion (sym v) * (Y.C.baseForm v).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (Y.C.baseForm v), Y.C.flag v m]
    simp [periodGraphInclusion, fromBlocks_mul_fromRows, fromRows_mul]
  have e2 : periodGraphInclusion (0 : CoordinateFamily (g + r)) = (Y.C.baseForm v)⁻¹ * periodGraphInclusion (sym v) * (Y.C.baseForm v).toBlocks₂₂ := by
    rw [Matrix.mul_assoc, ← e1, nonsing_inv_mul_cancel_left _ _ d.isUnit]
  have hMulEqOne := mul_eq_one_comm.1 (((Matrix.mul_assoc _ _ _).trans (congrArg _ e2.symm)).trans (lo_mul_periodGraph 0))
  refine ⟨⟨funext (Y.rat v m).2, ?_, ?_, (one_mul _).trans (mul_one _).symm⟩, fun o => (hψ o).1 v m,
    (isUnit_nonsing_inv_det _ d.isUnit).ne_zero, EntrywiseAnalyticAt.inv2 (fun i l => Y.C.entryAnalytic i l v m) d, (b1 v m).1, fun k => ⟨((b1 v m).2 k).1,
      fun o => (hp k o v m).trans (eval_rename2 _ _ _).symm, fun i l => congrFun (congrFun
        ((FunctionalTranscendence.matrix_inverse_derivative ℂ _ _ Y.C.baseForm v _ (fun i l _ u => u ▸ Y.C.entryAnalytic i l v m) d).1.trans ?_) i) l⟩⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _⁻¹, ← Matrix.mul_assoc (lo (g + r)), ← Matrix.mul_assoc (periodGraphInclusion (0 : CoordinateFamily (g + r))), e2, Matrix.mul_assoc _ _ (lo (g + r) * _), hMulEqOne, Matrix.mul_one]
  · rw [nonsing_inv_nonsing_inv _ d.isUnit, ← Matrix.mul_assoc (Y.C.baseForm v), e1, Matrix.mul_assoc _ (Y.C.baseForm v), ← Matrix.mul_assoc (Y.C.baseForm v), e1]
    simp only [Matrix.mul_assoc, lo_mul_periodGraph_mul]
  · have c := Y.C.conn v (hFullMem.ge m) (vecField k v)
    have c' := ((b1 v m).2 k).2
    rw [fderiv_pi fun p => ((hx _).1 v m).differentiableAt] at c'
    simp only [hFullSpec, Pi.one_apply, _root_.inv_one, one_smul, show ∀ p, fderiv ℂ (fun y => Y.U.x y (Y.C.f p)) v (vecField k v) = _ from congrFun c',
      Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at c
    rw [c, nonsing_inv_mul_cancel_left _ _ d.isUnit, ← neg_mul]
    exact congrArg (· * _) (Matrix.ext fun i l => by simp [hB k i l v m])

theorem HasAnalyticFrame.abelianProd {ι ι' κ κ' N N' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype N] [DecidableEq N] [Fintype N']
    [DecidableEq N'] {O O'} {y : (ι → ℂ) → κ → ℂ} {y' : (ι' → ℂ) → κ' → ℂ} {p p'} {π : Matrix N N ℂ} {π' : Matrix N' N' ℂ}
    (h : HasAnalyticFrame O y p π 1) (h' : HasAnalyticFrame O' y' p' π' 1) : HasAnalyticFrame {v : ι ⊕ ι' → ℂ | v ∘ .inl ∈ O ∧ v ∘ .inr ∈ O'}
      (fun v (k : κ × κ') => y (v ∘ .inl) k.1 * y' (v ∘ .inr) k.2) (fun v => fromBlocks (p (v ∘ .inl)) 0 0 (p' (v ∘ .inr)))
      (fromBlocks π 0 0 π') (fromBlocks 1 0 0 0) := by
  obtain ⟨o, σ, _, e, x, H, vecField, a, B, s, h⟩ := h
  obtain ⟨o', σ', _, e', x', H', hBlock, a', B', s', h'⟩ := h'
  let P := MvPolynomial ((σ ⊕ σ') ⊕ κ × κ') ℂ
  let b : ι ⊕ ι' → σ ⊕ σ' → P := Sum.elim (fun k => Sum.elim (fun o => rename (.inl ∘ .inl) (a k o)) 0)
    fun k => Sum.elim 0 fun o => rename (.inl ∘ .inr) (a' k o)
  let sumMap := fun v : ι ⊕ ι' → ℂ => Sum.elim (Sum.elim (x (v ∘ .inl)) (x' (v ∘ .inr))) fun k : κ × κ' =>
    x (v ∘ .inl) (e k.1) * x' (v ∘ .inr) (e' k.2)
  let sumFamily : ι ⊕ ι' → (ι ⊕ ι' → ℂ) → _ := Sum.elim (fun k v => Sum.elim (vecField k (v ∘ .inl)) 0) fun k v => Sum.elim 0 (hBlock k (v ∘ .inr))
  refine ⟨(o.preimage (rhoLinear Sum.inl).continuous).inter (o'.preimage (rhoLinear Sum.inr).continuous), (σ ⊕ σ') ⊕ κ × κ', inferInstance, .inr,
    sumMap, fun v => fromBlocks (H (v ∘ .inl)) 0 0 (H' (v ∘ .inr)), sumFamily,
    fun k => Sum.elim (b k) fun c => X (.inl (.inl (e c.1))) * b k (.inr (e' c.2)) + X (.inl (.inr (e' c.2))) * b k (.inl (e c.1)),
    Sum.elim (fun k => fromBlocks ((B k).map (rename (.inl ∘ .inl))) 0 0 0) fun k => fromBlocks 0 0 0 ((B' k).map (rename (.inl ∘ .inr))),
    fun z r => ?_, fun v m => ?_⟩
  · obtain ⟨v, m, c⟩ := s (z ∘ .inl ∘ .inl) fun f u => (eval_rename _ _ _).symm.trans (r _ fun v m => (eval_rename _ _ _).trans (u _ m.1))
    obtain ⟨v', m', c'⟩ := s' (z ∘ .inl ∘ .inr) fun f u => (eval_rename _ _ _).symm.trans (r _ fun v m => (eval_rename _ _ _).trans (u _ m.2))
    refine ⟨Sum.elim v v', ⟨m, m'⟩, funext ?_⟩
    rintro ((o | o) | k)
    exacts [congrFun c o, congrFun c' o, by
      have := r (X (.inl (.inl (e k.1))) * X (.inl (.inr (e' k.2))) - X (.inr k)) fun _ _ => by simp [sumMap]
      rw [map_sub, map_mul, eval_X, eval_X, eval_X, sub_eq_zero] at this
      exact (congrArg₂ (· * ·) (congrFun c _) (congrFun c' _)).trans this]
  obtain ⟨⟨c1, c2, finiteness_branch_of_auxiliary_results, -⟩, slotLabels, widthFactor, hPowerLower, hLowerBound, hC8Le⟩ := h _ m.1
  obtain ⟨⟨d1, d2, d3, -⟩, hTwiceWidth, hCostLe, hDerivSix, hData, hCompat⟩ := h' _ m.2
  have r1 : ∀ f, eval (x (v ∘ .inl)) f = eval (sumMap v) (rename (.inl ∘ .inl) f) := fun f => by rw [eval_rename]; rfl
  have r2 : ∀ f, eval (x' (v ∘ .inr)) f = eval (sumMap v) (rename (.inl ∘ .inr) f) := fun f => by rw [eval_rename]; rfl
  have dt := (det_fromBlocks_zero₂₁ _ 0 _).trans_ne (mul_ne_zero widthFactor hCostLe)
  refine ⟨⟨funext fun k => congrArg₂ (· * ·) (congrFun c1 _) (congrFun d1 _), by simp only [fromBlocks_diag_mul, c2, d2],
    by simp only [inv_fromBlocks_diag dt, fromBlocks_diag_mul, finiteness_branch_of_auxiliary_results, d3], by simp only [fromBlocks_diag_mul, mul_one, one_mul, mul_zero, zero_mul]⟩, ?_, dt, ?_, fun z => ?_,
    fun k => ⟨k.rec (fun k => analyticAt_sum_elim (analyticAt_comp_precomp _ (hC8Le k).1) analyticAt_const) fun k => analyticAt_sum_elim analyticAt_const (analyticAt_comp_precomp _ (hCompat k).1), ?_, ?_⟩⟩
  · rintro ((o | o) | k)
    exacts [analyticAt_comp_precomp _ (slotLabels o), analyticAt_comp_precomp _ (hTwiceWidth o), (analyticAt_comp_precomp _ (slotLabels _)).mul (analyticAt_comp_precomp _ (hTwiceWidth _))]
  · rintro (i | i) (l | l)
    exacts [analyticAt_comp_precomp _ (hPowerLower i l), analyticAt_const, analyticAt_const, analyticAt_comp_precomp _ (hDerivSix i l)]
  · obtain ⟨t, e1⟩ := hLowerBound (z ∘ .inl)
    obtain ⟨t', e2⟩ := hData (z ∘ .inr)
    refine ⟨Sum.elim t t', funext ?_⟩
    rintro (i | i)
    exacts [by simpa [sumFamily] using congrFun e1 i, by simpa [sumFamily] using congrFun e2 i]
  · have f : ∀ o, fderiv ℂ (fun v => sumMap v (.inl o)) v (sumFamily k v) = eval (sumMap v) (b k o) := by
      rcases k with k | k <;> rintro (o | o)
      exacts [(fderiv_comp_right _ (slotLabels o) _).trans (((hC8Le k).2.1 o).trans (r1 _)), (fderiv_comp_right _ (hTwiceWidth o) _).trans ((map_zero _).trans (map_zero (eval _)).symm),
        (fderiv_comp_right _ (slotLabels o) _).trans ((map_zero _).trans (map_zero (eval _)).symm), (fderiv_comp_right _ (hTwiceWidth o) _).trans (((hCompat k).2.1 o).trans (r2 _))]
    rintro (o | c)
    · exact f o
    simp only [Sum.elim_inr, map_add, map_mul, eval_X, ← f]
    exact congrArg (· (sumFamily k v)) (fderiv_fun_mul (analyticAt_comp_precomp Sum.inl (slotLabels (e c.1))).differentiableAt (analyticAt_comp_precomp Sum.inr (hTwiceWidth (e' c.2))).differentiableAt)
  · rcases k with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr, fromBlocks_map, Matrix.map_zero _ (map_zero (eval _)), fromBlocks_diag_mul,
      zero_mul, Matrix.map_map, Function.comp_def (eval _), ← r1, ← r2] <;> rintro (i | i) (l | l)
    exacts [(fderiv_comp_right _ (hPowerLower i l) _).trans ((hC8Le k).2.2 i l), by simp, by simp, (fderiv_comp_right _ (hDerivSix i l) _).trans (map_zero _),
      (fderiv_comp_right _ (hPowerLower i l) _).trans (map_zero _), by simp, by simp, (fderiv_comp_right _ (hDerivSix i l) _).trans ((hCompat k).2.2 i l)]
end MixedShimura3.G
