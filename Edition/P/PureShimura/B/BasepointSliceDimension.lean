/- Reading edition
Shows the full slice at the base point satisfies the torsion compatibility condition with
dimension equal to the chart dimension, and uses tangent nondegeneracy to derive
derivation preservation for étale adjunction.
-/

import P.PureShimura.C.ConeEquationsAndChartLifts
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.S
open Matrix Complex Filter Topology MvPolynomial
open EntrywiseAnalyticAt (domainActionMatrix)
open EntrywiseAnalyticAt.P (E relMatrix chart_single_step_contraction chart2 integral_automorph_props arithmeticAction_mem_of_terms base_point_mem_domain)
variable {D : Datum2} (K : LocalAlgebraicChart D) {x y : Vec2 D.n ℝ} {f : ComplexFunction2 D} {k m r : ℕ} {S : Set (Vec2 D.n ℝ)} {s : ℂ}

theorem theta_tangent_eq_zero_of_proportional {M : ℕ} {θ : Vec2 D.n ℝ → Fin r → ℂ} {𝒯} (b : D.Base M θ 𝒯) (hy : y ∈ D.X)
    (a : ∀ i, AnalyticAt ℂ (fun v => θ (K.pt v) i) (K.cd y)) {v : Fin K.N → ℂ}
    (h : ∀ i, s * θ y i + fderiv ℂ (fun v => θ (K.pt v) i) (K.cd y) v = 0) : v = 0 := by_contra fun n => by
  obtain ⟨a1, a2, -⟩ := K.bij.2 y hy
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((Continuous.tendsto' (f := fun t : ℂ => K.cd y + t • v)
    (by fun_prop) 0 _ (by simp)).eventually (K.op.1.eventually_mem a1))
  have e0 : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 ε0.ne'
  have m : ∀ t ∈ Metric.ball (0 : ℂ) 1, K.cd y + t • (ε : ℂ) • v ∈ K.Ω := fun t u => smul_smul t (ε : ℂ) v ▸ hε _ (by
    simpa [abs_of_pos ε0, ε0] using u)
  have c : ∀ i, ∀ t ∈ Metric.ball (0 : ℂ) 1, D.co D.y₀ (K.pt (K.cd y + t • (ε : ℂ) • v)) i =
      (K.B *ᵥ K.cd y) i + t * (K.B *ᵥ (ε : ℂ) • v) i := fun i t u => by
    rw [← (K.bij.2 _ (K.bij.1 _ (m t u)).1).2.2, (K.bij.1 _ (m t u)).2, mulVec_add, mulVec_smul]
    rfl
  have z : K.cd y = K.cd y + (0 : ℂ) • (ε : ℂ) • v := by simp
  have := b.theta_tangent_eq_zero_of_proportional (fun t => K.pt (K.cd y + t • (ε : ℂ) • v)) ⟨fun i => DifferentiableOn.congr (by fun_prop) (c i),
    fun t u => (K.bij.1 _ (m t u)).1, 2⁻¹, by norm_num, fun e => by
      have := ((K.bij.1 _ (m 2⁻¹ (by norm_num))).2.symm.trans (congrArg K.cd e)).trans (K.bij.1 _ (m 0 (by norm_num))).2
      simp [ε0.ne', n] at this⟩ (-(ε * s)) fun i => by
    refine ((a i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (((hasDerivAt_id (0 : ℂ)).smul_const ((ε : ℂ) • v)).const_add _) z).deriv.trans ?_
    simp only [← z, a2, one_smul, map_smul, smul_eq_mul]
    linear_combination ε * h i
  refine smul_ne_zero e0 n (K.op.2.2.2.1 (funext fun i => ?_))
  rw [mulVec_zero]
  exact ((((hasDerivAt_id (0 : ℂ)).mul_const _).const_add _).congr_of_eventuallyEq (Eventually.mono
    (Metric.ball_mem_nhds 0 one_pos) (c i))).deriv.trans (one_mul _) |>.symm.trans (this i)

theorem full_slice_at_basepoint (overflow_le_bucket_capacity : F.SpecialLieStructure) : D.TorsionMatrixCompatibility ⊤ D.y₀ ∧ D.hFinMod ⊤ D.y₀ = K.N := by
  have n : D.TorsionMatrixCompatibility ⊤ D.y₀ := ⟨base_point_mem_domain, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩
  have e : D.slice ⊤ D.y₀ = LinearMap.range K.B.mulVecLin := le_antisymm
    (fun _ ⟨_, v, a⟩ => ⟨K.A *ᵥ v, (mulVec_mulVec v K.B K.A).trans ((congrArg (· *ᵥ v) K.exists_fourth_roots.2).trans a)⟩) fun _ ⟨v, a⟩ =>
      ⟨L.mem_rationalSpan_iff_forall_functional.2 fun _ => trivial, K.B *ᵥ v, (mulVec_mulVec v (D.pm D.y₀) K.B).trans ((congrArg (· *ᵥ v) K.op.2.2.2.2).trans a)⟩
  refine ⟨n, (overflow_le_bucket_capacity D ⊤ _ n).2.2.2.2.2.2.1.symm.trans ?_⟩
  rw [e, LinearMap.finrank_range_of_inj K.op.2.2.2.1, Module.finrank_fin_fun]

theorem etaOfScale (overflow_le_bucket_capacity : F.SpecialLieStructure) (it : ChartAnalyticityLaws) (rk : HasLocalProductExpansion.WeakSpecialTranscendenceBound) : LocalImmersionStatement := by
  intro D K k r θ bs y hy
  obtain ⟨𝒯, b, -⟩ := bs.1
  have h := fun i => (it D _).1.1 (b.holomorphic i).1 y hy
  have a := fun i => (Ab.chart_analytic_iff_analyticAt_pt K.toThetaCoordinateChange hy).1 (h i)
  have e : Module.finrank ℂ (ℂ × (Fin K.N → ℂ)) = K.N + 1 := by simp [add_comm]
  obtain ⟨I, hI⟩ := exists_injective_coordinate_subfamily e (fun i => (fderiv ℂ (K.hat 1 (θ · i)) (1, K.cd y)).toLinearMap) fun z u => by
    have u' := fun i => (fderiv_fst_mul_comp_snd (a i) z).symm.trans (u i)
    simp only [(K.bij.2 y hy).2.1] at u'
    have v := theta_tangent_eq_zero_of_proportional K b hy a u'
    simp only [v, map_zero, add_zero] at u'
    exact Prod.ext ((smul_eq_zero.1 (funext u' : z.1 • θ y = 0)).resolve_right (b.model.ne y hy)) v
  obtain ⟨hOneLeI, hThreeLePowI⟩ := exists_finite_valuation_conditions e (fun a => hat_analyticAt_chart K hy (h (I a))) hI
  refine ⟨I, hOneLeI, fun i => ?_⟩
  have q := rk D 3 _ θ 𝒯 three_pos dvd_rfl b ⊤ _ (full_slice_at_basepoint K overflow_le_bucket_capacity).1
  rw [(full_slice_at_basepoint K overflow_le_bucket_capacity).2] at q
  obtain ⟨R, hRProp, hR⟩ := q fun a => X ((finSuccEquiv _ a).elim i I)
  obtain ⟨j, P, p1, p2, _, ⟨x, hx, rfl⟩, hRelEval⟩ := rel (S := (fun x a => θ x (a.elim i I)) '' D.X) (R := rename (finSuccEquiv _) R)
    (hThreeLePowI.ge (mem_map.2 (mem_of_superset (cone_mem_nhds K domain_open_rel_self hy one_ne_zero) (by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      exact ⟨s ^ 1, _, ⟨x, hx, rfl⟩, funext fun a => hat_at_chart K (f := (θ · (I a))) hx⟩))))
    (mt (map_eq_zero_iff _ (rename_injective _ (Equiv.injective _))).1 hRProp) (by
      rintro s s0 _ ⟨x, hx, rfl⟩
      have := hR (s • θ x) ⟨s, s0, x, ⟨hx, L.mem_realSpan_top⟩, fun _ => by rw [pow_one]; rfl⟩
      rw [comp_aeval_apply] at this
      simp only [aeval_X] at this
      rw [eval_rename]
      exact this)
  exact ⟨j, P, p1, fun x hx => p2 _ ⟨x, hx, rfl⟩, x, hx, hRelEval⟩

end PureShimura2.scaleFactor5.S
