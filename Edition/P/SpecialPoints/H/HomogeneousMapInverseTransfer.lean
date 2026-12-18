/- Reading edition
Proves that local analytic inverses for a parametrization transfer to its composition with
homogeneous polynomial maps, using growth properties of the composed cone and analyticity
of polynomial evaluation.
-/

import P.SpecialPoints.H.HomogeneousMapsOnProportionalityCones

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Closure3.Transport3
open MvPolynomial Filter Topology
open Siegel2 (NonzeroScalarProportional)
theorem homogeneous_map_inverse_transfer : homogeneousMapInverseTransfer := fun N κ μ _ _ Ω θ k a₀ op hThetaAnalytic li hCurveCondition h hSolutionCondition => ⟨curve_point_gives_solution hCurveCondition h hSolutionCondition, fun a g v m q₀ r => by
  have cn := (image_cone_eq_cone_comp g.hom hCurveCondition Ω θ).symm.trans g.im
  obtain ⟨v₀, m₀, r₀⟩ := cn.le ⟨v, m, r⟩
  obtain ⟨Ψ, hPsiAnalyticAt, hPsiEventuallyOnImage, hPsiLocalSpec⟩ : ∃ Ψ : (μ → ℂ) → Fin N → ℂ, AnalyticAt ℂ Ψ q₀ ∧ (∀ᶠ q in 𝓝 q₀, (q ∈ natSmulCancels Ω fun v => evalFamily4 a₀ (θ v)) →
      NonzeroScalarProportional (evalFamily4 a₀ (θ (Ψ q))) q) ∧ ∀ᶠ z in 𝓝 (v₀, q₀), NonzeroScalarProportional (evalFamily4 a₀ (θ z.1)) z.2 → Ψ z.2 = z.1 := by
    obtain ⟨t, -, P, -, b, c⟩ := inv' hSolutionCondition m₀
    obtain ⟨Ψ, a1, a2, a3⟩ := li v₀ m₀ _ ((c v₀ m₀ q₀ r₀).2 (b _ r₀))
    have t1 := (analytic_at_eval_family P q₀).continuousAt.tendsto
    have ne := (AnalyticOnNhd.eval_mvPolynomial (P t) q₀ trivial).continuousAt.eventually_ne (b _ r₀)
    have t2 : Tendsto Prod.fst (𝓝 (v₀, q₀)) (𝓝 v₀) := continuousAt_fst
    have hEstimate13 : Tendsto Prod.snd (𝓝 (v₀, q₀)) (𝓝 q₀) := continuousAt_snd
    refine ⟨Ψ ∘ evalFamily4 P, a1.comp (analytic_at_eval_family P q₀), ?_, ?_⟩
    · filter_upwards [t1.eventually a2, ne] with q h1 h2 ⟨y, theta_mem_projective_cone, r⟩
      have := (c y theta_mem_projective_cone q r).2 h2
      exact point2 (eval_family_preserves_proportionality h (point2 (h1 ⟨y, theta_mem_projective_cone, this⟩) (hOrderAux this))) r
    · filter_upwards [(t2.prodMk_nhds (t1.comp hEstimate13)).eventually a3, hEstimate13.eventually ne, t2.eventually (op.mem_nhds m₀)] with z h1 h2 h3 r
      exact h1 ((c _ h3 _ r).2 h2)
  obtain ⟨s, s0, rfl⟩ := r
  have f1 : AnalyticAt ℂ (fun u => s • evalFamily4 a (θ u)) v := ((analytic_at_eval_family a _).comp (hThetaAnalytic v m)).fun_const_smul
  have e0 : Ψ (s • evalFamily4 a (θ v)) = v₀ := hPsiLocalSpec.self_of_nhds r₀
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = fun u => Ψ (s • evalFamily4 a (θ u)) := ⟨_, rfl⟩
  have f2 : AnalyticAt ℂ Φ v := hΦ ▸ hPsiAnalyticAt.comp_of_eq' f1 rfl
  have e1 : Φ v = v₀ := hΦ ▸ e0
  have hWeightedCopiesEventually : ∀ᶠ u in 𝓝 v, NonzeroScalarProportional (evalFamily4 a₀ (θ (Φ u))) (evalFamily4 a (θ u)) := by
    filter_upwards [f1.continuousAt.tendsto.eventually hPsiEventuallyOnImage, op.mem_nhds m] with u h1 h2
    exact hΦ ▸ point2 (h1 (cn.le ⟨u, h2, s, s0, rfl⟩)) (hOrderAux ⟨s, s0, rfl⟩)
  obtain ⟨J, hJAtPoint, hJLocalInverse, hJLocalSpec⟩ := exists_analytic_local_inverse3 f2 fun w hW => by
    obtain ⟨l, rfl, d⟩ := exists_curve_with_derivative v w
    have hCurveTendsto := d.continuousAt.tendsto
    have d1 := (hThetaAnalytic _ m).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d
    generalize fderiv ℂ θ (l 0) w = w' at d1
    have d2 := ((analytic_at_eval_family a₀ _).comp (hThetaAnalytic _ m₀)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (f2.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d) e1.symm
    rw [hW, map_zero] at d2
    obtain ⟨c, c0, e2⟩ := hWeightedCopiesEventually.self_of_nhds
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (hSolutionCondition _ m₀).1
    have hCrossProductDeriv := fun i => cast_finrank_pos (((has_deriv_at_eval_mv_polynomial d1 (a i)).fun_mul (hasDerivAt_pi.1 d2 j)).fun_sub ((has_deriv_at_eval_mv_polynomial d1 (a j)).fun_mul (hasDerivAt_pi.1 d2 i)))
      ((hCurveTendsto.eventually hWeightedCopiesEventually).mono fun t ⟨s, _, e⟩ => by
        show evalFamily4 a (θ (l t)) i * evalFamily4 a₀ (θ (Φ (l t))) j - evalFamily4 a (θ (l t)) j * evalFamily4 a₀ (θ (Φ (l t))) i = 0
        rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)
    simp only [Function.comp_apply, Pi.zero_apply, mul_zero, add_zero, e1, sub_eq_zero] at hCrossProductDeriv e2 hj
    obtain ⟨b, hb⟩ : ∃ b : ℂ, b * k * (c * evalFamily4 a₀ (θ v₀) j) = ∑ i, eval (θ (l 0)) (pderiv i (a j)) * w' i :=
      ⟨_, by rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.2 hCurveCondition.ne') (mul_ne_zero c0 hj))]⟩
    obtain ⟨γ, hGammaZero, g1, g2⟩ : ∃ γ : ℂ → κ → ℂ, γ 0 = θ (l 0) ∧ HasDerivAt γ (w' - b • θ (l 0)) 0 ∧ ∀ᶠ t in 𝓝 0, NonzeroScalarProportional (θ (l t)) (γ t) := by
      have d3 := ((hasDerivAt_id (0 : ℂ)).const_mul b).const_sub 1
      exact ⟨fun t => (1 - b * t) • θ (l t), by simp, (d3.fun_smul d1).congr_deriv (by simp [sub_eq_add_neg]),
        (d3.continuousAt.eventually_ne (by simp)).mono fun t n => ⟨_, n, rfl⟩⟩
    rw [g.theta_tangent_eq_zero_of_proportional _ ⟨_, m, 1, one_ne_zero, (one_smul _ _).symm⟩ (w' - b • θ (l 0)) (fun G u => (by
      have := cast_finrank_pos (has_deriv_at_eval_mv_polynomial g1 G) ((g2.and (hCurveTendsto.eventually (op.mem_nhds m))).mono fun t n => u _ ⟨_, n.2, n.1⟩)
      rwa [hGammaZero] at this)) fun i => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, sum_pderiv_mul_smul_of_homogeneous (g.hom i)]
        refine sub_eq_zero.2 (mul_right_cancel₀ hj ?_)
        rw [hCrossProductDeriv, ← hb, show eval (θ (l 0)) (a i) = c * evalFamily4 a₀ (θ v₀) i from congrFun e2 i]; ring] at g1
    obtain ⟨Θ, a1, -, a3⟩ := li _ m _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    have hCompGammaDeriv := a1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 g1 hGammaZero.symm
    rw [map_zero] at hCompGammaDeriv
    exact d.unique (hCompGammaDeriv.congr_of_eventuallyEq ((((hCurveTendsto.prodMk_nhds (hGammaZero ▸ g1.continuousAt.tendsto)).eventually a3).and g2).mono
      fun t n => (n.1 n.2).symm))
  have hJValue : J v₀ = v := e1 ▸ hJLocalInverse.self_of_nhds
  rw [e1] at hJAtPoint hJLocalSpec
  have t1 : Tendsto Ψ (𝓝 (s • evalFamily4 a (θ v))) (𝓝 v₀) := e0 ▸ hPsiAnalyticAt.continuousAt.tendsto
  have t2 : Tendsto J (𝓝 v₀) (𝓝 v) := hJValue ▸ hJAtPoint.continuousAt.tendsto
  have hEstimate13 : Tendsto Prod.fst (𝓝 (v, s • evalFamily4 a (θ v))) (𝓝 v) := continuousAt_fst
  have hPhiTendsto : Tendsto Φ (𝓝 v) (𝓝 v₀) := e1 ▸ f2.continuousAt.tendsto
  refine ⟨J ∘ Ψ, hJAtPoint.comp_of_eq hPsiAnalyticAt e0, ?_, ?_⟩
  · filter_upwards [hPsiEventuallyOnImage, t1.eventually hJLocalSpec, (t2.comp t1).eventually hWeightedCopiesEventually] with q h1 h2 h3 u
    rw [Function.comp_apply, h2] at h3
    exact point2 (hOrderAux h3) (h1 (cn.le u))
  · filter_upwards [((hPhiTendsto.comp hEstimate13).prodMk_nhds continuousAt_snd).eventually hPsiLocalSpec, hEstimate13.eventually hWeightedCopiesEventually, hEstimate13.eventually hJLocalInverse] with z h1 h2 h3 u
    exact (congrArg J (h1 (point2 h2 u))).trans h3⟩

end PureShimuraBounds2.Closure3.Transport3
