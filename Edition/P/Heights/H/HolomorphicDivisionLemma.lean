/- Reading edition
Shows that if one entire function is bounded at every point by a continuous multiple of
another entire function that is nonzero at zero, then the first is a differentiable multiple
of the second. The same division is then proved on finite-dimensional complex spaces.
Names to read with care: `first_joint_of_inputs` is eventual nonvanishing near a point.
`exists_torsion_shift_prod_norm_le` involves no torsion. It is the division statement.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
namespace CanonicalHeights2.P.HolomorphicDivisionLemma

theorem norm_mul_inv_le_of_norm_le_mul {a b c : ℂ} (h : ‖a‖ ≤ ‖b‖ * ‖c‖) : ‖a * c⁻¹‖ ≤ ‖b‖ := by
  rw [← div_eq_mul_inv, norm_div]
  exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) h
theorem first_joint_of_inputs {G : ℂ → ℂ} (hG : Differentiable ℂ G) (h0 : G 0 ≠ 0) (c : ℂ) : ∀ᶠ z in 𝓝 c, z ≠ c → G z ≠ 0 :=
  eventually_nhdsWithin_iff.1 ((hG.analyticAt c).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e =>
    h0 (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun z _ => hG.analyticAt z) isPreconnected_univ (mem_univ c) e (mem_univ 0)))
theorem exists_differentiable_factor_of_norm_le {F G β : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (h0 : G 0 ≠ 0) (hβ : Continuous β) (h : ∀ t, ‖F t‖ ≤ ‖β t‖ * ‖G t‖) :
    ∃ ρ : ℂ → ℂ, Differentiable ℂ ρ ∧ ∀ t, F t = ρ t * G t := by
  have d : ∀ z, G z ≠ 0 → DifferentiableAt ℂ (fun t => F t * (G t)⁻¹) z := fun z n => (hF z).mul ((hG z).inv n)
  have e : ∀ z, G z ≠ 0 → limUnder (𝓝[≠] z) (fun t => F t * (G t)⁻¹) = F z * (G z)⁻¹ := fun z n =>
    ((d z n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  refine ⟨fun c => limUnder (𝓝[≠] c) fun t => F t * (G t)⁻¹, fun c => ?_, fun t => ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_closedBall c 1).exists_bound_of_continuousOn hβ.continuousOn
    have hs : {z | z ≠ c → G z ≠ 0} ∩ closedBall c 1 ∈ 𝓝 c := inter_mem (first_joint_of_inputs hG h0 c) (closedBall_mem_nhds c one_pos)
    refine ((Complex.differentiableOn_update_limUnder_of_bddAbove (f := fun t => F t * (G t)⁻¹) hs (fun z m => (d z (m.1.1 m.2)).differentiableWithinAt)
      ⟨M, ?_⟩).differentiableAt hs).congr_of_eventuallyEq ((first_joint_of_inputs hG h0 c).mono fun z n => ?_)
    · rintro _ ⟨z, m, rfl⟩
      exact (norm_mul_inv_le_of_norm_le_mul (h z)).trans (hM z m.1.2)
    · by_cases u : z = c
      · rw [u, Function.update_self]
      · rw [Function.update_of_ne u]
        exact e z (n u)
  · by_cases u : G t = 0
    · have := h t
      rw [u, norm_zero, mul_zero] at this
      rw [u, mul_zero]
      exact norm_le_zero_iff.1 this
    · exact (inv_mul_cancel_right₀ u _).symm.trans (congrArg (· * G t) (e t u).symm)
end CanonicalHeights2.P.HolomorphicDivisionLemma

open CanonicalHeights2.P.HolomorphicDivisionLemma in
theorem CanonicalHeights2.P.exists_torsion_shift_prod_norm_le : CanonicalHeights2.EntireDivisionOfBoundedQuotient := by
  intro g p q b hp hq q0 hb h
  obtain ⟨z₁, h1⟩ := Function.ne_iff.1 q0
  obtain ⟨A, hA⟩ : ∃ A : (Fin g → ℂ) → ℂ → Fin g → ℂ, ∀ z t, A z t = z₁ + t • (z - z₁) := ⟨_, fun _ _ => rfl⟩
  have hAContinuous : Continuous fun w : (Fin g → ℂ) × ℂ => A w.1 w.2 := by
    simp only [hA]
    fun_prop
  have dA : ∀ z, Differentiable ℂ (A z) := fun z => by
    rw [show A z = fun t : ℂ => z₁ + t • (z - z₁) from funext (hA z)]
    exact (differentiable_id.smul_const _).const_add _
  have hAFDeriv : ∀ (t : ℂ) z, HasFDerivAt (fun z => A z t) (t • ContinuousLinearMap.id ℂ (Fin g → ℂ)) z := fun t z => by
    simp only [hA]
    exact (((hasFDerivAt_id z).sub_const z₁).const_smul t).const_add z₁
  have a0 : ∀ z, (q ∘ A z) 0 ≠ 0 := fun z => by
    rw [Function.comp_apply, hA, zero_smul, add_zero]
    exact h1
  choose ρ hRhoDiff hRhoEq using fun z => exists_differentiable_factor_of_norm_le (hp.comp (dA z)) (hq.comp (dA z)) (a0 z) (hb.comp (dA z).continuous) fun t => h _
  refine ⟨fun z => ρ z 1, fun z₀ => ?_, funext fun z => ?_⟩
  swap
  · have := hRhoEq z 1
    simp only [Function.comp_apply, hA, one_smul, add_sub_cancel] at this
    exact this
  obtain ⟨R, hRPos, hR⟩ := nhds_basis_closedBall.eventually_iff.1 (first_joint_of_inputs (hq.comp (dA z₀)) (a0 z₀) 1)
  have ev : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ sphere (1 : ℂ) R, q (A z t) ≠ 0 := (isCompact_sphere 1 R).eventually_forall_of_forall_eventually fun t m =>
    (hq.continuous.comp hAContinuous).continuousAt.eventually_ne (hR (sphere_subset_closedBall m) (ne_of_mem_sphere m hRPos.ne'))
  obtain ⟨ε, e0, hε⟩ := nhds_basis_ball.eventually_iff.1 ev
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ ε).prod (isCompact_sphere (1 : ℂ) R)).exists_bound_of_continuousOn (hb.comp hAContinuous).continuousOn
  have cm := circleMap_mem_sphere 1 hRPos.le
  have s0 : z₀ ∈ ball z₀ ε := mem_ball_self e0
  obtain ⟨u, hu⟩ : ∃ u : (Fin g → ℂ) → ℂ, u = fun w => p w * (q w)⁻¹ := ⟨_, rfl⟩
  have du : ∀ w, q w ≠ 0 → DifferentiableAt ℂ u w := fun w n => by
    rw [hu]
    exact (hp w).mul ((hq w).inv n)
  have hCircleBound : ∀ z ∈ ball z₀ ε, ∀ θ, ‖u (A z (circleMap 1 R θ))‖ ≤ M := fun z m θ => by
    rw [hu]
    exact (norm_mul_inv_le_of_norm_le_mul (h _)).trans (hM (z, circleMap 1 R θ) ⟨ball_subset_closedBall m, cm θ⟩)
  have hCircleFDeriv : ∀ θ, ∀ z ∈ ball z₀ ε, HasFDerivAt (fun z => u (A z (circleMap 1 R θ))) (circleMap 1 R θ • fderiv ℂ u (A z (circleMap 1 R θ))) z := fun θ z m =>
    (HasFDerivAt.comp (f := fun z => A z (circleMap 1 R θ)) z (du _ (hε m _ (cm θ))).hasFDerivAt (hAFDeriv _ z)).congr_fderiv
      (by rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id])
  have cc : ∀ z, Continuous fun θ => A z (circleMap 1 R θ) := fun z => (dA z).continuous.comp (continuous_circleMap 1 R)
  have cF : ∀ z ∈ ball z₀ ε, Continuous fun θ => u (A z (circleMap 1 R θ)) := fun z m => continuous_iff_continuousAt.2 fun θ =>
    ContinuousAt.comp (f := fun θ => A z (circleMap 1 R θ)) (du _ (hε m _ (cm θ))).continuousAt (cc z).continuousAt
  have D := (hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) (F := fun z θ => u (A z (circleMap 1 R θ)))
    (F' := fun θ => circleMap 1 R θ • fderiv ℂ u (A z₀ (circleMap 1 R θ))) (bound := fun _ => (M + M) / ε) (ball_mem_nhds z₀ e0)
    (fun z m => (cF z m).aestronglyMeasurable) ((cF z₀ s0).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((continuous_circleMap 1 R).aestronglyMeasurable.smul ((measurable_fderiv ℂ u).comp (cc z₀).measurable).aestronglyMeasurable)
    (.of_forall fun θ z m => (dist_eq_norm _ _).symm.trans_le ((Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun z => u (A z (circleMap 1 R θ)))
      (fun w k => (hCircleFDeriv θ w k).differentiableAt.differentiableWithinAt)
      (fun w k => mem_closedBall_iff_norm.2 ((norm_sub_le _ _).trans (add_le_add (hCircleBound w k θ) (hCircleBound z₀ s0 θ)))) m).trans_eq (congrArg ((M + M) / ε * ·) (dist_eq_norm z z₀))))
    (integrable_const _) (.of_forall fun θ => hCircleFDeriv θ z₀ s0)).2
  refine (D.differentiableAt.const_smul (2 * Real.pi)⁻¹).congr_of_eventuallyEq (mem_of_superset (ball_mem_nhds z₀ e0) fun z m => ?_)
  show ρ z 1 = (2 * Real.pi)⁻¹ • ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), u (A z (circleMap 1 R θ))
  have mv : Real.circleAverage (ρ z) 1 R = ρ z 1 := DiffContOnCl.circleAverage (hRhoDiff z).diffContOnCl
  rw [← mv, Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, hu]
  exact congrArg _ (integral_congr_ae (.of_forall fun θ => (eq_mul_inv_iff_mul_eq₀ (hε m _ (cm θ))).2 (hRhoEq z _).symm))
