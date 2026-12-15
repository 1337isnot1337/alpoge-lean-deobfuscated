/- Reading edition
Develops the antilinear part ½(X + i·X∘i) of real-linear maps on ℂⁿ, including additivity
and vanishing on complex-linear maps, plus calculus of holomorphic chart transition
derivatives and their cocycle identity.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel
namespace chartUnitDifference
variable {n : ℕ} {A X Y : E n →L[ℝ] E n}
theorem antilinear_part_apply (X : E n →L[ℝ] E n) (v : E n) : complexLinearPart3 X v = (1 / 2 : ℝ) • (X v + I • X (I • v)) := rfl
theorem antilinear_part_sub (X Y : E n →L[ℝ] E n) : complexLinearPart3 (X - Y) = complexLinearPart3 X - complexLinearPart3 Y := ContinuousLinearMap.ext fun v => by
  simp only [antilinear_part_apply, ContinuousLinearMap.sub_apply, smul_sub, smul_add]
  abel
theorem antilinear_part_add (X Y : E n →L[ℝ] E n) : complexLinearPart3 (X + Y) = complexLinearPart3 X + complexLinearPart3 Y := ContinuousLinearMap.ext fun v => by
  simp only [antilinear_part_apply, ContinuousLinearMap.add_apply, smul_add]
  abel
theorem antilinear_part_eq_zero_of_complex_linear (h : isComplexLinear A) : complexLinearPart3 A = 0 := ContinuousLinearMap.ext fun v => by
  rw [antilinear_part_apply, h v, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero, ContinuousLinearMap.zero_apply]
theorem antilinear_part_comp_complex_linear (h : isComplexLinear A) (X : E n →L[ℝ] E n) : complexLinearPart3 (A ∘L X) = A ∘L complexLinearPart3 X := ContinuousLinearMap.ext fun v => by
  simp only [antilinear_part_apply, ContinuousLinearMap.comp_apply, map_smul, map_add, h _]
theorem isComplexLinear_fderiv {f : E n → E n} {y : E n} (h : DifferentiableAt ℂ f y) : isComplexLinear (fderiv ℝ f y) := fun v => by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (fderiv ℂ f y).map_smul I v
theorem lowerPart_fderiv_comp {τ W W' : E n → E n} {y : E n} (a : AnalyticAt ℂ τ y) (w : DifferentiableAt ℝ W y) (w' : DifferentiableAt ℝ W' (τ y))
    (h : DifferentiableAt ℂ (fun y => W' (τ y) - fderiv ℝ τ y (W y)) y) : complexLinearPart3 (fderiv ℝ W' (τ y) ∘L fderiv ℝ τ y) = fderiv ℝ τ y ∘L complexLinearPart3 (fderiv ℝ W y) := by
  have e : fderiv ℝ τ =ᶠ[𝓝 y] ContinuousLinearMap.restrictScalarsL ℂ (E n) (E n) ℝ ℝ ∘ fderiv ℂ τ :=
    a.eventually_analyticAt.mono fun z b => (b.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have d := ((ContinuousLinearMap.restrictScalarsL ℂ (E n) (E n) ℝ ℝ).hasFDerivAt.comp y (a.fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq e
  have g := (w'.hasFDerivAt.comp y (a.differentiableAt.restrictScalars ℝ).hasFDerivAt).fun_sub (d.clm_apply w.hasFDerivAt)
  have z := antilinear_part_eq_zero_of_complex_linear (isComplexLinear_fderiv h)
  rw [show fderiv ℝ (fun y => W' (τ y) - fderiv ℝ τ y (W y)) y = _ from g.fderiv, antilinear_part_sub, antilinear_part_add, antilinear_part_comp_complex_linear (isComplexLinear_fderiv a.differentiableAt), sub_eq_zero] at z
  rw [z, antilinear_part_eq_zero_of_complex_linear (A := ContinuousLinearMap.flip _ _), add_zero]
  intro v
  show fderiv ℂ (fderiv ℂ τ) y (I • v) (W y) = I • fderiv ℂ (fderiv ℂ τ) y v (W y)
  rw [map_smul, ContinuousLinearMap.smul_apply]
variable {M : Type} [TopologicalSpace M] {c c' c'' : ComplexChart n M} {x : M}
theorem ev (m : x ∈ c.source) (m' : x ∈ c'.source) : ∀ᶠ y in 𝓝 (c x), y ∈ c.target ∧ c.symm y ∈ c'.source :=
  Eventually.and (c.open_target.mem_nhds (c.map_source m)) ((c.tendsto_symm m).eventually (c'.open_source.mem_nhds m'))
theorem transition_eventuallyEq_comp (m : x ∈ c.source) (m' : x ∈ c'.source) (c'' : ComplexChart n M) : c'' ∘ c.symm =ᶠ[𝓝 (c x)] (c'' ∘ c'.symm) ∘ c' ∘ c.symm :=
  (ev m m').mono fun _ h => congrArg c'' (c'.left_inv h.2).symm
theorem transition_apply (m : x ∈ c.source) (c' : ComplexChart n M) : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv m)
theorem transition_deriv_self_eq_id (m : x ∈ c.source) : translateWitt c c (c x) = .id ℝ _ :=
  (EventuallyEq.fderiv_eq (f := id) (c.eventually_right_inverse' m)).trans fderiv_id
variable [ChartedSpace (E n) M]
theorem differentiableAt_transition (h : IsHolomorphicChart c) (h' : IsHolomorphicChart c') (m : x ∈ c.source) (m' : x ∈ c'.source) : DifferentiableAt ℂ (c' ∘ c.symm) (c x) :=
  (DifferentiableAt.comp (c x) ((transition_apply m _).symm ▸ (h' x x ⟨m', mem_chart_source _ x⟩).2) (h x x ⟨m, mem_chart_source _ x⟩).1).congr_of_eventuallyEq
    (transition_eventuallyEq_comp m (mem_chart_source _ x) c')
theorem holomorphic (h : IsHolomorphicChart c) (h' : IsHolomorphicChart c') (m : x ∈ c.source) (m' : x ∈ c'.source) : IsHolomorphicNear (c' ∘ c.symm) (c x) := (ev m m').mono fun y p => by
  have := differentiableAt_transition h h' (c.map_target p.1) p.2
  rwa [c.right_inv p.1] at this
theorem translate_comp_translate (h : IsHolomorphicChart c) (h' : IsHolomorphicChart c') (h'' : IsHolomorphicChart c'') (m : x ∈ c.source) (m' : x ∈ c'.source) (m'' : x ∈ c''.source) :
    translateWitt c' c'' (c' x) ∘L translateWitt c c' (c x) = translateWitt c c'' (c x) := by
  rw [translateWitt, translateWitt, translateWitt, (transition_eventuallyEq_comp m m' c'').fderiv_eq, fderiv_comp (c x) ((transition_apply m c').symm ▸ (differentiableAt_transition h' h'' m' m'').restrictScalars ℝ) ((differentiableAt_transition h h' m m').restrictScalars ℝ), transition_apply m]
theorem fromChartDeriv_comp_toP (p : IsHolomorphicChart (chartAt (E n) x)) (h : IsHolomorphicChart c) (h' : IsHolomorphicChart c') (m : x ∈ c.source) (m' : x ∈ c'.source) : fromChartDeriv c (c x) ∘L toP c' (c' x) = translateWitt c' c (c' x) := by
  rw [fromChartDeriv, toP, c.left_inv m, c'.left_inv m', translate_comp_translate h' p h m' (mem_chart_source _ x) m]

theorem _root_.ProjectiveVarieties2.OperatorModel.chart_forms_differ_by_unit_of_analytic : holomorphicImpliesAnalytic → PotentialUniqueness := by
  intro hDef n Z 𝓦 H
  refine ⟨fun h => ?_, fun h μ μ' ex => ?_⟩
  · have : ∀ x, ∃ (c' : ComplexChart n Z.M) (W' : E n → E n), ∀ c W, 𝓦 c W x → 𝓦 c' W' x := fun x => by
      by_cases q : ∃ c W, 𝓦 c W x
      · obtain ⟨c, W, q⟩ := q
        exact ⟨c, W, fun _ _ _ => q⟩
      · exact ⟨chartAt _ x, 0, fun c W r => absurd ⟨c, W, r⟩ q⟩
    choose k V hk using this
    refine ⟨fun x => toP (k x) (k x x) ∘L fderiv ℝ (V x) (k x x) ∘L fromChartDeriv (k x) (k x x), fun c W x q => ?_⟩
    obtain ⟨p, m, e⟩ := H c W x q
    refine ⟨p, m, (e.and (ev m m)).mono fun y ⟨⟨s, q⟩, t, m₀⟩ => ⟨s, ?_⟩⟩
    obtain ⟨z, m, rfl⟩ : ∃ z ∈ c.source, c z = y := ⟨_, m₀, c.right_inv t⟩
    rw [c.left_inv m] at q
    obtain ⟨p', m', e'⟩ := H _ _ z (hk z c W q)
    have r := lowerPart_fderiv_comp (hDef n _ _ _ (holomorphic p p' m m')) (s.differentiableAt (by simp)) ((transition_apply m (k z)).symm ▸ e'.self_of_nhds.1.differentiableAt (by simp))
      (h c W _ _ z q (hk z c W q)).self_of_nhds
    rw [transition_apply m] at r
    have u : chartEndo (fun x => toP (k x) (k x x) ∘L fderiv ℝ (V x) (k x x) ∘L fromChartDeriv (k x) (k x x)) c (c z) = translateWitt (k z) c (k z z) ∘L fderiv ℝ (V z) (k z z) ∘L translateWitt c (k z) (c z) := by
      rw [chartEndo, c.left_inv m, ← fromChartDeriv_comp_toP (Z.holomorphic z) p p' m m', ← fromChartDeriv_comp_toP (Z.holomorphic z) p' p m' m]
      rfl
    rw [u, antilinear_part_comp_complex_linear (A := translateWitt _ _ _) (isComplexLinear_fderiv (differentiableAt_transition p' p m' m)), show complexLinearPart3 (_ ∘L translateWitt c (k z) (c z)) = translateWitt c (k z) (c z) ∘L _ from r, ← ContinuousLinearMap.comp_assoc,
      translate_comp_translate p p' p m m' m, transition_deriv_self_eq_id m, ContinuousLinearMap.id_comp]
  · choose k V V' l l' q using ex
    refine ⟨fun x => toP (k x) (k x x) ((V x - V' x) (k x x)), fun x => ⟨k x, (l x).1, (l x).2.1, ?_⟩⟩
    have e : chartVector (fun x => toP (k x) (k x x) ((V x - V' x) (k x x))) (k x) =ᶠ[𝓝 (k x x)] V x - V' x :=
      ((H _ _ x (q x)).2.2.and (ev (l x).2.1 (l x).2.1)).mono fun y ⟨⟨_, r⟩, t, m₀⟩ => by
        obtain ⟨z, m, rfl⟩ : ∃ z ∈ (k x).source, k x z = y := ⟨_, m₀, (k x).right_inv t⟩
        rw [(k x).left_inv m] at r
        rw [chartVector, (k x).left_inv m, h _ _ _ _ z (q z) r, ← fromChartDeriv_comp_toP (Z.holomorphic z) (l x).1 (l z).1 m (l z).2.1]
        rfl
    filter_upwards [e.eventuallyEq_nhds, (l x).2.2, (l' x).2.2] with y e a b
    refine ⟨(a.1.sub b.1).congr_of_eventuallyEq e, ?_⟩
    rw [e.fderiv_eq, fderiv_sub (a.1.differentiableAt (by simp)) (b.1.differentiableAt (by simp)), antilinear_part_sub, ← a.2, ← b.2, ← antilinear_part_sub, chartEndo, chartEndo, chartEndo, Pi.sub_apply,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

end chartUnitDifference
end ProjectiveVarieties2.OperatorModel
