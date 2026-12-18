/- Reading edition
Studies a connection-type form built from logarithmic derivatives of the Hermitian
pairing, proving smoothness and its transformation law under chart changes and rescalings,
toward the existence of a smooth canonical class.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework
set_option autoImplicit false

noncomputable section
open Filter Topology Matrix SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties2.OperatorModel.canonicalClassExists
variable {n N : ℕ} {p₀ p p₀' p' : E n → E N} {φ φ' τ₀ τ : E n → E n} {s₀ s : E n → ℂ} {g : SquareMatrix N} {y : E n}

theorem gram_self_ne_zero {x : E N} (h : x ≠ 0) : pairing2 x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem gram_smul_smul (a b : ℂ) (x z : E N) : pairing2 (a • x) (b • z) = star a * b * pairing2 x z := by
  rw [pairing2, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc, pairing2]
theorem contDiffAt_gram3 (h : ContDiffAt ℝ ∞ p y) (h' : ContDiffAt ℝ ∞ p' y) : ContDiffAt ℝ ∞ (fun z => pairing2 (p z) (p' z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => star (p z i) * p' z i) fun i _ =>
    (Complex.conjCLE.contDiff.contDiffAt.comp y (contDiffAt_pi.1 h i)).mul (contDiffAt_pi.1 h' i)
theorem hasFDerivAt_of_analyticAt2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} (h : AnalyticAt ℂ f y) : HasFDerivAt f (fderiv ℝ f y) y :=
  (h.differentiableAt.restrictScalars ℝ).hasFDerivAt
def normalizedPairing (g : SquareMatrix N) (p₀ p : E n → E N) (φ : E n → E n) (y : E n) : ℂ := pairing2 (g *ᵥ p₀ y) (p (φ y)) * (pairing2 (p₀ y) (p₀ y))⁻¹
def W (g : SquareMatrix N) (p₀ p : E n → E N) (φ : E n → E n) (y : E n) : E n →L[ℝ] ℂ :=
  ∑ j, distancePotential p (φ y) j • (coordProj2 j ∘L fderiv ℝ φ y) - ∑ j, distancePotential p₀ y j • coordProj2 j + -((normalizedPairing g p₀ p φ y)⁻¹ • fderiv ℝ (normalizedPairing g p₀ p φ) y)
theorem ne_zero_of_immersion2 (h : IsConeImmersionAt p y) : p y ≠ 0 := fun o => one_ne_zero (h.2 1 0 (by simp [o])).1
theorem contDiffAt_pairing_ratio (a₀ : IsConeImmersionAt p₀ y) (a : AnalyticAt ℂ p (φ y)) (d : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (normalizedPairing g p₀ p φ) y := by
  have c : ContDiffAt ℝ ∞ p₀ y := a₀.1.contDiffAt.restrict_scalars ℝ
  exact (contDiffAt_gram3 (p := fun z => g *ᵥ p₀ z) (contDiffAt_pi.2 fun i => ContDiffAt.sum (s := Finset.univ) (f := fun j z => g i j * p₀ z j)
    fun j _ => contDiffAt_const.mul (contDiffAt_pi.1 c j))
    ((a.contDiffAt.restrict_scalars ℝ).comp y d)).mul ((contDiffAt_gram3 c c).inv (gram_self_ne_zero (ne_zero_of_immersion2 a₀)))
theorem sum_potential_mul_eq_gram_div (a : AnalyticAt ℂ p y) (v : E n) : ∑ j, distancePotential p y j * v j = pairing2 (p y) (fderiv ℝ p y v) / pairing2 (p y) (p y) := by
  have e : fderiv ℝ p y v = ∑ j, v j • partialDeriv3 p y j := by
    rw [a.differentiableAt.fderiv_restrictScalars ℝ]
    refine (congrArg (fderiv ℂ p y) (pi_eq_sum_univ' v)).trans ?_
    simp only [map_sum, map_smul, partialDeriv3]
  rw [e, pairing2, dotProduct_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl
theorem hWitness (a : IsConeImmersionAt p y) (a' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (u : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : E n) :
    ∑ j, distancePotential p' (τ y) j * fderiv ℝ τ y v j = ∑ j, distancePotential p y j * v j + fderiv ℝ s y v / s y := by
  have k : fderiv ℝ p' (τ y) (fderiv ℝ τ y v) = s y • fderiv ℝ p y v + fderiv ℝ s y v • p y := DFunLike.congr_fun
    (((hasFDerivAt_of_analyticAt2 a').comp y (hasFDerivAt_of_analyticAt2 t)).unique (((hasFDerivAt_of_analyticAt2 u).smul (hasFDerivAt_of_analyticAt2 a.1)).congr_of_eventuallyEq (e.mono fun _ o => o.2))) v
  obtain ⟨s0, w⟩ := e.self_of_nhds
  have := gram_self_ne_zero (ne_zero_of_immersion2 a)
  have := star_ne_zero.2 s0
  rw [sum_potential_mul_eq_gram_div a', sum_potential_mul_eq_gram_div a.1, k, w, show ∀ x b c : E N, pairing2 x (b + c) = pairing2 x b + pairing2 x c from fun _ _ _ => dotProduct_add _ _ _, gram_smul_smul, gram_smul_smul, gram_smul_smul]
  field_simp
theorem connection_form_chart_transform (a₀ : IsConeImmersionAt p₀ y) (a : IsConeImmersionAt p (φ y)) (basisLift : IsConeImmersionAt p₀' (τ₀ y)) (a' : AnalyticAt ℂ p' (φ' (τ₀ y))) (t₀ : AnalyticAt ℂ τ₀ y)
    (t : AnalyticAt ℂ τ (φ y)) (u₀ : AnalyticAt ℂ s₀ y) (u : AnalyticAt ℂ s (φ y)) (d : ContDiffAt ℝ ∞ φ y) (d' : ContDiffAt ℝ ∞ φ' (τ₀ y))
    (e : ∀ᶠ z in 𝓝 y, φ' (τ₀ z) = τ (φ z)) (e₀ : ∀ᶠ z in 𝓝 y, s₀ z ≠ 0 ∧ p₀' (τ₀ z) = s₀ z • p₀ z)
    (e₁ : ∀ᶠ z in 𝓝 (φ y), s z ≠ 0 ∧ p' (τ z) = s z • p z) (r : normalizedPairing g p₀ p φ y ≠ 0) :
    W g p₀' p' φ' (τ₀ y) ∘L fderiv ℝ τ₀ y = W g p₀ p φ y := by
  have hFDeriv : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F} {z}, ContDiffAt ℝ ∞ f z → HasFDerivAt f (fderiv ℝ f z) z :=
    fun h => (h.differentiableAt (by simp)).hasFDerivAt
  have q : ∀ᶠ z in 𝓝 y, s₀ z * normalizedPairing g p₀' p' φ' (τ₀ z) = s (φ z) * normalizedPairing g p₀ p φ z := by
    filter_upwards [e, e₀, d.continuousAt.eventually e₁] with z b c f
    have := c.1
    have := star_ne_zero.2 c.1
    rw [normalizedPairing, normalizedPairing, b, c.2, f.2, mulVec_smul, gram_smul_smul, gram_smul_smul, mul_inv]
    generalize (pairing2 (p₀ z) (p₀ z))⁻¹ = i
    field_simp
  refine ContinuousLinearMap.ext fun v => ?_
  have hChainRule : fderiv ℝ φ' (τ₀ y) (fderiv ℝ τ₀ y v) = fderiv ℝ τ (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((hFDeriv d').comp y (hasFDerivAt_of_analyticAt2 t₀)).unique (((hasFDerivAt_of_analyticAt2 t).comp y (hFDeriv d)).congr_of_eventuallyEq e)) v
  have hProductRule : s₀ y * fderiv ℝ (normalizedPairing g p₀' p' φ') (τ₀ y) (fderiv ℝ τ₀ y v) + normalizedPairing g p₀' p' φ' (τ₀ y) * fderiv ℝ s₀ y v =
      s (φ y) * fderiv ℝ (normalizedPairing g p₀ p φ) y v + normalizedPairing g p₀ p φ y * fderiv ℝ s (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((hasFDerivAt_of_analyticAt2 u₀).mul ((hFDeriv (contDiffAt_pairing_ratio basisLift a' d')).comp y (hasFDerivAt_of_analyticAt2 t₀))).unique
      ((((hasFDerivAt_of_analyticAt2 u).comp y (hFDeriv d)).mul (hFDeriv (contDiffAt_pairing_ratio a₀ a.1 d))).congr_of_eventuallyEq q)) v
  have w := e.self_of_nhds
  have hvBase := hWitness a₀ basisLift.1 t₀ u₀ e₀ v
  have hvShift := hWitness a ((congrArg (AnalyticAt ℂ p') w).mp a') t u e₁ (fderiv ℝ φ y v)
  have n₀ := e₀.self_of_nhds.1
  have n₁ := e₁.self_of_nhds.1
  have hEqDiv := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans q.self_of_nhds)
  have hEqDivSub := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans (eq_sub_of_add_eq hProductRule))
  simp only [W, coordProj2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [hChainRule, w, hvBase, hvShift, hEqDivSub, hEqDiv]
  field_simp
  ring

variable {J M : Type} [TopologicalSpace M] {G : J → ComplexPolynomial N} {ε : M → SquareMatrix N} {c c' : ComplexChart n M} {x : M}
theorem eventually_orthogonal (h : IsRegularProjectiveLiftAt G ε c p x) : ∀ᶠ x' in 𝓝 x, IsRegularProjectiveLiftAt G ε c p x' :=
  (c.open_source.eventually_mem h.1).and ((c.continuousAt h.1).eventually h.2.eventually_nhds)
theorem chart_transition_deriv_comp [ChartedSpace (E n) M] (h : IsHolomorphicChart c) (h' : IsHolomorphicChart c') (m : x ∈ c.source) (m' : x ∈ c'.source) :
    translateWitt (chartAt (E n) x) c' (chartAt (E n) x x) ∘L translateWitt c (chartAt (E n) x) (c x) = fderiv ℝ (c' ∘ c.symm) (c x) := by
  have o := mem_chart_source (E n) x
  have a := ((h' x x ⟨m', o⟩).2.restrictScalars ℝ).hasFDerivAt
  have e : chartAt (E n) x x = (chartAt (E n) x ∘ c.symm) (c x) := congrArg _ (c.left_inv m).symm
  refine (HasFDerivAt.congr_of_eventuallyEq (HasFDerivAt.comp (g := c' ∘ (chartAt (E n) x).symm) (c x) (by rw [← e]; exact a)
    ((h x x ⟨m, o⟩).1.restrictScalars ℝ).hasFDerivAt) ?_).fderiv.symm
  exact ((c.tendsto_symm m).eventually ((chartAt (E n) x).open_source.eventually_mem o)).mono fun z w =>
    congrArg c' ((chartAt (E n) x).left_inv w).symm
end ProjectiveVarieties2.OperatorModel.canonicalClassExists

open ProjectiveVarieties2.OperatorModel.canonicalClassExists in
theorem ProjectiveVarieties2.OperatorModel.smooth_canonical_class_of_facts : ProjectiveVarieties2.OperatorModel.pullbackMetricFacts → ProjectiveVarieties2.OperatorModel.liftChartCompatibility → ProjectiveVarieties2.OperatorModel.EmbeddingRigidity := by
  intro fl pt n N d J G₀ G Z₀ Z ε₀ ε Φ g i₀ i h
  choose c₀ c p₀ p h₀ h₁ q₀ q r contDiffAt_transition using h
  have hChartComp : ∀ {e : ComplexChart n Z₀.M} (e' : ComplexChart n Z.M) {x}, x ∈ e.source → (e' ∘ Φ ∘ e.symm) (e x) = e' (Φ x) := fun {e} e' _ m =>
    congrArg (fun z => e' (Φ z)) (e.left_inv m)
  refine ⟨fun x => W g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) ∘L translateWitt (chartAt (E n) x) (c₀ x) (chartAt (E n) x x), fun x =>
    ⟨c₀ x, c x, distancePotential (p₀ x), distancePotential (p x), fun y => -Complex.log (normalizedPairing g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) y *
      (normalizedPairing g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹), h₀ x, h₁ x, (q₀ x).1, (q x).1,
    (Eventually.and (fl n N _ (p₀ x) _ (q₀ x).2.self_of_nhds.1).2.2.1 (i₀.metric _ _ x (h₀ x) (q₀ x))).mono fun y o => by
      rw [o.2]
      exact o.1,
    (Eventually.and (fl n N _ (p x) _ (q x).2.self_of_nhds.1).2.2.1 (i.metric _ _ _ (h₁ x) (q x))).mono fun y o => by
      rw [o.2]
      exact o.1, ?_⟩⟩
  have t := (c₀ x).tendsto_symm (q₀ x).1
  have hDetNe : normalizedPairing g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) ≠ 0 := by
    rw [normalizedPairing, hChartComp _ (q₀ x).1]
    exact mul_ne_zero (r x) (inv_ne_zero (gram_self_ne_zero (ne_zero_of_immersion2 (q₀ x).2.self_of_nhds.1)))
  have cr := (contDiffAt_pairing_ratio (g := g) (p := p x) (q₀ x).2.self_of_nhds.1 (by rw [hChartComp _ (q₀ x).1]; exact (q x).2.self_of_nhds.1.1)
    (contDiffAt_transition x).self_of_nhds).continuousAt.mul (continuousAt_const (y := (normalizedPairing g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹))
  have m0 : normalizedPairing g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) * (normalizedPairing g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹ ∈
      Complex.slitPlane := by
    rw [mul_inv_cancel₀ hDetNe]
    exact Complex.one_mem_slitPlane
  filter_upwards [(c₀ x).eventually_right_inverse' (q₀ x).1, t.eventually (eventually_orthogonal (q₀ x)),
    t.eventually (Φ.continuous.continuousAt.eventually (eventually_orthogonal (q x))), contDiffAt_transition x,
    cr.eventually (Complex.isOpen_slitPlane.eventually_mem m0)] with y e a b s m
  replace m : normalizedPairing g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) y * (normalizedPairing g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹ ∈ Complex.slitPlane := m
  have r1 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero m)
  have a1 : IsConeImmersionAt (p₀ x) y := (congrArg (IsConeImmersionAt (p₀ x)) e).mp a.2.self_of_nhds.1
  have hLocal := contDiffAt_pairing_ratio (g := g) (p := p x) a1 b.2.self_of_nhds.1.1 s
  refine ⟨(((Complex.contDiffAt_log m).restrict_scalars ℝ).comp y (hLocal.mul contDiffAt_const)).neg, ?_⟩
  have f := ((Complex.hasDerivAt_log m).comp_hasFDerivAt (f := fun z => normalizedPairing g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) z * _) y
    ((hLocal.differentiableAt (by simp)).hasFDerivAt.mul_const _)).neg.fderiv
  rw [smul_smul, mul_inv, inv_mul_cancel_right₀ (inv_ne_zero hDetNe)] at f
  refine Eq.trans ?_ (congrArg (_ + ·) f.symm)
  obtain ⟨-, t₀, s₀, u₀, e₀⟩ := (pt n N d J _ G₀ ε₀ (c₀ x) (c₀ _) (p₀ x) (p₀ _) _).2 ((pt n N d J _ G₀ ε₀ _ (c₀ x) _ (p₀ x) _).1 a).1
    ((pt n N d J _ G₀ ε₀ _ (c₀ x) _ (p₀ x) _).1 (q₀ _)).1
  obtain ⟨-, t₁, s₁, u₁, e₁⟩ := (pt n N d J _ G ε (c x) (c _) (p x) (p _) _).2 ((pt n N d J _ G ε _ (c x) _ (p x) _).1 b).1
    ((pt n N d J _ G ε _ (c x) _ (p x) _).1 (q _)).1
  have k := chart_transition_deriv_comp (h₀ x) (h₀ _) a.1 (q₀ _).1
  have t' := (c₀ x).tendsto_symm a.1
  rw [e] at t₀ u₀ e₀ k t'
  refine ((ContinuousLinearMap.comp_assoc _ _ _).trans (congrArg _ k)).trans (connection_form_chart_transform (τ₀ := c₀ ((c₀ x).symm y) ∘ (c₀ x).symm)
    (φ := c x ∘ Φ ∘ (c₀ x).symm) a1 b.2.self_of_nhds.1 (q₀ _).2.self_of_nhds.1 ?_ t₀ t₁ u₀ u₁ s (contDiffAt_transition _).self_of_nhds ?_ e₀ e₁ r1)
  · exact (congrArg (AnalyticAt ℂ _) (hChartComp _ (q₀ _).1)).mpr (q _).2.self_of_nhds.1.1
  · filter_upwards [t'.eventually (eventually_orthogonal (q₀ _)), t'.eventually (Φ.continuous.continuousAt.eventually (eventually_orthogonal b))] with z v w
    exact (hChartComp _ v.1).trans (congrArg (c ((c₀ x).symm y)) ((c x).left_inv w.1).symm)
