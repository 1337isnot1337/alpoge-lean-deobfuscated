/- Reading edition
Proves linearity of the tangent lift and antilinear part, analyticity of lifts with zero
source, and chart transport of local data, assembling existence of global Beltrami
differentials.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework
import P.Varieties.H.HomogeneousPolynomialDerivatives
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped ContDiff
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
namespace cellDecomposition
variable {n N d : ℕ} {J M : Type} [TopologicalSpace M] [ChartedSpace (E n) M] {G ξ compositeMap : J → ComplexPolynomial N} {ε : M → SquareMatrix N} {c c' : ComplexChart n M} {p p' Y Y' : E n → E N} {x : M}
theorem span_vanishing_tangent_smul_add (p Y Y' : E n → E N) (a : ℂ) : tangentProjection2 p (a • Y + Y') = a • tangentProjection2 p Y + tangentProjection2 p Y' := funext fun y => by
  have : (fun l => fubiniStudyForm (p y) ((a • Y + Y') y) (partialDeriv3 p y l)) = a • (fun l => fubiniStudyForm (p y) (Y y) (partialDeriv3 p y l)) + fun l => fubiniStudyForm (p y) (Y' y) (partialDeriv3 p y l) := funext fun l => by
    show fubiniStudyForm (p y) (a • Y y + Y' y) (partialDeriv3 p y l) = a * fubiniStudyForm (p y) (Y y) (partialDeriv3 p y l) + fubiniStudyForm (p y) (Y' y) (partialDeriv3 p y l)
    simp only [fubiniStudyForm, pairing2, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  show tangentProjection2 p (a • Y + Y') y = a • tangentProjection2 p Y y + tangentProjection2 p Y' y
  rw [tangentProjection2, this, Matrix.add_vecMul, Matrix.smul_vecMul]
  rfl
theorem antiPart_smul_add (a : ℂ) (X X' : E n →L[ℝ] E n) : complexLinearPart3 (a • X + X') = a • complexLinearPart3 X + complexLinearPart3 X' := by
  ext u i
  simp [complexLinearPart3, complexStructure3]
  ring
theorem antiPart_eq_zero_of_complexLinear (X : E n →L[ℂ] E n) : complexLinearPart3 (X.restrictScalars ℝ) = 0 := by
  ext u i
  simp [complexLinearPart3, complexStructure3, ← mul_assoc]
theorem loc_smul_add (a : ℂ) (h : Loc G ξ ε c p Y x) (h' : Loc G compositeMap ε c p Y' x) : Loc G (a • ξ + compositeMap) ε c p (a • Y + Y') x := by
  refine ⟨h.1, h.2.1, (h.2.2.1.const_smul (c := a)).add h'.2.2.1, ?_⟩
  filter_upwards [h.2.2.2, h'.2.2.2] with y u v j
  have e : dirDerivAt G (p y) ((a • Y + Y') y) j = a * dirDerivAt G (p y) (Y y) j + dirDerivAt G (p y) (Y' y) j := by
    simp only [dirDerivAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, Pi.add_apply, Pi.smul_apply, map_add, smul_eval]
  linear_combination a * u j + v j
theorem canTransfer_smul_add {μ μ' : M → E n →L[ℝ] E n} {W W' : E n → E n} (a : ℂ) (h : IsLocalRepresentative μ c W x) (h' : IsLocalRepresentative μ' c W' x) : IsLocalRepresentative (a • μ + μ') c (a • W + W') x := by
  refine ⟨h.1, h.2.1, ?_⟩
  filter_upwards [h.2.2, h'.2.2, c.open_target.mem_nhds (c.map_source h.2.1)] with y u v m
  have d1 := u.1.differentiableAt (by simp)
  have d2 := v.1.differentiableAt (by simp)
  have e : chartEndo (a • μ + μ') c y = a • chartEndo μ c y + chartEndo μ' c y := by
    have o : fromChartDeriv c y = _ := (h.1 (c.symm y) (c.symm y) ⟨c.map_target m, mem_chart_source _ _⟩).2.fderiv_restrictScalars ℝ
    refine ContinuousLinearMap.ext fun w => ?_
    show fromChartDeriv c y (a • μ (c.symm y) (toP c y w) + μ' (c.symm y) (toP c y w)) = a • fromChartDeriv c y (μ (c.symm y) (toP c y w)) + fromChartDeriv c y (μ' (c.symm y) (toP c y w))
    rw [o, ContinuousLinearMap.coe_restrictScalars', map_add, map_smul]
  refine ⟨(u.1.const_smul a).add v.1, ?_⟩
  rw [e, antiPart_smul_add, u.2, v.2, ← antiPart_smul_add]
  exact congrArg complexLinearPart3 ((d1.hasFDerivAt.const_smul a).add d2.hasFDerivAt).fderiv.symm
theorem analyticAt_of_loc_zero (f : pullbackMetricFacts) (h : Loc G 0 ε c p Y x) : AnalyticAt ℂ (tangentProjection2 p Y) (c x) := by
  refine ((f n N p Y (c x) h.2.1.2.self_of_nhds.1).2.2.2.2.2.2.1 h.2.2.1).2 ?_
  filter_upwards [h.2.1.2, h.2.2.2] with y u v
  exact (u.2.2.2 _).1 (funext fun j => by simpa using v j)
theorem eventually_loc_and_contDiff (f : pullbackMetricFacts) (t : liftChartCompatibility) (h : Loc G ξ ε c p Y x) : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (-tangentProjection2 p Y) y ∧ Loc G ξ ε c p Y (c.symm y) := by
  filter_upwards [h.2.1.2, ((t n N 0 J M G ε c c p p x).1 h.2.1).2, h.2.2.1.eventually_analyticAt, h.2.2.2.eventually_nhds, c.eventually_right_inverse' h.2.1.1] with y u v a z e
  exact ⟨((f n N p Y y u.1).2.2.2.2.2.1 (a.contDiffAt.restrict_scalars ℝ)).neg, h.1, v, e.symm ▸ a, e.symm ▸ z⟩
theorem move (f : pullbackMetricFacts) (t : liftChartCompatibility) (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) (hc : IsHolomorphicChart c) (hp : IsRegularProjectiveLiftAt G ε c p x) (h : Loc G ξ ε c' p' Y' x) :
    AnalyticAt ℂ (c' ∘ c.symm) (c x) ∧ ∃ Y, Loc G ξ ε c p Y x ∧ ∀ᶠ y in 𝓝 (c x), tangentProjection2 p' Y' (c' (c.symm y)) = translateWitt c c' y (tangentProjection2 p Y y) := by
  obtain ⟨-, hτ, s, hs, e⟩ := (t n N d J M G ε c c' p p' x).2 ((t n N d J M G ε c c p p x).1 hp).1 ((t n N d J M G ε c' c' p' p' x).1 h.2.1).1
  have e0 : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv hp.1)
  have T : Tendsto (c' ∘ c.symm) (𝓝 (c x)) (𝓝 (c' x)) := e0 ▸ hτ.continuousAt.tendsto
  refine ⟨hτ, fun y => (s y)⁻¹ • Y' (c' (c.symm y)), ⟨hc, hp, (hs.inv e.self_of_nhds.1).smul (h.2.2.1.comp_of_eq hτ e0), ?_⟩, ?_⟩
  · filter_upwards [e, T.eventually h.2.2.2] with y u v j
    have w : dirDerivAt G (p' (c' (c.symm y))) (Y' (c' (c.symm y))) j + eval (p' (c' (c.symm y))) (ξ j) = 0 := v j
    rw [u.2, ← smul_inv_smul₀ u.1 (Y' (c' (c.symm y))), dirDerivAt, homogeneous_gradient_scaling (hG j), eval_smul_of_isHomogeneous29 (hξ j), ← mul_add] at w
    exact (mul_eq_zero.1 w).resolve_left (pow_ne_zero _ u.1)
  · filter_upwards [e.eventually_nhds, hp.2, T.eventually h.2.1.2, hτ.eventually_analyticAt, hs.eventually_analyticAt] with y u v w a b
    exact ((f n N p (fun y => (s y)⁻¹ • Y' (c' (c.symm y))) y v.1).2.2.2.2.2.2.2 p' Y' (c' ∘ c.symm) s 0 w.1 a b (u.mono fun z q => q.2)).2
      (by rw [zero_smul, add_zero]; exact (smul_inv_smul₀ u.self_of_nhds.1 _).symm)
theorem ex (f : pullbackMetricFacts) (t : liftChartCompatibility) (co : PotentialUniqueness) {Z : KahlerManifold n} {ε : Z.M → SquareMatrix N} (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d)
    (h : ∀ x, ∃ (c : ComplexChart n Z.M), ∃ p Y, Loc G ξ ε c p Y x) : ∃ μ, IsDeformationClass (n := n) d G ξ ε μ := by
  obtain ⟨μ, hμ⟩ := (co n Z (fun c W x => ∃ p Y, Loc G ξ ε c p Y x ∧ W = -tangentProjection2 p Y) (by
    rintro c _ x ⟨p, Y, l, rfl⟩
    exact ⟨l.1, l.2.1.1, (eventually_loc_and_contDiff f t l).mono fun y u => ⟨u.1, p, Y, u.2, rfl⟩⟩)).1 (by
    rintro c _ c' _ x ⟨p, Y, l, rfl⟩ ⟨p', Y', l', rfl⟩
    obtain ⟨hτ, Y₁, l₁, e⟩ := move f t hG hξ l.1 l.2.1 l'
    have l₂ := loc_smul_add (-1) l₁ l
    rw [neg_one_smul ℂ ξ, neg_add_cancel] at l₂
    have q : (fun y => (-tangentProjection2 p' Y') (c' (c.symm y)) - translateWitt c c' y ((-tangentProjection2 p Y) y)) =ᶠ[𝓝 (c x)] fun y => fderiv ℂ (c' ∘ c.symm) y (tangentProjection2 p ((-1 : ℂ) • Y₁ + Y) y) := by
      filter_upwards [e, hτ.eventually_analyticAt] with y u a
      rw [span_vanishing_tangent_smul_add, neg_one_smul, Pi.add_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, u, translateWitt, a.differentiableAt.fderiv_restrictScalars ℝ,
        ContinuousLinearMap.coe_restrictScalars', map_add, map_neg, map_neg, sub_neg_eq_add]
    filter_upwards [q.eventually_nhds, hτ.fderiv.eventually_analyticAt, (analyticAt_of_loc_zero f l₂).eventually_analyticAt] with y u a b
    exact (a.differentiableAt.clm_apply b.differentiableAt).congr_of_eventuallyEq u)
  refine ⟨μ, hξ, fun c p x hc hp => ?_, fun c p Y x l => hμ c _ x ⟨p, Y, l, rfl⟩⟩
  obtain ⟨c', p', Y', l⟩ := h x
  exact (move f t hG hξ hc hp l).2.imp fun _ u => u.1
end cellDecomposition
open cellDecomposition in
theorem cell_decomposition_from_height_tails : pullbackMetricFacts → liftChartCompatibility → localGraphParamExists → graphGivesCharts → PotentialUniqueness → deformationClassProperties := by
  intro f t ge gc co
  refine ⟨fun n N d J G ξ Z ε h => ⟨ex f t co h.form, ⟨fun j => isHomogeneous_zero _ _ _, fun c p x hc hp => ⟨0, hc, hp, analyticAt_const, .of_forall fun y j => by simp [dirDerivAt]⟩,
    fun c p Y x l => ⟨l.1, l.2.1.1, ?_⟩⟩, fun μ hμ => ?_⟩, fun n N k d a b J _ U G Z ε hF hP s hs v => ?_⟩
  · filter_upwards [eventually_loc_and_contDiff f t l, (analyticAt_of_loc_zero f l).neg.eventually_analyticAt] with y u a
    refine ⟨u.1, ?_⟩
    rw [a.differentiableAt.fderiv_restrictScalars ℝ, antiPart_eq_zero_of_complexLinear]
    simp [chartEndo, complexLinearPart3]
  · have loc : ∀ x, ∃ p Y, Loc G ξ ε (chartAt (E n) x) p Y x := fun x =>
      ((h.holomorphic _).1 (Z.holomorphic x) x (mem_chart_source _ x)).imp fun p hp => hμ.2.1 _ p x (Z.holomorphic x) hp
    refine ⟨fun x => ?_, fun μ' h' => ⟨0, fun x => ?_⟩, fun a compositeMap μ' h' => ⟨fun j => ((homogeneousSubmodule _ ℂ d).smul_mem a (hμ.1 j) : (a • ξ j).IsHomogeneous d).add (h'.1 j),
      fun c p x hc hp => ?_, fun c p Y x l => ?_⟩⟩
    · obtain ⟨p, Y, l⟩ := loc x
      exact ⟨_, _, hμ.2.2 _ p Y x l⟩
    · obtain ⟨p, Y, l⟩ := loc x
      have := canTransfer_smul_add (-1) (h'.2.2 _ p Y x l) (hμ.2.2 _ p Y x l)
      rw [neg_one_smul, neg_one_smul, neg_add_cancel, neg_add_eq_sub] at this
      have e : chartVector (0 : Z.M → E n) (chartAt (E n) x) = 0 := funext fun y => map_zero (fromChartDeriv (chartAt (E n) x) y)
      exact ⟨chartAt (E n) x, e.symm ▸ this⟩
    · obtain ⟨Y, l⟩ := hμ.2.1 c p x hc hp
      obtain ⟨Y', l'⟩ := h'.2.1 c p x hc hp
      exact ⟨_, loc_smul_add a l l'⟩
    · obtain ⟨Y₁, l₁⟩ := hμ.2.1 c p x l.1 l.2.1
      have l₂ := loc_smul_add (-a) l₁ l
      rw [neg_smul a ξ, neg_add_cancel_left] at l₂
      have := canTransfer_smul_add a (hμ.2.2 c p _ x l₁) (h'.2.2 c p _ x l₂)
      rwa [span_vanishing_tangent_smul_add, neg_smul, smul_neg, neg_add, add_neg_cancel_left] at this
  have two : ∀ (c : ComplexChart n (Z s).M) (P : E n × E k → E N) x, IsHolomorphicChart c → IsRegularProjectiveLiftAt (G s) (ε s) c (fun y => P (y, s)) x → AnalyticAt ℂ P (c x, s) →
      (∀ᶠ q in 𝓝 (c x, s), P q ∈ vanishingLocus2 (G q.2)) → Loc (G s) (isVector_sum_elim d G s v) (ε s) c (fun y => P (y, s)) (fun y => fderiv ℂ P (y, s) (0, v)) x := fun c P x hc hp a z => by
    have i : AnalyticAt ℂ (fun y : E n => (y, s)) (c x) := analyticAt_id.prod analyticAt_const
    refine ⟨hc, hp, ((ContinuousLinearMap.apply ℂ (E N) ((0, v) : E n × E k)).analyticAt _).comp (a.fderiv.comp_of_eq i rfl), ?_⟩
    filter_upwards [i.continuousAt.tendsto.eventually a.eventually_analyticAt, i.continuousAt.tendsto.eventually z.eventually_nhds] with y u w j
    exact fderiv_param_eval_eq_zero (G := fun s' => G s' j) (mem_of_superset (hF.isOpen.mem_nhds hs) fun s' m => hF.form s' m j) (fun α => (hF.holo j α s hs).differentiableAt)
      u.differentiableAt (w.mono fun q m => m.2 j) v
  refine ⟨ex f t co (hF.form s hs) (fun j => hom d _) fun x => ?_, two⟩
  obtain ⟨z, hz, e⟩ := (hP s hs).lines.2.le ⟨x, rfl⟩
  obtain ⟨Ω, D, O, l, L, P, graphSubgroup, m1, hRhoInvMul, -, hCanonHeight⟩ := ge n N k d a b J U G hF s hs z hz
  obtain ⟨hMul, hTop⟩ := graphSubgroup.hLeftInverse5 s hRhoInvMul z ⟨hz, m1⟩ hCanonHeight
  obtain ⟨A, -, g, -, q⟩ := gc n N k d J G Ω D O l L P graphSubgroup ⟨_, hMul⟩
  obtain ⟨c, c1, -, c2⟩ := q s hRhoInvMul (hF.form s hs) _ (ε s) (hP s hs).lines
  have hLzTarget : L z ∈ c.target := c1.ge hMul
  have xs : x ∈ c.source := by
    have := (c2 _ (c.map_target hLzTarget)).2.1
    rw [c.right_inv hLzTarget, hTop, e] at this
    exact (hP s hs).lines.1.injective this ▸ c.map_target hLzTarget
  have hMemProd : (c x, s) ∈ D ×ˢ O := ⟨c1.le (c.map_source xs), hRhoInvMul⟩
  exact ⟨c, _, _, two c P x (((hP s hs).holomorphic c).2 fun x' m => ⟨_, (c2 x' m).2.2⟩) (c2 x xs).2.2 (graphSubgroup.hAnalytic2 _ hMemProd)
    (mem_of_superset ((graphSubgroup.opens.2.1.prod graphSubgroup.opens.2.2).mem_nhds hMemProd) fun q m => (graphSubgroup.mem q.1 m.1 q.2 m.2).1.1)⟩
end ProjectiveVarieties2.OperatorModel
