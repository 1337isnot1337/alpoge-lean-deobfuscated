/- Reading edition
Shows normal-direction tangent data along analytic lifts into projective varieties is
unique and analytically extendable, then assembles a global extension statement.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework
import P.Varieties.C.CauchyRiemannAndHomogeneousScaling
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped ContDiff
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
namespace analyticLiftExtension
variable {n N d : ℕ} {J : Type} {G ξ : J → ComplexPolynomial N}
theorem ne_zero_of_immersion {p : E n → E N} {y : E n} (h : IsConeImmersionAt p y) : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by rw [z, smul_zero, map_zero, add_zero])).1
theorem projection_affine_combination (fl : pullbackMetricFacts) {p : E n → E N} {y : E n} (h : IsConeImmersionAt p y) (Y Y' : E n → E N) (a b : ℂ) (u : E n) (e : Y' y = b • Y y + a • p y + fderiv ℂ p y u) :
    tangentProjection2 p Y' y = b • tangentProjection2 p Y y + u := by
  refine ((fl n N p Y' y h).2.2.2.2.1 _).2 fun v => ?_
  have k : Y' y - fderiv ℂ p y (b • tangentProjection2 p Y y + u) = b • (Y y - fderiv ℂ p y (tangentProjection2 p Y y)) + a • p y := by
    rw [e, map_add, map_smul, smul_sub]
    abel
  rw [k]
  exact (quotient_formula_smul_add (ne_zero_of_immersion h) _ _ a b).trans (mul_eq_zero_of_right _ (((fl n N p Y y h).2.2.2.2.1 _).1 rfl v))
theorem jacobian_pairing_sub (x u v : E N) (j : J) : dirDerivAt G x (u - v) j = dirDerivAt G x u j - dirDerivAt G x v j := by
  simp only [dirDerivAt, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
variable {Z : KahlerManifold n} {ε : Z.M → SquareMatrix N} {w : Z.M → E n} {f : Z.M → ℂ} {c c' : ComplexChart n Z.M} {p p' : E n → E N} {m : Z.M} {v v' : E N}
variable (G ξ w f c p) in
def T (y : E n) (v : E N) : Prop := (∀ j, dirDerivAt G (p y) v j = eval (p y) (ξ j)) ∧ pairing2 (p y) v = f (c.symm y) * pairing2 (p y) (p y) ∧ tangentProjection2 p (fun _ => v) y = chartVector w c y
theorem eq_of_unique_solution (fl : pullbackMetricFacts) (h : IsRegularProjectiveLiftAt G ε c p m) (t : T G ξ w f c p (c m) v) (t' : T G ξ w f c p (c m) v') : v = v' := by
  obtain ⟨i, -, -, k⟩ := h.2.self_of_nhds
  obtain ⟨a, u, e⟩ := (k (v - v')).1 (_root_.funext fun j => (jacobian_pairing_sub _ _ _ j).trans (sub_eq_zero.2 ((t.1 j).trans (t'.1 j).symm)))
  have s := projection_affine_combination fl i (fun _ => v') (fun _ => v) a 1 u (by rw [one_smul, add_assoc, ← e, add_sub_cancel])
  rw [t.2.2, t'.2.2, one_smul, left_eq_add] at s
  rw [s, map_zero, add_zero] at e
  have q : a * pairing2 (p (c m)) (p (c m)) = 0 := (dotProduct_smul a _ _).symm.trans ((congrArg (pairing2 (p (c m))) e.symm).trans
    ((dotProduct_sub _ _ _).trans (sub_eq_zero.2 (t.2.1.trans t'.2.1.symm))))
  rwa [(mul_eq_zero.1 q).resolve_right (nz (ne_zero_of_immersion i)), zero_smul, sub_eq_zero] at e
theorem graphDefect_smul_eq (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) {x : E N} (a : ℂ) (h : ∀ j, dirDerivAt G x v j = eval x (ξ j)) (j : J) :
    dirDerivAt G (a • x) (a • v) j = eval (a • x) (ξ j) := (hHomogeneousDeriv (hG j) a x v).trans ((congrArg _ (h j)).trans (hom (hξ j) a x).symm)
theorem exists_scale_of_chart_change (fl : pullbackMetricFacts) (pt : liftChartCompatibility) (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) (hc : IsHolomorphicChart c) (h : IsRegularProjectiveLiftAt G ε c p m) (h' : IsRegularProjectiveLiftAt G ε c' p' m)
    (t : T G ξ w f c p (c m) v) : ∃ s : ℂ, p' (c' m) = s • p (c m) ∧ T G ξ w f c' p' (c' m) (s • v) := by
  obtain ⟨-, hPt, s, as, hs⟩ := (pt n N d J Z.M G ε c c' p p' m).2 ((pt n N d J Z.M G ε c c' p p' m).1 h).1 ((pt n N d J Z.M G ε c' c p' p m).1 h').1
  have e : (c' ∘ c.symm) (c m) = c' m := congrArg c' (c.left_inv h.1)
  have q : p' (c' m) = s (c m) • p (c m) := (congrArg p' e).symm.trans hs.self_of_nhds.2
  have k := ((fl n N p (fun _ => v) (c m) h.2.self_of_nhds.1).2.2.2.2.2.2.2 p' (fun _ => s (c m) • v) (c' ∘ c.symm) s 0
    ((congrArg (IsConeImmersionAt p') e).mpr h'.2.self_of_nhds.1) hPt as (hs.mono fun _ k => k.2)).2 (by rw [zero_smul, add_zero])
  refine ⟨s (c m), q, ?_, ?_, ?_⟩
  · rw [q]
    exact graphDefect_smul_eq hG hξ _ t.1
  · have := t.2.1
    rw [c.left_inv h.1] at this
    rw [q, c'.left_inv h'.1]
    exact (dotProduct_smul_smul _ _ _).trans ((congrArg _ this).trans ((mul_left_comm _ _ _).trans (congrArg _ (dotProduct_smul_smul _ _ _).symm)))
  · rw [e, t.2.2] at k
    rw [k]
    simp only [chartVector, fromChartDeriv, translateWitt, c.left_inv h.1, c'.left_inv h'.1]
    exact fderiv_transition_comp _ c c' (mem_chart_source _ m) h.1 (hc m m ⟨h.1, mem_chart_source _ m⟩).2 hPt.differentiableAt _
theorem exists_analytic_tangent_solution (hAnalytic2 : holomorphicImpliesAnalytic) (fl : pullbackMetricFacts) {μ : Z.M → E n →L[ℝ] E n} (pr : IsProjectiveEmbedding d G Z ε) (conjLinearPart : IsDeformationClass d G ξ ε μ) (hc : IsHolomorphicChart c) (h : IsRegularProjectiveLiftAt G ε c p m)
    (hw : ∀ x ∈ c.source, IsLocalRepresentative μ c (chartVector w c) x ∧ ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ l, antiholomorphicPartial l (f ∘ c.symm) (c x) = ∑ j, chartVector w c (c x) j * chartMetric Z.g c (c x) j l) :
    ∃ V, AnalyticAt ℂ V (c m) ∧ ∀ᶠ y in 𝓝 (c m), T G ξ w f c p y (V y) := by
  obtain ⟨Y, L⟩ := conjLinearPart.2.1 c p m hc h
  obtain ⟨H, hH⟩ : ∃ H, H = -tangentProjection2 p Y - chartVector w c := ⟨_, rfl⟩
  have aH : AnalyticAt ℂ H (c m) := hAnalytic2 n _ H _ (((conjLinearPart.2.2 c p Y m L).2.2.and (hw m h.1).1.2.2).mono fun y k => hH ▸
    differentiableAt_sub_of_cauchyRiemann (k.1.1.differentiableAt (by simp)) (k.2.1.differentiableAt (by simp)) fun u =>
      smul_right_injective (E n) (by norm_num : (1 / 2 : ℝ) ≠ 0) (DFunLike.congr_fun (k.1.2.symm.trans k.2.2) u))
  have ap := h.2.self_of_nhds.1.1
  obtain ⟨W, hW⟩ : ∃ W : E n → E N, W = Y + fun z => fderiv ℂ p z (H z) := ⟨_, rfl⟩
  have hWAnalytic : AnalyticAt ℂ W (c m) := hW ▸ L.2.2.1.add (analyticAt_fderiv_apply2 ap aH)
  have hWEq : ∀ y, W y = Y y + fderiv ℂ p y (H y) := congrFun hW
  have hHEq : ∀ y, H y = -tangentProjection2 p Y y - chartVector w c y := congrFun hH
  have hSumAnalytic : AnalyticAt ℂ ((fun z => pairing2 (p z) (W z) / pairing2 (p z) (p z)) + f ∘ c.symm) (c m) := hAnalytic2 n _ _ _ (by
    filter_upwards [h.2, hWAnalytic.eventually_analyticAt, c.open_target.mem_nhds (c.map_source h.1), pr.metric c p m hc h] with y i a o g
    obtain ⟨-, s, q⟩ := hw _ (c.map_target o)
    rw [c.right_inv o] at s q
    refine differentiableAt_add_of_cauchyRiemann (differentiableAt_dotProduct_div i.1.1 a (ne_zero_of_immersion i.1)) (s.differentiableAt (by simp)) fun l => (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℂ) ≠ 0)).1 ((smul_add _ _ _).trans ?_)
    refine (congrArg₂ (· + ·) (((fl n N p W y i.1).2.2.2.2.2.2.1 a).1 l) (q l)).trans ?_
    rw [projection_affine_combination fl i.1 Y W 0 1 (H y) (by rw [hWEq, one_smul, zero_smul, add_zero]), g, hHEq, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [one_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring)
  refine ⟨_, (hSumAnalytic.smul ap).sub hWAnalytic, ?_⟩
  filter_upwards [h.2, L.2.2.2] with y i k
  obtain ⟨a, ha⟩ : ∃ a, a = pairing2 (p y) (W y) / pairing2 (p y) (p y) + f (c.symm y) := ⟨_, rfl⟩
  refine (congrArg (fun a : ℂ => T G ξ w f c p y (a • p y - W y)) ha).mp ⟨fun j => ?_, ?_, ?_⟩
  · rw [show a • p y - W y = a • p y + fderiv ℂ p y (-H y) - Y y by rw [hWEq, map_neg]; abel, jacobian_pairing_sub, (i.2.2.2 _).2 ⟨_, _, rfl⟩, Pi.zero_apply]
    linear_combination -k j
  · have z : pairing2 (p y) (p y) ≠ 0 := nz (ne_zero_of_immersion i.1)
    have : pairing2 (p y) (a • p y - W y) = a * pairing2 (p y) (p y) - pairing2 (p y) (W y) := (dotProduct_sub _ _ _).trans (congrArg (· - _) (dotProduct_smul a _ _))
    rw [this, ha, add_mul, div_mul_cancel₀ _ z, add_sub_cancel_left]
  · rw [projection_affine_combination fl i.1 Y _ a (-1) (-H y) (show a • p y - W y = _ by rw [hWEq, map_neg, neg_one_smul]; abel), hHEq, neg_one_smul]
    abel
variable (G ξ ε w f) in
def S (x v : E N) : Prop := ∃ (c : ComplexChart n Z.M) (p : E n → E N) (m : Z.M) (a : ℂ) (u : E N), a ≠ 0 ∧ IsHolomorphicChart c ∧ IsRegularProjectiveLiftAt G ε c p m ∧ x = a • p (c m) ∧ v = a • u ∧ T G ξ w f c p (c m) u
theorem S.eq_of_unique_solution (fl : pullbackMetricFacts) (pt : liftChartCompatibility) (pr : IsProjectiveEmbedding d G Z ε) (hξ : ∀ j, (ξ j).IsHomogeneous d) {x : E N} (s : S G ξ ε w f x v) (s' : S G ξ ε w f x v') : v = v' := by
  obtain ⟨c, p, m, a, u, a0, hc, h, e, rfl, t⟩ := s
  obtain ⟨c', p', m', a', u', hPrime, -, h', e', rfl, t'⟩ := s'
  have k : ∀ {c : ComplexChart n Z.M} {p m} {a : ℂ}, a ≠ 0 → IsRegularProjectiveLiftAt G ε c p m → projectorMatrix (a • p (c m)) = ε m := fun {c p m a} a0 h =>
    (Matrix.ext fun i j => projEntry_smul_invariant _ a0 i j).trans (h.2.self_of_nhds.2.2.1.trans (congrArg ε (c.left_inv h.1)))
  obtain rfl : m = m' := pr.lines.1.injective ((k a0 h).symm.trans ((congrArg projectorMatrix (e.symm.trans e')).trans (k hPrime h')))
  obtain ⟨s, q, r⟩ := exists_scale_of_chart_change fl pt pr.form hξ hc h h' t
  rw [q, smul_smul, e] at e'
  rw [← analyticLiftExtension.eq_of_unique_solution fl h' r t', smul_smul, smul_left_injective ℂ (ne_zero_of_immersion h.2.self_of_nhds.1) e']
end analyticLiftExtension
open analyticLiftExtension in
theorem analytic_lift_extension_holds : holomorphicImpliesAnalytic → pullbackMetricFacts → liftChartCompatibility → localGraphParamExists → graphGivesCharts → DeformationLiftExistence := by
  intro hAnalytic2 fl pt ge gc n N k d a b J _ U G Z ε hEps projectorMatrix t ht ξ μ w f conjLinearPart hw
  have pr := projectorMatrix t ht
  have cs : ∀ x ∈ vanishingLocus2 (G t), ∀ a : ℂ, a ≠ 0 → a • x ∈ vanishingLocus2 (G t) := fun x h a n => ⟨smul_ne_zero n h.1, fun j => (hom (pr.form j) a x).trans (mul_eq_zero_of_right _ (h.2 j))⟩
  have key : ∀ x ∈ vanishingLocus2 (G t), ∃ F : E N → E N, (∀ i, AnalyticAt ℂ (F · i) x) ∧ ∀ᶠ z in 𝓝 x, z ∈ vanishingLocus2 (G t) → S (G t) ξ (ε t) w f z (F z) := fun x hx => by
    obtain ⟨Ω, D, O, l, L, P, g, hOmegaSpec, hTSpec, -, lx⟩ := ge n N k d a b J U G hEps t ht x hx
    have hGBound := (g.hLeftInverse5 t hTSpec x ⟨hx, hOmegaSpec⟩ lx).1
    obtain ⟨A, -, φ, -, q⟩ := gc n N k d J G Ω D O l L P g ⟨_, hGBound⟩
    obtain ⟨c, rfl, -, r⟩ := q t hTSpec pr.form _ _ pr.lines
    have hc : IsHolomorphicChart c := (pr.holomorphic c).2 fun m o => ⟨_, (r m o).2.2⟩
    obtain ⟨V, hVSpec, hV⟩ := exists_analytic_tangent_solution hAnalytic2 fl pr conjLinearPart hc (r _ (c.map_target hGBound)).2.2 fun m o => hw c m hc o
    rw [c.right_inv hGBound] at hVSpec hV
    obtain ⟨e1, e2, hExt⟩ := analyticLiftExtension.ext l x L lx hVSpec
    refine ⟨_, e1, ?_⟩
    filter_upwards [hExt, e2.eventually (g.opens.1.mem_nhds hOmegaSpec), ((L.continuous.tendsto x).comp e2).eventually hV] with z z0 hDom2 s hz
    obtain ⟨o, e⟩ := g.hLeftInverse5 t hTSpec _ ⟨cs z hz _ (inv_ne_zero z0), hDom2⟩ ((dotProduct_smul _ _ _).trans (inv_mul_cancel₀ z0))
    refine ⟨c, _, _, _, _, z0, hc, (r _ (c.map_target o)).2.2, ?_, rfl, ?_⟩
    · rw [c.right_inv o, e, smul_inv_smul₀ z0]
    · rw [c.right_inv o]
      exact s
  choose! F hFMem15 hF using key
  have sF := fun x hx => (hF x hx).self_of_nhds hx
  refine ⟨fun i x => F x x i, fun i x hx => ⟨_, hFMem15 x hx i, ?_⟩, fun x hx => ⟨fun i s s0 => ?_, fun j => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin, (hF x hx).filter_mono nhdsWithin_le_nhds] with z hz s
    exact congrFun ((sF z hz).eq_of_unique_solution fl pt pr conjLinearPart.1 (s hz)) i
  · obtain ⟨c, p, m, a, u, a0, hc, h, e, e', r⟩ := sF x hx
    exact congrFun ((sF _ (cs x hx s s0)).eq_of_unique_solution fl pt pr conjLinearPart.1 (v' := s • F x x)
      ⟨c, p, m, s * a, u, mul_ne_zero s0 a0, hc, h, (congrArg _ e).trans (smul_smul _ _ _), (congrArg _ e').trans (smul_smul _ _ _), r⟩) i
  · obtain ⟨c, p, m, a, u, -, -, -, e, e', r⟩ := sF x hx
    have := graphDefect_smul_eq pr.form conjLinearPart.1 a r.1 j
    rwa [← e, ← e'] at this
end ProjectiveVarieties2.OperatorModel
