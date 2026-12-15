/- Reading edition
Differentiates polynomial evaluations along complex lines to relate tangent directions of
homogeneous projective families, showing local derivative fields transfer between charts
and add compatibly.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework

set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology
open Matrix hiding vec
open scoped ContDiff
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
namespace ProjectiveTangentTransport
variable {n N k d : ℕ} {J : Type}
theorem hasDerivAt_eval_comp2 {γ : ℂ → E N} {γ' : E N} (h : HasDerivAt γ γ' 0) (P : ComplexPolynomial N) : HasDerivAt (fun τ => eval (γ τ) P) (∑ i, eval (γ 0) (pderiv i P) * γ' i) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) c
  | add p q a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X p j a =>
    simp only [map_mul, eval_X]
    refine (a.fun_mul (hasDerivAt_pi.1 h j)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul, pderiv_X, Pi.single_apply, apply_ite (eval (γ 0)), map_zero, mul_ite, ite_mul,
      mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _)
theorem eq_sum_monomials_of_isHomogeneous {P : ComplexPolynomial N} (h : P.IsHomogeneous d) : P = ∑ α ∈ degreeMonomials N d, C (P.coeff α) * monomial α 1 := by
  simp only [C_mul_monomial, mul_one]
  refine P.as_sum.trans (Finset.sum_subset (fun α m => ?_) fun α _ m => by rw [notMem_support_iff.1 m, map_zero])
  have : Finsupp.weight (fun _ => 1) α = d := h (mem_support_iff.1 m)
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at this
  simpa [degreeMonomials] using this
theorem hasDerivAt_line2 (t v : E k) : HasDerivAt (fun τ : ℂ => t + τ • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t
theorem directional_formula {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E k → F} {t : E k} (h : DifferentiableAt ℂ f t) (v : E k) : HasDerivAt (fun τ : ℂ => f (t + τ • v)) (fderiv ℂ f t v) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_line2 t v) (by simp)
theorem eventually_line_mem {O : Set (E k)} (o : IsOpen O) {t : E k} (m : t ∈ O) (v : E k) : ∀ᶠ τ : ℂ in 𝓝 0, t + τ • v ∈ O := (hasDerivAt_line2 t v).continuousAt.eventually_mem (o.mem_nhds (by simpa using m))
theorem tangent_equation_along_line [Fintype J] {a b : ℕ} {U : Set (E k)} {G : E k → J → ComplexPolynomial N} (f : ProjectiveVarieties2.HolomorphicSmoothFamily n d a b U G) {t : E k} (m : t ∈ U) {v : E k} {γ : E k → E N} {γ' : E N}
    (h : HasDerivAt (fun τ : ℂ => γ (t + τ • v)) γ' 0) (c : ∀ᶠ τ : ℂ in 𝓝 0, γ (t + τ • v) ∈ vanishingLocus2 (G (t + τ • v))) (j : J) : dirDerivAt (G t) (γ t) γ' j + eval (γ t) (isVector_sum_elim d G t v j) = 0 := by
  have e := (HasDerivAt.fun_sum fun α (_ : α ∈ degreeMonomials N d) => (directional_formula (f.holo j α t m).differentiableAt v).fun_mul (hasDerivAt_eval_comp2 h (monomial α 1))).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ((c.and (eventually_line_mem f.isOpen m v)).mono fun τ w => by
      have := w.1.2 j
      rw [eq_sum_monomials_of_isHomogeneous (f.form _ w.2 j)] at this
      simpa only [map_sum, map_mul, eval_C] using this))
  simp only [zero_smul, add_zero, Finset.sum_add_distrib] at e
  rw [add_comm, ← e, dirDerivAt, isVector_sum_elim, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun α _ => by rw [eval_monomial, eval_monomial, one_mul]
  conv_lhs => rw [eq_sum_monomials_of_isHomogeneous (f.form t m j)]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem eval_smul_homogeneous8 {P : ComplexPolynomial N} (h : P.IsHomogeneous d) (s : ℂ) (x : E N) : eval (s • x) P = s ^ d * eval x P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m w => ?_
  simp only [eval_monomial, Pi.smul_apply, mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h (mem_support_iff.1 w), Finsupp.weight_apply, Finsupp.sum,
    Pi.one_apply, smul_eq_mul, mul_one]
  ring
theorem defect_sub_scaled_eq_zero {G ξ : J → ComplexPolynomial N} (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (ξ j).IsHomogeneous d) {s : ℂ} (s0 : s ≠ 0) {x Y Y' : E N} (e : ∀ j, dirDerivAt G x Y j + eval x (ξ j) = 0)
    (e' : ∀ j, dirDerivAt G (s • x) Y' j + eval (s • x) (ξ j) = 0) : dirDerivAt G x (s⁻¹ • Y' - Y) = 0 := _root_.funext fun j => by
  rcases d with _ | d
  · rw [dirDerivAt, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 (h j))]
    simp
  replace e := e j
  replace e' := e' j
  simp only [dirDerivAt, eval_smul_homogeneous8 (h j).pderiv, eval_smul_homogeneous8 (h' j), Nat.add_sub_cancel, mul_assoc, ← Finset.mul_sum, pow_succ, ← mul_add, mul_eq_zero, pow_ne_zero d s0, false_or] at e e'
  simp only [dirDerivAt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ s⁻¹, ← Finset.mul_sum, Pi.zero_apply]
  rw [eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left e', mul_neg, inv_mul_cancel_left₀ s0, sub_self]
theorem fderiv_clm_comp_apply (L : E N →L[ℂ] E N) {p : E n → E N} {y : E n} (h : IsConeImmersionAt p y) (w : E n) : fderiv ℂ (fun y => L (p y)) y w = L (fderiv ℂ p y w) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp y h.1.differentiableAt.hasFDerivAt).fderiv w
theorem comp_injective5 {L : E N →L[ℂ] E N} (i : Function.Injective L) {p : E n → E N} {y : E n} (h : IsConeImmersionAt p y) : IsConeImmersionAt (fun y => L (p y)) y :=
  ⟨(L.analyticAt _).comp h.1, fun a w e => h.2 a w (i (by rw [map_add, map_smul, ← fderiv_clm_comp_apply L h, map_zero]; exact e))⟩
theorem span_tangent_transport (fs : pullbackMetricFacts) {p p' Y Y' : E n → E N} {y u : E n} {τ : E n → E n} {s : E n → ℂ} {a : ℂ} (h : IsConeImmersionAt p y) (h' : IsConeImmersionAt p' (τ y)) (hTauAnalytic : AnalyticAt ℂ τ y) (as : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) (e' : Y' (τ y) = s y • (Y y + fderiv ℂ p y u) + a • p y) : tangentProjection2 p' Y' (τ y) = fderiv ℝ τ y (tangentProjection2 p Y y + u) := by
  obtain ⟨-, -, -, -, b, -, -, c⟩ := fs n N p (fun _ => Y y + fderiv ℂ p y u) y h
  rw [(c p' Y' τ s a h' hTauAnalytic as e).2 e', (b _).2 fun w => ?_]
  rw [map_add, add_sub_add_right_eq_sub]
  exact ((fs n N p Y y h).2.2.2.2.1 _).1 rfl w
section
variable {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M] {c : ComplexChart n M} {x : M}
theorem canTransfer_add2 {μ ν : M → E n →L[ℝ] E n} {V W : E n → E n} (a : IsLocalRepresentative ν c V x) (b : IsLocalRepresentative μ c W x) : IsLocalRepresentative (ν + μ) c (V + W) x := ⟨a.1, a.2.1, (a.2.2.and b.2.2).mono fun y h => by
  have e : ∀ A B : E n →L[ℝ] E n, complexLinearPart3 (A + B) = complexLinearPart3 A + complexLinearPart3 B := fun A B => by
    simp only [complexLinearPart3, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, smul_add]
    abel
  refine ⟨h.1.1.add h.2.1, ?_⟩
  rw [fderiv_add (h.1.1.differentiableAt (by simp)) (h.2.1.differentiableAt (by simp)), e, ← h.1.2, ← h.2.2, ← e]
  simp only [chartEndo, Pi.add_apply, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]⟩
theorem loc_eventually {G ξ : J → ComplexPolynomial N} {ε : M → SquareMatrix N} {p Y : E n → E N} (h : Loc G ξ ε c p Y x) : ∀ᶠ x' in 𝓝 x, Loc G ξ ε c p Y x' := by
  filter_upwards [c.open_source.mem_nhds h.2.1.1, (c.continuousAt h.2.1.1).eventually (h.2.1.2.eventually_nhds.and (h.2.2.1.eventually_analyticAt.and h.2.2.2.eventually_nhds))] with x' m w
  exact ⟨h.1, ⟨m, w.1⟩, w.2⟩
end
theorem tangent_transport (fs : pullbackMetricFacts) (pt : liftChartCompatibility) (co : PotentialUniqueness) {G ξ : J → ComplexPolynomial N} (hG : ∀ j, (G j).IsHomogeneous d) {Z : KahlerManifold n} {ε : Z.M → SquareMatrix N} {μ} (v : IsDeformationClass (n := n) d G ξ ε μ)
    (ex : ∀ x, ∃ (c : ComplexChart n Z.M) (p Y : E n → E N), Loc G ξ ε c p Y x) {L : E N →L[ℂ] E N} (i : Function.Injective L) (L' : E N →L[ℂ] E N) : ∃ μ₀, IsGloballyDbarExact (μ₀ - μ) ∧
      ∀ (c : ComplexChart n Z.M) p Y x, Loc G ξ ε c p Y x → IsLocalRepresentative μ₀ c (-tangentProjection2 (fun y => L (p y)) fun y => L' (p y) + L (Y y)) x := by
  have hLocCompat : ∀ (c c' : ComplexChart n Z.M) p Y p' Y' x, Loc G ξ ε c p Y x → Loc G ξ ε c' p' Y' x → (-tangentProjection2 (fun y => L (p' y)) (fun y => L' (p' y) + L (Y' y)) - -tangentProjection2 p' Y') (c' x) =
      translateWitt c c' (c x) ((-tangentProjection2 (fun y => L (p y)) (fun y => L' (p y) + L (Y y)) - -tangentProjection2 p Y) (c x)) := fun c c' p Y p' Y' x h h' => by
    obtain ⟨-, hTauAnalytic, s, as, e⟩ := (pt n N d J _ G ε c c' p p' x).2 ((pt n N d J _ G ε c c p p x).1 h.2.1).1 ((pt n N d J _ G ε c' c p' p x).1 h'.2.1).1
    have q : c' x = (c' ∘ c.symm) (c x) := congrArg c' (c.left_inv h.2.1.1).symm
    have m := h.2.1.2.self_of_nhds
    have m' := h'.2.1.2.self_of_nhds.1
    have z := h'.2.2.2.self_of_nhds
    have e0 : s (c x) ≠ 0 ∧ p' ((c' ∘ c.symm) (c x)) = s (c x) • p (c x) := e.self_of_nhds
    rw [q] at m' z ⊢
    rw [e0.2] at z
    obtain ⟨a, u, w⟩ := (m.2.2.2 _).1 (defect_sub_scaled_eq_zero hG v.1 e0.1 h.2.2.2.self_of_nhds z)
    rw [sub_eq_iff_eq_add, inv_smul_eq_iff₀ e0.1] at w
    simp only [Pi.sub_apply, Pi.neg_apply]
    rw [span_tangent_transport fs (Y := Y) (u := u) (a := s (c x) * a) m.1 m' hTauAnalytic as (e.mono fun _ h => h.2) (by rw [w]; module),
      span_tangent_transport fs (Y := fun y => L' (p y) + L (Y y)) (u := u) (a := s (c x) * a) (comp_injective5 i m.1) (comp_injective5 i m') hTauAnalytic as (e.mono fun _ h => (congrArg L h.2).trans (map_smul _ _ _)) (by
        simp only [w, e0.2, fderiv_clm_comp_apply L m.1, map_smul, map_add]
        module)]
    simp only [translateWitt, map_add, map_sub, map_neg]
    abel
  obtain ⟨a, b⟩ := co n Z (fun c V x => ∃ p Y, Loc G ξ ε c p Y x ∧ V = -tangentProjection2 (fun y => L (p y)) (fun y => L' (p y) + L (Y y)) - -tangentProjection2 p Y) (by
    rintro c _ x ⟨p, Y, h, rfl⟩
    refine ⟨h.1, h.2.1.1, ?_⟩
    filter_upwards [(c.tendsto_symm h.2.1.1).eventually (loc_eventually h), h.2.1.2, h.2.2.1.eventually_analyticAt] with y w m a
    exact ⟨((fs n N _ _ y (comp_injective5 i m.1)).2.2.2.2.2.1 ((((L'.analyticAt _).comp m.1.1).add ((L.analyticAt _).comp a)).contDiffAt.restrict_scalars ℝ)).neg.sub
      ((fs n N p Y y m.1).2.2.2.2.2.1 (a.contDiffAt.restrict_scalars ℝ)).neg, p, Y, w, rfl⟩)
  obtain ⟨ν, hν⟩ := a (by
    rintro c _ c' _ x ⟨p, Y, h, rfl⟩ ⟨p', Y', h', rfl⟩
    refine (Eventually.eventually_nhds ?_).mono fun y w => (differentiableAt_const (0 : E n)).congr_of_eventuallyEq w
    filter_upwards [(c.tendsto_symm h.2.1.1).eventually ((loc_eventually h).and (loc_eventually h')), c.eventually_right_inverse' h.2.1.1] with y w e
    rw [hLocCompat c c' p Y p' Y' _ w.1 w.2, e, sub_self])
  have l : ∀ (c : ComplexChart n Z.M) p Y x, Loc G ξ ε c p Y x → IsLocalRepresentative (ν + μ) c (-tangentProjection2 (fun y => L (p y)) fun y => L' (p y) + L (Y y)) x := fun c p Y x h => by
    simpa only [sub_add_cancel] using canTransfer_add2 (hν c _ x ⟨p, Y, h, rfl⟩) (v.2.2 c p Y x h)
  refine ⟨ν + μ, b ?_ _ _ fun x => ?_, l⟩
  · rintro c _ c' _ x ⟨p, Y, h, rfl⟩ ⟨p', Y', h', rfl⟩
    exact hLocCompat c c' p Y p' Y' x h h'
  obtain ⟨c, p, Y, h⟩ := ex x
  exact ⟨c, _, _, l c p Y x h, v.2.2 c p Y x h, p, Y, h, rfl⟩
end ProjectiveTangentTransport
open ProjectiveTangentTransport in
theorem tangent_field_transport_assembly : pullbackMetricFacts → liftChartCompatibility → localGraphParamExists → graphGivesCharts → PotentialUniqueness → deformationClassProperties → linearChangeGivesIsometry → linearChangeTransportsDeformation := by
  intro fs pt ge gc co _ li n N k d a b J _ U G Z ε weightedColumnBlocks pr G' g t v Z' ε' μ μ' hGraded hLocCompat hg htU hNonzeroLift hv2 hv'
  obtain ⟨Φ, hPhiSpec, sc, hΦ⟩ := li n N d J _ _ Z' (Z t) ε' (ε t) (g t) hNonzeroLift (pr t htU) (hg t htU).1 (hg t htU).2
  let L : SquareMatrix N → E N →L[ℂ] E N := fun A => LinearMap.toContinuousLinearMap A.mulVecLin
  let g' : SquareMatrix N := Matrix.of fun i j => fderiv ℂ (fun y => g y i j) t v
  have ex : ∀ x, ∃ (c : ComplexChart n (Z t).M) (p Y : E n → E N), Loc (G' t) (isVector_sum_elim d G' t v) ε' (pullbackChart Φ c) p Y x ∧
      Loc (G t) (isVector_sum_elim d G t v) (ε t) c (fun y => L (g t) (p y)) (fun y => L g' (p y) + L (g t) (Y y)) (Φ x) := fun x => by
    obtain ⟨z, m, e⟩ := hNonzeroLift.lines.2.le ⟨x, rfl⟩
    obtain ⟨Ω, D, O, l, Λ, P, graphSubgroup, hDom, hOAux, hLocalSpec, l1⟩ := ge n N k d a b J U G' hGraded t htU z m
    obtain ⟨hOpenMem, hRest⟩ := graphSubgroup.hLeftInverse5 t hOAux z ⟨m, hDom⟩ l1
    obtain ⟨A, -, f, -, h⟩ := gc n N k d J G' Ω D O l Λ P graphSubgroup ⟨_, hOpenMem⟩
    obtain ⟨c, rfl, -, h⟩ := h t hOAux hNonzeroLift.form _ ε' hNonzeroLift.lines
    have xs : x ∈ c.source := by
      have := (h _ (c.map_target hOpenMem)).2.1
      rw [c.right_inv hOpenMem, hRest, e] at this
      exact hNonzeroLift.lines.1.injective this ▸ c.map_target hOpenMem
    obtain ⟨c, rfl⟩ : ∃ c', pullbackChart Φ c' = c := ⟨pullbackChart Φ.symm c, OpenPartialHomeomorph.ext _ _ (fun x => by simp [pullbackChart]) (fun x => by simp [pullbackChart]) (by ext; simp [pullbackChart])⟩
    have hc := (hNonzeroLift.holomorphic _).2 fun x m => ⟨_, (h x m).2.2⟩
    have nb := graphSubgroup.opens.2.1.mem_nhds ((pullbackChart Φ c).map_source xs)
    have hMemGraph := graphSubgroup.hAnalytic2 (_, t) ⟨(pullbackChart Φ c).map_source xs, hOAux⟩
    have hAnalytic : AnalyticAt ℂ (fun y => fderiv ℂ P (y, t) (0, v)) (pullbackChart Φ c x) :=
      ((ContinuousLinearMap.apply ℂ (E N) ((0 : E n), v)).analyticAt _).comp (hMemGraph.fderiv.comp₂ analyticAt_id analyticAt_const)
    have hHasDeriv : ∀ y ∈ (pullbackChart Φ c).target, HasDerivAt (fun τ : ℂ => P (y, t + τ • v)) (fderiv ℂ P (y, t) (0, v)) 0 := fun y w =>
      (graphSubgroup.hAnalytic2 (y, t) ⟨w, hOAux⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const _ y).prodMk (hasDerivAt_line2 t v)) (by simp)
    refine ⟨c, fun y => P (y, t), _, ⟨hc, (h x xs).2.2, hAnalytic, mem_of_superset nb fun y w => tangent_equation_along_line hGraded htU (γ := fun t => P (y, t)) (hHasDeriv y w)
      ((eventually_line_mem graphSubgroup.opens.2.2 hOAux v).mono fun τ o => (graphSubgroup.mem y w _ o).1.1)⟩, (hΦ c).1.2 hc, ((hΦ c).2 _ x).1 (h x xs).2.2,
      (((L g').analyticAt _).comp (hMemGraph.comp₂ analyticAt_id analyticAt_const)).add (((L (g t)).analyticAt _).comp hAnalytic), mem_of_superset nb fun y w =>
        tangent_equation_along_line weightedColumnBlocks htU (γ := fun t => g t *ᵥ P (y, t)) (hasDerivAt_pi.2 fun i => ?_) ((eventually_line_mem graphSubgroup.opens.2.2 hOAux v).mono fun τ o => ((hg _ (hLocalSpec o)).2 _).1 (graphSubgroup.mem y w _ o).1.1)⟩
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (directional_formula (hLocCompat i j t htU).differentiableAt v).fun_mul (hasDerivAt_pi.1 (hHasDeriv y w) j)).congr_deriv ?_
    simp only [zero_smul, add_zero, Finset.sum_add_distrib]
    rfl
  obtain ⟨μ₀, hMuSpec, l⟩ := tangent_transport fs pt co hNonzeroLift.form hv' (fun x => (ex x).elim fun c ⟨p, Y, h⟩ => ⟨_, p, Y, h.1⟩) (L := L (g t))
    (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (hg t htU).1))) (L g')
  exact ⟨Φ, μ₀, hPhiSpec, sc, fun x => (ex x).elim fun c ⟨p, Y, h⟩ => ⟨c, _, hv2.2.2 c _ _ _ h.2, l _ p Y x h.1⟩, hMuSpec⟩
end ProjectiveVarieties2.OperatorModel
