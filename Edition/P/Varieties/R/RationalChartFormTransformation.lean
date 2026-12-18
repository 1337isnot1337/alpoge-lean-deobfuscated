/- Reading edition
Analyzes quotients of polynomials as analytic functions invariant under scaling and
computes how determinantal chart forms transform under analytic reparametrization by the
Jacobian determinant.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
import P.Varieties.F.FubiniStudyFormAndPullbackMetric
import P.Varieties.P.ProjectiveTangentTransport
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
namespace chartTransform2
variable {m n r N e : ℕ} {f h : ComplexPolynomial N} {x : E N}

def ratioFunction (f h : ComplexPolynomial N) (x : E N) : ℂ := eval x f / eval x h

theorem analyticAt_eval6 (f : ComplexPolynomial N) (x : E N) : AnalyticAt ℂ (fun z => eval z f) x := AnalyticOnNhd.eval_mvPolynomial f _ (Set.mem_univ _)
theorem hAnalytic2 (h0 : eval x h ≠ 0) : AnalyticAt ℂ (ratioFunction f h) x := (analyticAt_eval6 f x).div (analyticAt_eval6 h x) h0

theorem fderiv_ratio_formula (h0 : eval x h ≠ 0) (w : E N) :
    ∑ i, eval x (h * pderiv i f - f * pderiv i h) / eval x h ^ 2 * w i = fderiv ℂ (ratioFunction f h) x w := by
  have d2 := (ProjectiveTangentTransport.hasDerivAt_eval_comp2 (ProjectiveTangentTransport.hasDerivAt_line2 x w) f).fun_div (ProjectiveTangentTransport.hasDerivAt_eval_comp2 (ProjectiveTangentTransport.hasDerivAt_line2 x w) h) (by simpa using h0)
  rw [(ProjectiveTangentTransport.directional_formula (hAnalytic2 h0).differentiableAt w).unique d2]
  simp only [zero_smul, add_zero, map_sub, map_mul]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem directional_formula (L : Fin r × Fin n → E (r * n) →L[ℂ] ℂ) (u : Fin r × Fin n → E (r * n)) :
    (Matrix.of fun a b => L b (u a)).det = (Matrix.of fun a k => u a (finProdFinEquiv k)).det *
      (Matrix.of fun k b => L b (Pi.single (finProdFinEquiv k) 1)).det := by
  rw [← det_mul]
  congr 1
  ext a b
  rw [mul_apply, of_apply]
  conv_lhs => rw [pi_eq_sum_univ' (u a), map_sum, ← finProdFinEquiv.sum_comp]
  simp only [map_smul, smul_eq_mul, of_apply]

section
variable (hf : f.IsHomogeneous e) (hh : h.IsHomogeneous e)
include hf hh
theorem eval_smul_homogeneous8 {t : ℂ} (t0 : t ≠ 0) (x : E N) : ratioFunction f h (t • x) = ratioFunction f h x := by
  rw [ratioFunction, ratioFunction, ProjectiveTangentTransport.eval_smul_homogeneous8 hf, ProjectiveTangentTransport.eval_smul_homogeneous8 hh, mul_div_mul_left _ _ (pow_ne_zero _ t0)]
theorem fderiv_ratio_homogeneous (h0 : eval x h ≠ 0) {t : ℂ} (t0 : t ≠ 0) (a : ℂ) (w : E N) :
    fderiv ℂ (ratioFunction f h) (t • x) (t • (a • x + w)) = fderiv ℂ (ratioFunction f h) x w := by
  have h1 : eval (t • x) h ≠ 0 := by
    rw [ProjectiveTangentTransport.eval_smul_homogeneous8 hh]
    exact mul_ne_zero (pow_ne_zero _ t0) h0
  have e1 : fderiv ℂ (ratioFunction f h) x x = 0 := (ProjectiveTangentTransport.directional_formula (hAnalytic2 h0).differentiableAt x).unique
    ((hasDerivAt_const (0 : ℂ) (ratioFunction f h x)).congr_of_eventuallyEq (by
      filter_upwards [(by fun_prop : ContinuousAt (fun s : ℂ => 1 + s) 0).eventually_ne (y := 0) (by simp)] with s s0
      rw [← eval_smul_homogeneous8 hf hh s0 x, add_smul, one_smul]))
  have e2 := (ProjectiveTangentTransport.directional_formula (hAnalytic2 (f := f) h1).differentiableAt (t • (a • x + w))).unique
    ((ProjectiveTangentTransport.directional_formula (hAnalytic2 (f := f) h0).differentiableAt (a • x + w)).congr_of_eventuallyEq (.of_forall fun s => by
      dsimp only
      rw [smul_comm s t, ← smul_add, eval_smul_homogeneous8 hf hh t0]))
  rw [e2, map_add, map_smul, e1, smul_zero, zero_add]
end

variable {σ : ChartIndexData} {J J' : Type} {G : J → ComplexPolynomial σ.N} {G' : J' → ComplexPolynomial σ.N'} {P : PatchPolynomials σ ℂ} {β : Fin σ.q}

theorem tripleForm_eq_ratio_det {x : E σ.N'} (h0 : eval x (P.h β) ≠ 0) (w : Fin σ.r × Fin σ.n → E σ.N') : P.liftValue (RingHom.id ℂ) β x w =
    ratioFunction (P.u β) (P.h β) x * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
      fderiv ℂ (ratioFunction (P.ψ β b.1 (σ.S β b.1 b.2)) (P.h β)) x (w a)).det :=
  congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun a _ => fderiv_ratio_formula h0 (w a)))

theorem tripleForm_fderiv_det {p : E (σ.r * σ.n) → E σ.N'} {y : E (σ.r * σ.n)} (h0 : eval (p y) (P.h β) ≠ 0)
    (u : Fin σ.r × Fin σ.n → E (σ.r * σ.n)) : P.liftValue (RingHom.id ℂ) β (p y) (fun a => fderiv ℂ p y (u a)) =
      (Matrix.of fun a k => u a (finProdFinEquiv k)).det * P.liftValue (RingHom.id ℂ) β (p y) (pairPartialDeriv p y) := by
  rw [tripleForm_eq_ratio_det h0 (pairPartialDeriv p y), mul_left_comm, tripleForm_eq_ratio_det h0]
  exact congrArg₂ (fun a b : ℂ => a * b) rfl (directional_formula (fun b => fderiv ℂ (ratioFunction (P.ψ β b.1 (σ.S β b.1 b.2)) (P.h β)) (p y) ∘L fderiv ℂ p y) u)

theorem hom (hP : IsCompatiblePatch G G' P) {x : E σ.N'} (h0 : eval x (P.h β) ≠ 0) {t : ℂ} (t0 : t ≠ 0) : eval (t • x) (P.h β) ≠ 0 ∧
    ∀ (a : Fin σ.r × Fin σ.n → ℂ) (w : Fin σ.r × Fin σ.n → E σ.N'),
      P.liftValue (RingHom.id ℂ) β (t • x) (fun i => t • (a i • x + w i)) = P.liftValue (RingHom.id ℂ) β x w := by
  obtain ⟨a1, a2, a3⟩ := hP.hom β
  have h1 : eval (t • x) (P.h β) ≠ 0 := by
    rw [ProjectiveTangentTransport.eval_smul_homogeneous8 a1]
    exact mul_ne_zero (pow_ne_zero _ t0) h0
  refine ⟨h1, fun a w => ?_⟩
  rw [tripleForm_eq_ratio_det h0, tripleForm_eq_ratio_det h1, eval_smul_homogeneous8 a2 a1 t0]
  exact congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun i b => fderiv_ratio_homogeneous ((a3 _).2 _) a1 h0 t0 _ _))

theorem analytic_and_tripleForm_formula {p : E (σ.r * σ.n) → E σ.N'} {y : E (σ.r * σ.n)} (a : AnalyticAt ℂ p y) (h0 : eval (p y) (P.h β) ≠ 0) :
    (∀ i, AnalyticAt ℂ (fun z => P.point2 (RingHom.id ℂ) β (p z) i) y) ∧ P.liftValue (RingHom.id ℂ) β (p y) (pairPartialDeriv p y) =
      eval (p y) (P.u β) / eval (p y) (P.h β) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        partialDeriv3 (fun z => P.point2 (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det := by
  have k : ∀ i, AnalyticAt ℂ (fun z => P.point2 (RingHom.id ℂ) β (p z) i) y := fun i =>
    analyticAt_pi_iff.2 fun j => AnalyticAt.comp (g := ratioFunction (P.ψ β i j) (P.h β)) (hAnalytic2 h0) a
  refine ⟨k, (tripleForm_eq_ratio_det h0 _).trans (congrArg₂ (fun a b : ℂ => a * b) rfl (congrArg det (Matrix.ext fun i b => ?_)))⟩
  exact congrArg (· (Pi.single (finProdFinEquiv i) 1))
    (((hAnalytic2 (f := P.ψ β b.1 (σ.S β b.1 b.2)) h0).differentiableAt.hasFDerivAt.comp y a.differentiableAt.hasFDerivAt).unique
      (hasFDerivAt_pi'.1 (k b.1).differentiableAt.hasFDerivAt (σ.S β b.1 b.2)))

theorem tripleForm_reparam_det (hP : IsCompatiblePatch G G' P) {p p' : E (σ.r * σ.n) → E σ.N'} {τ : E (σ.r * σ.n) → E (σ.r * σ.n)}
    {s : E (σ.r * σ.n) → ℂ} {y : E (σ.r * σ.n)} (a : AnalyticAt ℂ p y) (a' : AnalyticAt ℂ p' (τ y)) (hTauAnalytic : AnalyticAt ℂ τ y)
    (as : AnalyticAt ℂ s y) (q : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (h0 : eval (p y) (P.h β) ≠ 0) :
    eval (p' (τ y)) (P.h β) ≠ 0 ∧ (toMatrix5 (fderiv ℝ τ y)).det * P.liftValue (RingHom.id ℂ) β (p' (τ y)) (pairPartialDeriv p' (τ y)) =
      P.liftValue (RingHom.id ℂ) β (p y) (pairPartialDeriv p y) := by
  obtain ⟨s0, e0⟩ := q.self_of_nhds
  obtain ⟨h1, h2⟩ := hom hP h0 s0
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) ((a'.differentiableAt.hasFDerivAt.comp y hTauAnalytic.differentiableAt.hasFDerivAt).unique
      ((as.differentiableAt.hasFDerivAt.fun_smul a.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        (q.mono fun _ h => h.2)))
  rw [← e0] at h1
  refine ⟨h1, ?_⟩
  rw [← h2 fun i => (s y)⁻¹ * fderiv ℂ s y (Pi.single (finProdFinEquiv i) 1), ← e0, ← det_transpose,
    ← det_submatrix_equiv_self finProdFinEquiv, (hTauAnalytic.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine (tripleForm_fderiv_det h1 fun i => fderiv ℂ τ y (Pi.single (finProdFinEquiv i) 1)).symm.trans (congrArg _ (funext fun i => ?_))
  rw [d, smul_add, smul_smul, mul_inv_cancel_left₀ s0, add_comm]
  rfl

end chartTransform2

open chartTransform2 in
theorem chart_form_transformation_assembly : ProjectiveGeometryInputs → DeterminantFormLaws2 := by
  intro o σ J J' G G' P Z ε hP pj
  have pt := o.commutatorTerm2 (σ.r * σ.n) σ.N' 0 J' Z.M G' ε
  have cl := o.ConeTangentCriterion σ.N' J' G'
  choose Q hQ using fun x : Z.M => (pj.holomorphic _).1 (Z.holomorphic x) x (mem_chart_source _ x)
  refine ⟨?_, fun t x m β w hw => ?_, fun p y β => analytic_and_tripleForm_formula⟩
  · have k := fun x => hP.periodPoints2 ℂ (RingHom.id ℂ) _ ((cl _).1.2 (hQ x).2.self_of_nhds.2.1)
    choose B hB using fun x => (k x).1
    have key : ∀ (c : ComplexChart (σ.r * σ.n) Z.M) p x β, IsRegularProjectiveLiftAt G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
        chartDensity (fun x => P.liftValue (RingHom.id ℂ) (B x) (Q x (chartAt (E (σ.r * σ.n)) x x))
          (pairPartialDeriv (Q x) (chartAt (E (σ.r * σ.n)) x x))) c (c x) = P.liftValue (RingHom.id ℂ) β (p (c x)) (pairPartialDeriv p (c x)) := by
      intro c p x β hp h0
      obtain ⟨-, t, s, hStep, w⟩ := (pt c _ p (Q x) x).2 ((pt c c p p x).1 hp).1 ((pt _ c _ p x).1 (hQ x)).1
      have u := (hQ x).2.self_of_nhds
      have e : (chartAt (E (σ.r * σ.n)) x ∘ c.symm) (c x) = chartAt (E (σ.r * σ.n)) x x := congrArg _ (c.left_inv hp.1)
      obtain ⟨h1, h2⟩ := tripleForm_reparam_det (p' := Q x) hP hp.2.self_of_nhds.1.1 (by rw [e]; exact u.1.1) t hStep w h0
      rw [e] at h1 h2
      rw [chartDensity, toP, c.left_inv hp.1, ← h2]
      exact congrArg₂ (fun a b : ℂ => a * b) rfl ((((k x).2 β h1).2 _ (hB x)).2 _ fun a =>
        ((cl _).2.1 u.2.1 _).2 ((u.2.2.2 _).2 ⟨0, Pi.single (finProdFinEquiv a) 1, by rw [zero_smul, zero_add]; rfl⟩))
    refine ⟨_, fun x => ⟨_, Z.holomorphic x, mem_chart_source _ x, ?_⟩, fun c p x β _ => key c p x β⟩
    have q := hQ x
    have n0 : eval (Q x (chartAt (E (σ.r * σ.n)) x x)) (P.h (B x)) ≠ 0 := hB x
    generalize chartAt (E (σ.r * σ.n)) x = c at q n0 ⊢
    generalize Q x = p at q n0
    generalize B x = β at n0
    have a := q.2.self_of_nhds.1.1
    have f : AnalyticAt ℂ (fun y => ratioFunction (P.u β) (P.h β) (p y) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        partialDeriv3 (fun z => P.point2 (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det) (c x) := by
      refine (AnalyticAt.comp (g := ratioFunction (P.u β) (P.h β)) (hAnalytic2 n0) a).mul ?_
      simp only [det_apply', of_apply]
      exact Finset.analyticAt_fun_sum _ fun π _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ =>
        analyticAt_pi_iff.1 (twistOp.analyticAt_partial_deriv ((analytic_and_tripleForm_formula a n0).1 _) _) _)
    refine (f.congr ?_).eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt
    filter_upwards [((pt c c p p x).1 q).2, (AnalyticAt.comp (g := fun z => eval z (P.h β)) (analyticAt_eval6 _ _) a).continuousAt.eventually_ne n0,
      c.eventually_right_inverse' q.1, q.2] with y r n1 m u
    have t := key c p _ β r (by rw [m]; exact n1)
    rw [m] at t
    exact (t.trans (analytic_and_tripleForm_formula u.1.1 n1).2).symm
  · by_cases h0 : eval x (P.h β) = 0
    · exact mul_eq_zero_of_left (div_eq_zero_iff.2 (.inr h0)) _
    obtain ⟨z, e⟩ := pj.lines.2.ge ⟨x, m, rfl⟩
    have q := hQ z
    have hc := Z.holomorphic z
    generalize chartAt (E (σ.r * σ.n)) z = c at q hc
    generalize Q z = p at q
    have u := q.2.self_of_nhds
    rw [c.left_inv q.1, e] at u
    obtain ⟨a, a0, rfl⟩ := (((cl _).2.2.2.1 u.2.1.1).2.2 x m.1).1 u.2.2.1
    have h1 := (hom hP h0 (inv_ne_zero a0)).1
    rw [inv_smul_smul₀ a0] at h1
    choose b v hWitness using fun i => (u.2.2.2 (w i)).1
      (((((cl _).2.2.2.2 _ pj.form u.2.1).2 a a0).2 _).1 (((cl _).2.1 m _).1 (hw i)))
    have e1 : w = fun i => a • ((a⁻¹ * b i) • p (c z) + fderiv ℂ p (c z) (a⁻¹ • v i)) := funext fun i => by
      rw [hWitness, map_smul, mul_smul, ← smul_add, smul_inv_smul₀ a0]
    rw [e1, (hom hP h1 a0).2, tripleForm_fderiv_det h1, ← t.2 c p z β hc q h1, chartDensity, Pi.zero_apply, mul_zero, mul_zero]

end ProjectiveVarieties2.OperatorModel
