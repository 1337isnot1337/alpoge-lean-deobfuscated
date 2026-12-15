/- Reading edition
Defines the subalgebra of analytic functions algebraic over given coordinates on a domain,
shows it has no zero divisors on connected open sets, and derives a zero-product
principle.
-/

import Mathlib
import P.Siegel.A.AlgebraicFunctionClosureFramework
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

private theorem aeval_subalgebra_apply {X ι : Type} (S : Subalgebra ℂ (X → ℂ)) (f : ι → S)
    (P : MvPolynomial ι ℂ) (x : X) :
    (MvPolynomial.aeval f P : S).1 x = MvPolynomial.eval (fun i => (f i).1 x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private def algebraicFunctionSubalgebra {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : Type}
    (D : Set E) (a : E → d → ℂ) (h0 : hPos13) : Subalgebra ℂ (D → ℂ) where
  carrier := {s | ∃ F : E → ℂ, AnalyticOnNhd ℂ F D ∧ isAlgebraicOver D a F ∧ ∀ w : D, s w = F w}
  mul_mem' := by
    rintro s t ⟨F, hF, hFAdm, hFEquiv⟩ ⟨G, hG, aG, hGEquiv⟩
    exact ⟨fun w => F w * G w, hF.mul hG, ((h0 E d D a).2.2.1 F G hFAdm aG).2,
      fun w => by simp [hFEquiv, hGEquiv]⟩
  add_mem' := by
    rintro s t ⟨F, hF, hFAdm, hFEquiv⟩ ⟨G, hG, aG, hGEquiv⟩
    exact ⟨fun w => F w + G w, hF.add hG, ((h0 E d D a).2.2.1 F G hFAdm aG).1,
      fun w => by simp [hFEquiv, hGEquiv]⟩
  algebraMap_mem' := by
    intro c
    refine ⟨fun _ => c, analyticOnNhd_const, ?_, fun w => rfl⟩
    simpa using (h0 E d D a).2.1 (MvPolynomial.C c)

private theorem noZeroDivisors_algebraicSubalgebra {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d : Type} {D : Set E} (a : E → d → ℂ) (h0 : hPos13) (hD : IsOpen D)
    (hc : IsPreconnected D) : NoZeroDivisors (algebraicFunctionSubalgebra D a h0) := by
  refine ⟨fun {s t} hst => ?_⟩
  by_contra hNonzero
  push Not at hNonzero
  obtain ⟨hs, ht⟩ := hNonzero
  obtain ⟨F, hF, -, hFEquiv⟩ := s.2
  obtain ⟨G, hG, -, hGEquiv⟩ := t.2
  obtain ⟨w0, hw0⟩ : ∃ w : D, F w ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (Subtype.ext (funext fun w => by simp [hFEquiv, h]))
  have hGEventuallyZero : G =ᶠ[𝓝 (w0 : E)] 0 := by
    filter_upwards [(hF w0 w0.2).continuousAt.eventually_ne hw0, hD.mem_nhds w0.2] with w h1 h2
    have hValEq := congrFun (congrArg Subtype.val hst) ⟨w, h2⟩
    simp only [Subalgebra.coe_mul, Pi.mul_apply, hFEquiv, hGEquiv, ZeroMemClass.coe_zero, Pi.zero_apply,
      mul_eq_zero] at hValEq
    exact hValEq.resolve_left h1
  have hGEqOnZero := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc w0.2 hGEventuallyZero
  exact ht (Subtype.ext (funext fun w => by simpa [hGEquiv] using hGEqOnZero w.2))

theorem zero_product_algebraic_proof : algebraicityFromClosure := by
  intro h0 E _ _ d κ D a ξ φ R hD hc ha hξ ⟨w0, hw0, hR⟩ hAssump
  classical
  have hdom := noZeroDivisors_algebraicSubalgebra a h0 hD hc
  let coords : d → algebraicFunctionSubalgebra D a h0 := fun i =>
    ⟨fun w => a w i, fun w => a w i, ha i,
      by simpa using (h0 E d D a).2.1 (MvPolynomial.X i), fun _ => rfl⟩
  let coordPoint : κ → algebraicFunctionSubalgebra D a h0 := fun k =>
    ⟨fun w => ξ w k, fun w => ξ w k, (hξ k).1, (hξ k).2, fun _ => rfl⟩
  let _ : Algebra (MvPolynomial d ℂ) (algebraicFunctionSubalgebra D a h0) :=
    (MvPolynomial.aeval coords).toRingHom.toAlgebra
  let point : D → algebraicFunctionSubalgebra D a h0 →+* ℂ := fun w =>
    (Pi.evalRingHom (fun _ : D => ℂ) w).comp (algebraicFunctionSubalgebra D a h0).val.toRingHom
  have hPointApply : ∀ w x, point w x = x.1 w := fun _ _ => rfl
  have hPointComp : ∀ w, (point w).comp (algebraMap (MvPolynomial d ℂ) _) =
      MvPolynomial.eval (a w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, hPointApply, RingHom.algebraMap_toAlgebra,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_subalgebra_apply _ coords P w
  have hPointAeval : ∀ w, (point w).comp (MvPolynomial.aeval coordPoint).toRingHom =
      MvPolynomial.eval (ξ w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, hPointApply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact aeval_subalgebra_apply _ coordPoint P w
  have hPointMapEval : ∀ (w : D) (p : Polynomial (MvPolynomial d ℂ)) (x : algebraicFunctionSubalgebra D a h0),
      (Polynomial.aeval x p).1 w = polyEvalAt p (a w) (x.1 w) := by
    intro w p x
    rw [← hPointApply, Polynomial.aeval_def, Polynomial.hom_eval₂, hPointComp, polyEvalAt, Polynomial.eval_map,
      hPointApply]
  have : Algebra.IsAlgebraic (MvPolynomial d ℂ) (algebraicFunctionSubalgebra D a h0) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨F, -, ⟨P, hP0, hP⟩, hFEquiv⟩ := x.2
    refine ⟨P, hP0, Subtype.ext (funext fun w => ?_)⟩
    rw [hPointMapEval, hFEquiv]
    exact hP w w.2
  set f := R.map (MvPolynomial.aeval coordPoint).toRingHom with hf
  have hFMap : ∀ w, f.map (point w) = R.map (MvPolynomial.eval (ξ w)) := fun w => by
    rw [hf, Polynomial.map_map, hPointAeval]
  have hfNeZero : f ≠ 0 := by
    intro h
    apply hR
    rw [← hFMap ⟨w0, hw0⟩, h, Polynomial.map_zero]
  obtain ⟨g, hg0, q, hq⟩ := Polynomial.exists_dvd_map_of_isAlgebraic (R := MvPolynomial d ℂ) hfNeZero
  refine ⟨g, hg0, fun w hw => ?_⟩
  have hEvalEq := congrArg (fun p => (p.map (point ⟨w, hw⟩)).eval (φ w)) hq
  simp only [Polynomial.map_map, hPointComp, Polynomial.map_mul, Polynomial.eval_mul, hFMap] at hEvalEq
  rw [polyEvalAt, hEvalEq]
  have := hAssump w hw
  rw [polyEvalAt] at this
  rw [this, zero_mul]

end Siegel2.AnalyticUniformization
