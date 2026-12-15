/- Reading edition
Shows a separable polynomial has nonvanishing derivative at roots where the
discriminant-type element is nonzero, yielding an analytic implicit function describing
matched points locally.
-/

import P.PureShimura.A.AnalyticActionAlgebraicCoverFramework
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace PureShimura2.FunctionalTranscendence
open Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization

private lemma derivative_ne_zero_of_separable {d : Type} (P : Polynomial (MvPolynomial d ℂ))
    (h : MvPolynomial d ℂ) (sep : ∃ u v, u * P + v * Polynomial.derivative P = Polynomial.C h)
    (w : d → ℂ) (y : ℂ) (hw : MvPolynomial.eval w h ≠ 0) (hy : polyEvalAt P w y = 0) :
    polyEvalAt (Polynomial.derivative P) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := sep
  have key := congrArg (fun R => polyEvalAt R w y) huv
  simp only [polyEvalAt, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C] at key hy ⊢
  rw [hy, mul_zero, zero_add] at key
  intro h0
  rw [h0, mul_zero] at key
  exact hw key.symm

theorem matched_implicit_function_proof : LocalSolutionFromImplicit := by
  intro hCNonneg hLocalInverse g m d e _ _ _ U Q baseIndicator q0 hSolution
  classical
  obtain ⟨hh, hOmegaPos, hSolutionAux⟩ := hSolution
  have hDerivative : ∀ j, polyEvalAt (Polynomial.derivative (Q.P j)) baseIndicator (Sum.elim (U.x q0.1) q0.2 j) ≠ 0 :=
    fun j => derivative_ne_zero_of_separable _ _ (Q.sep j) baseIndicator _ hh (hSolutionAux j)
  choose y hAnalytic37 hAtBase _ hTendsto20 using fun j => hCNonneg d (Q.P j) baseIndicator _ (hSolutionAux j) (hDerivative j)
  obtain ⟨f, hf⟩ := U.theta_tangent_eq_zero_of_proportional q0.1 hOmegaPos
  have hAnalyticX : AnalyticAt ℂ U.x q0.1 := U.hAnalytic2 q0.1 hOmegaPos
  have hAnalyticComp : AnalyticAt ℂ (fun v (p : archimedeanSum g) => U.x v (f p)) q0.1 :=
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp hAnalyticX (f p)
  obtain ⟨ψ, hPsiAnalytic, hψφ, -⟩ := hLocalInverse (archimedeanSum g) (fun v p => U.x v (f p)) q0.1 hAnalyticComp hf
  have hBaseEval : (fun w (p : archimedeanSum g) => y (Sum.inl (f p)) w) baseIndicator = fun p => U.x q0.1 (f p) := by
    funext p
    exact hAtBase (Sum.inl (f p))
  refine ⟨fun w => (ψ (fun p => y (Sum.inl (f p)) w), fun k => y (Sum.inr k) w), ?_, ?_, ?_⟩
  · refine AnalyticAt.prod (hPsiAnalytic.comp_of_eq (analyticAt_pi_iff.mpr fun p => hAnalytic37 _) hBaseEval) ?_
    exact analyticAt_pi_iff.mpr fun k => hAnalytic37 _
  · refine Prod.ext ?_ (funext fun k => hAtBase (Sum.inr k))
    show ψ ((fun w (p : archimedeanSum g) => y (Sum.inl (f p)) w) baseIndicator) = q0.1
    rw [hBaseEval]
    exact hψφ.self_of_nhds
  · have hcont : ∀ j, ContinuousAt
        (fun p : (d → ℂ) × StepFiber g e => (p.1, Sum.elim (U.x p.2.1) p.2.2 j)) (baseIndicator, q0) := by
      intro j
      refine continuousAt_fst.prodMk ?_
      cases j with
      | inl i =>
        exact ((analyticAt_pi_iff.mp hAnalyticX i).continuousAt).comp (x := (baseIndicator, q0))
          (f := fun p : (d → ℂ) × StepFiber g e => p.2.1) continuous_snd.fst.continuousAt
      | inr k =>
        exact ((continuous_apply k).comp continuous_snd.snd).continuousAt
    have hroots := Filter.eventually_all.2 fun j => Filter.Tendsto.eventually (hcont j) (hTendsto20 j)
    have hEventually := Filter.Tendsto.eventually (continuous_snd.fst.tendsto (baseIndicator, q0)) hψφ
    filter_upwards [hroots, hEventually] with p hp hPsiEq7 hs
    have key : ∀ j, Sum.elim (U.x p.2.1) p.2.2 j = y j p.1 := fun j => hp j (hs.2.2 j)
    refine Prod.ext ?_ (funext fun k => key (Sum.inr k))
    calc p.2.1 = ψ (fun q => U.x p.2.1 (f q)) := hPsiEq7.symm
      _ = ψ (fun q => y (Sum.inl (f q)) p.1) := by
        congr 1
        funext q
        exact key (Sum.inl (f q))

end PureShimura2.FunctionalTranscendence
