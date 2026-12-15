/- Reading edition
Proves an analytic inverse function theorem in finite dimensions and derives analytic
implicit roots of polynomials over multivariate coefficients at simple zeros, where the
derivative is nonzero.
-/

import Mathlib
import P.Siegel.A.AnalyticGeometryInputStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Filter Topology

theorem analytic_inverse_of_fderiv_equiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : E → F) (a : E) (e : E ≃L[ℂ] F) (hf : AnalyticAt ℂ f a)
    (hd : fderiv ℂ f a = (e : E →L[ℂ] F)) :
    ∃ ψ : F → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  have hs : HasStrictFDerivAt f (e : E →L[ℂ] F) a := hd ▸ hf.hasStrictFDerivAt
  obtain ⟨p, hp⟩ := hf
  refine ⟨hs.localInverse f e a, ?_, hs.eventually_left_inverse, hs.eventually_right_inverse⟩
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℂ E F).symm e := by
    rw [← hd, hp.fderiv_eq]; simp
  exact ⟨_, (hs.toOpenPartialHomeomorph f).hasFPowerSeriesAt_symm
    hs.mem_toOpenPartialHomeomorph_source hp h1⟩

theorem analytic_inverse_of_injective_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (f : E → E) (a : E) (hf : AnalyticAt ℂ f a) (hi : Function.Injective (fderiv ℂ f a)) :
    ∃ ψ : E → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let e : E ≃L[ℂ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℂ f a : E →ₗ[ℂ] E) hi).toContinuousLinearEquiv
  exact analytic_inverse_of_fderiv_equiv f a e hf (by ext x; rfl)

theorem inverse_function_theorem_proof : InverseFunctionTheorem2 := by
  intro κ _ φ v hφ hi
  exact analytic_inverse_of_injective_fderiv φ v hφ hi

theorem analyticAt_mvPolynomial_eval4 {d : Type} [Fintype d] (c : MvPolynomial d ℂ) (w : d → ℂ) :
    AnalyticAt ℂ (fun w : d → ℂ => MvPolynomial.eval w c) w := by
  induction c using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun w : d → ℂ => w i) w :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt w
    simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul hi

theorem analyticAt_evalConstraint_pair {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (q : (d → ℂ) × ℂ) :
    AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => polyEvalAt P q.1 q.2) q := by
  have h : (fun q : (d → ℂ) × ℂ => polyEvalAt P q.1 q.2) = fun q =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i := by
    funext q
    simp only [polyEvalAt, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [h]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := q) (Finset.range (P.natDegree + 1))
    (f := fun i (q : (d → ℂ) × ℂ) => MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i)
    (fun i _ => ((analyticAt_mvPolynomial_eval4 (P.coeff i) q.1).comp analyticAt_fst).mul (analyticAt_snd.pow i))
  convert this using 1
  funext q
  simp [Finset.sum_apply]

theorem analytic_implicit_root_proof : ArithmeticComputability := by
  intro d _ P basePoint rootValue h0 h1
  have hEvalAnalytic := analyticAt_evalConstraint_pair P
  have hAnalyticPair : AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => (q.1, polyEvalAt P q.1 q.2)) (basePoint, rootValue) :=
    analyticAt_fst.prod (hEvalAnalytic _)
  have hL := (hEvalAnalytic (basePoint, rootValue)).differentiableAt.hasFDerivAt
  have hPairHasFDerivAt := (hasFDerivAt_fst (𝕜 := ℂ) (p := (basePoint, rootValue))).prodMk hL
  have hcomp : (fderiv ℂ (fun q : (d → ℂ) × ℂ => polyEvalAt P q.1 q.2) (basePoint, rootValue)).comp
      (ContinuousLinearMap.inr ℂ (d → ℂ) ℂ) =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (polyEvalAt (Polynomial.derivative P) basePoint rootValue) := by
    have A := hL.comp rootValue (hasFDerivAt_prodMk_right basePoint rootValue)
    have B := ((Polynomial.map (MvPolynomial.eval basePoint) P).hasDerivAt rootValue).hasFDerivAt
    refine A.unique ?_
    have e1 : ((fun q : (d → ℂ) × ℂ => polyEvalAt P q.1 q.2) ∘ fun y : ℂ => (basePoint, y)) =
        fun y => (Polynomial.map (MvPolynomial.eval basePoint) P).eval y := by
      funext y; rfl
    have e2 : polyEvalAt (Polynomial.derivative P) basePoint rootValue =
        (Polynomial.map (MvPolynomial.eval basePoint) P).derivative.eval rootValue := by
      simp only [polyEvalAt, Polynomial.derivative_map]
    rw [e1, e2]
    exact B
  have hinj : Function.Injective
      (fderiv ℂ (fun q : (d → ℂ) × ℂ => (q.1, polyEvalAt P q.1 q.2)) (basePoint, rootValue)) := by
    rw [hPairHasFDerivAt.fderiv, injective_iff_map_eq_zero]
    intro v hDerivVZero
    have hv1 : v.1 = 0 := congrArg Prod.fst hDerivVZero
    have hEvalDerivVZero : (fderiv ℂ (fun q : (d → ℂ) × ℂ => polyEvalAt P q.1 q.2) (basePoint, rootValue)) v = 0 :=
      congrArg Prod.snd hDerivVZero
    have hv' : v = (0, v.2) := Prod.ext hv1 rfl
    have h3 := congrArg (fun L : ℂ →L[ℂ] ℂ => L v.2) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul] at h3
    rw [← hv', hEvalDerivVZero] at h3
    have h4 : v.2 = 0 := by
      rcases mul_eq_zero.1 h3.symm with h | h
      · exact h
      · exact absurd h h1
    exact Prod.ext hv1 h4
  obtain ⟨ψ, hPsiAnalytic, hleft, hright⟩ := analytic_inverse_of_injective_fderiv _ (basePoint, rootValue) hAnalyticPair hinj
  have hBaseEqImage : ((basePoint, (0 : ℂ)) : (d → ℂ) × ℂ) =
      (fun q : (d → ℂ) × ℂ => (q.1, polyEvalAt P q.1 q.2)) (basePoint, rootValue) := by
    simp [h0]
  have hAnalyticPsi : AnalyticAt ℂ ψ (basePoint, 0) := by rw [hBaseEqImage]; exact hPsiAnalytic
  have hEventuallyRightInverse : ∀ᶠ z in 𝓝 ((basePoint, 0) : (d → ℂ) × ℂ), ((ψ z).1, polyEvalAt P (ψ z).1 (ψ z).2) = z := by
    rw [hBaseEqImage]; exact hright
  have hPairZeroAnalytic : AnalyticAt ℂ (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) basePoint :=
    analyticAt_id.prod analyticAt_const
  refine ⟨fun w => (ψ (w, 0)).2, analyticAt_snd.comp (hAnalyticPsi.comp_of_eq hPairZeroAnalytic rfl), ?_, ?_, ?_⟩
  · have hPsiBase : ψ (basePoint, 0) = (basePoint, rootValue) := by
      rw [hBaseEqImage]; exact hleft.self_of_nhds
    show (ψ (basePoint, 0)).2 = rootValue
    rw [hPsiBase]
  · have ht : Tendsto (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) (𝓝 basePoint) (𝓝 (basePoint, 0)) :=
      hPairZeroAnalytic.continuousAt.tendsto
    filter_upwards [ht.eventually hEventuallyRightInverse] with w hw
    have hw1 : (ψ (w, 0)).1 = w := congrArg Prod.fst hw
    have hEvalPsiZero : polyEvalAt P (ψ (w, 0)).1 (ψ (w, 0)).2 = 0 := congrArg Prod.snd hw
    rw [hw1] at hEvalPsiZero
    exact hEvalPsiZero
  · filter_upwards [hleft] with q hq hPsiEq10
    have hq' : ψ (q.1, 0) = q := by rw [← hPsiEq10]; exact hq
    exact (congrArg Prod.snd hq').symm

end Siegel2.AnalyticUniformization
