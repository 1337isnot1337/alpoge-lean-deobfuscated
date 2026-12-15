/- Reading edition
Proves that an analytic function algebraic over polynomials on a connected open set
vanishes identically when it vanishes near a point along a generic analytic curve, plus
continuity of polynomial constraint evaluations.
-/

import Mathlib
import P.Siegel.A.AlgebraicFunctionClosureFramework

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

private lemma continuousOn_evalConstraint_comp {d : Type} (R : Polynomial (MvPolynomial d ℂ))
    {D : Set (d → ℂ)} {δ : (d → ℂ) → ℂ} (hδ : ContinuousOn δ D) :
    ContinuousOn (fun w => polyEvalAt R w (δ w)) D := by
  have hsum : (fun w => polyEvalAt R w (δ w)) = fun w => ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval w (R.coeff i) * δ w ^ i := by
    funext w
    simp only [polyEvalAt, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [hsum]
  exact continuousOn_finsetSum _ fun i _ =>
    (MvPolynomial.continuous_eval _).continuousOn.mul (hδ.pow i)

private lemma eq_zero_of_vanishes_on_generic_curve {d : Type} [Fintype d] (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ)
    (a : ℂ → d → ℂ) (u0 : ℂ) (hD : IsOpen D) (hc : IsPreconnected D)
    (han : AnalyticOnNhd ℂ δ D) (hN : isAlgebraicFunction D δ) (hind : isAlgIndependentGerm u0 a)
    (hEventuallyVanish3 : ∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨P, hP0, hP⟩ := hN
  obtain ⟨R, hPR, hR⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP0 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hR
  generalize P.rootMultiplicity 0 = e at hPR
  have hsplit : ∀ w ∈ D, δ w ^ e * polyEvalAt R w (δ w) = 0 := by
    intro w hw
    have hw' := hP w hw
    rw [hPR] at hw'
    simpa [polyEvalAt, Polynomial.map_mul, Polynomial.map_pow] using hw'
  by_contra hNonzero
  have hg : ∀ z ∈ D, polyEvalAt R z (δ z) = 0 := by
    intro z hz
    have hFreqNe : ∃ᶠ w in 𝓝 z, δ w ≠ 0 := by
      intro hPremise
      apply hNonzero
      intro w hw
      have hEventuallyZero : δ =ᶠ[𝓝 z] 0 := hPremise.mono fun x hx => by simpa using hx
      simpa using han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz hEventuallyZero hw
    by_contra hzSpec3
    have hcont : ContinuousAt (fun w => polyEvalAt R w (δ w)) z :=
      (continuousOn_evalConstraint_comp R han.continuousOn).continuousAt (hD.mem_nhds hz)
    obtain ⟨w, ⟨hDeltaNe, hContNe⟩, hwMem⟩ :=
      ((hFreqNe.and_eventually (hcont.eventually_ne hzSpec3)).and_eventually (hD.mem_nhds hz)).exists
    exact hContNe ((mul_eq_zero.mp (hsplit w hwMem)).resolve_left (pow_ne_zero _ hDeltaNe))
  apply hR
  apply hind
  filter_upwards [hEventuallyVanish3] with u hu
  have hgu := hg (a u) hu.1
  rwa [hu.2, polyEvalAt, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hgu

private lemma analyticAt_mvEval {d : Type} [Fintype d] {a : ℂ → d → ℂ} {z : ℂ}
    (ha : AnalyticAt ℂ a z) (P : MvPolynomial d ℂ) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval (a w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (((ContinuousLinearMap.proj i : (d → ℂ) →L[ℂ] ℂ).analyticAt _).comp ha)

theorem noetherian_dimension_theory : hNPos4 := by
  intro d _
  refine ⟨fun D δ a u0 hD hc han hN hind hEventuallyVanish3 => eq_zero_of_vanishes_on_generic_curve D δ a u0 hD hc han hN hind hEventuallyVanish3,
    ?_⟩
  intro Δ a hΔ ha hI u hu P hP
  apply hI
  intro w hw
  have hA : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (a v) P) Δ :=
    fun v hv => analyticAt_mvEval (ha v hv) P
  simpa using hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΔ hu hP hw

end Siegel2.AnalyticUniformization
