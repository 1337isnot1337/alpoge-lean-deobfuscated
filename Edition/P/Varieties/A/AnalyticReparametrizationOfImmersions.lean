/- Reading edition
Shows that when a map agrees projectively with a nondegenerate analytic immersion after a
continuous reparametrization, both the reparametrization and the scaling factor are
analytic, and related tangent projections are analytic.
-/

import P.Varieties.P.ProjectiveGeometryInputPackage
import P.Varieties.F.FubiniStudyFormAndPullbackMetric
import P.Varieties.P.ProjectorRankOneAndChartLifts
set_option autoImplicit false

noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties2.OperatorModel
namespace AnalyticLiftCriterion
variable {m n N : ℕ} {p : E n → E N} {τ : E m → E n} {q : E m → E N} {y : E m}

theorem analyticAt_of_proportional_immersion (h : IsConeImmersionAt p (τ y)) (hq : AnalyticAt ℂ q y) (q0 : q y ≠ 0) (hTauCont : ContinuousAt τ y)
    (e : ∀ᶠ z in 𝓝 y, ∃ t : ℂ, q z = t • p (τ z)) :
    AnalyticAt ℂ τ y ∧ ∃ s : E m → ℂ, AnalyticAt ℂ s y ∧ ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ q z = s z • p (τ z) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (commutatorTerm2.nz h)
  have c' : ContinuousAt (fun z => p (τ z) i) y := (continuous_apply i).continuousAt.comp (h.1.continuousAt.comp hTauCont)
  obtain ⟨r, hr⟩ : ∃ r : E m → ℂ, r = fun z => q z i / p (τ z) i := ⟨_, rfl⟩
  have rc : ContinuousAt r y := hr ▸ ((continuous_apply i).continuousAt.comp hq.continuousAt).div c' hi
  have hEventuallyEq : ∀ᶠ z in 𝓝 y, r z • p (τ z) = q z := by
    filter_upwards [e, c'.eventually_ne hi] with z ⟨t, ht⟩ n0
    have : r z = t := by
      rw [hr]
      show q z i / _ = t
      rw [ht, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ n0]
    rw [this]
    exact ht.symm
  have hRNe : r y ≠ 0 := fun z => q0 (by rw [← hEventuallyEq.self_of_nhds, z, zero_smul])
  have a := commutatorTerm2.lift (F := fun u : ℂ × E n => u.1 • p u.2) (g := fun z => (r z, τ z))
    (analyticAt_fst.smul (h.1.comp_of_eq analyticAt_snd rfl)) ?_ (rc.prodMk hTauCont) hq hEventuallyEq
  · exact ⟨analyticAt_snd.comp a, r, analyticAt_fst.comp a, (rc.eventually_ne hRNe).and (hEventuallyEq.mono fun _ => Eq.symm)⟩
  intro v hv
  have d := (hasFDerivAt_fst (𝕜 := ℂ) (p := (r y, τ y))).smul
    (HasFDerivAt.comp (r y, τ y) (f := Prod.snd) h.1.differentiableAt.hasFDerivAt hasFDerivAt_snd)
  have := h.2 v.1 (r y • v.2) (by
    rw [map_smul, add_comm]
    exact (congrArg (· v) d.fderiv).symm.trans hv)
  exact Prod.ext this.1 ((smul_eq_zero.1 this.2).resolve_left hRNe)

open twistOp in
theorem analyticAt_tangent_projection (h : IsConeImmersionAt p (τ y)) (hq : AnalyticAt ℂ q y) (hτ : AnalyticAt ℂ τ y)
    (t : ∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), q z = a • p (τ z) + fderiv ℂ p (τ z) u) :
    AnalyticAt ℂ (fun z => tangentProjection2 p (fun _ => q z) (τ z)) y := by
  have hp : AnalyticAt ℂ (fun z => p (τ z)) y := h.1.comp hτ
  let M : E m → SquareMatrix n := fun z => Matrix.of fun j l => quotientDerivFunctional (p (τ y)) (p (τ z)) (partialDeriv3 p (τ y) l) (partialDeriv3 p (τ z) j)
  have hM : ∀ i j, ContDiffAt ℂ ω (M · i j) y := fun i j =>
    contDiffAt_hom_coeff_analytic hp (nz h) (f := fun z => partialDeriv3 p (τ z) i) ((analyticAt_partial_deriv h.1 i).comp hτ) _
  have d : (M y).det ≠ 0 := det_ne_zero7 h
  have a : ContDiffAt ℂ ω (fun z => (fun l => quotientDerivFunctional (p (τ y)) (p (τ z)) (partialDeriv3 p (τ y) l) (q z)) ᵥ* (M z)⁻¹) y :=
    contDiffAt_pi.2 (contDiffAt_vecMul_inv hM d (b := fun z l => quotientDerivFunctional (p (τ y)) (p (τ z)) (partialDeriv3 p (τ y) l) (q z)) fun l => contDiffAt_hom_coeff_analytic hp (nz h) hq _)
  refine a.analyticAt.congr ?_
  filter_upwards [t, hτ.continuousAt.eventually (twistOp.ev h), (contDiffAt_det hM).continuousAt.eventually_ne d,
    (contDiffAt_gram_const_left (p (τ y)) hp).continuousAt.eventually_ne (gram_self_pos (nz h)).ne'] with z ⟨c, u, e⟩ i d r
  refine ((vecMul_inv_eq_iff d _ u).2 (funext fun l => ?_)).trans ((vecMul_inv_eq_iff (det_ne_zero7 i) _ u).2 (funext fun l => ?_)).symm
  · rw [e]
    exact hom_coeff_apply_add_base r _ _ c u
  · show fubiniStudyForm (p (τ z)) (q z) _ = _
    rw [e]
    exact hom_coeff_apply_add_base (gram_self_pos (nz i)).ne' _ _ c u

end AnalyticLiftCriterion

theorem analytic_lift_criterion_holds : pullbackMetricFacts → ProjectiveConeFacts → AnalyticLiftFactorization := fun _ _ _ _ _ _ _ _ _ h hq =>
  ⟨fun hTauCont q0 e => AnalyticLiftCriterion.analyticAt_of_proportional_immersion h hq q0 hTauCont (((hq.continuousAt.eventually_ne q0).and e).mono fun _ a => commutatorTerm2.eq_smul_of_projector_eq a.1 a.2),
    AnalyticLiftCriterion.analyticAt_tangent_projection h hq⟩

end ProjectiveVarieties2.OperatorModel
