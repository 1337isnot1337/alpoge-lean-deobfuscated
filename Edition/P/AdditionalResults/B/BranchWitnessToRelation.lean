/- Reading edition
Shows that an analytic branch witness at a point of the domain makes a relation hold for
the integer coefficient vector at the point's symmetric matrix, provided the relation
holds along the common zero set.
-/

import P.AdditionalResults.A.AnalyticBranchWitnessConstruction
import P.Siegel.T.ThetaDefinabilityImpliesCounting
import P.Siegel.S.SymmetricCoordinatesAndMatrixCalculus

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.C
open Siegel2 Siegel2.AnalyticUniformization Siegel2.Count2 Siegel2.Count2.flagWeightsSatisfy Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem discriminant_condition_of_analytic_arc {N J : Type} {φ : N → Point3 g → ℂ} {cf : J → TensorIndex2 g → Point3 g → ℂ} {Q : (TensorIndex2 g → ℂ) → CoordinateFamily g → Prop}
    (hQ : ∀ d z, (∀ n, φ n z = 0) ∧ (∀ l, ∑ a, d a * cf l a z = 0) → Q d (sym z)) {v : TensorIndex2 g → ℤ} {p : Point3 g}
    (hp : heightSubmodule g ∈ 𝓝 p) (h : HasAnalyticArc φ cf (fun a => v a) p) : IsUniformizerLike Q v (sym p) := by
  obtain ⟨d, ζ, h1, h2, h3, h4, h5, hZetaCondition, h7⟩ := h
  choose H hHMem5 hH using h7
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h2.eventually_analyticAt.and
    (h1.eventually_analyticAt.and (hZetaCondition.and ((eventually_all.2 fun e => eventually_all.2 fun e' => hH e e').and
      (h2.continuousAt.eventually_mem (h3.symm ▸ hp))))))
  have hm : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) r := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr ht
  have hl : ∀ t : ℂ, DifferentiableAt ℂ (fun t : ℂ => (r : ℂ) * t) t := fun t => by fun_prop
  refine ⟨fun t => sym (ζ (r * t)), fun t => d (r * t), fun a b t ht => ?_, fun e t ht => ?_,
    by simp [h3], by simp [h4], ?_, fun e e' => ⟨H e e', hHMem5 e e', fun t ht =>
      (hb _ (hm t ht)).2.2.2.1 e e'⟩, fun t ht => ⟨(hb _ (hm t ht)).2.2.2.2.1, (hb _ (hm t ht)).2.2.2.2.2,
      hQ _ _ (hb _ (hm t ht)).2.2.1⟩⟩
  · exact ((analyticAt_sym_apply (hb _ (hm t ht)).1 a b).differentiableAt.comp t (hl t)).differentiableWithinAt
  · exact ((analyticAt_pi_iff.1 (hb _ (hm t ht)).2.1 e).differentiableAt.comp t (hl t)).differentiableWithinAt
  · by_contra hcon
    apply h5
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    by_contra hNonzero
    refine hcon ⟨s / r, ?_, fun e => hNonzero ?_⟩
    · rw [mem_ball_zero_iff] at hs ⊢
      rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
    · have := sym_injective e
      rwa [mul_zero, h3, mul_div_cancel₀ _ hr0] at this

end GrowthBounds.C
