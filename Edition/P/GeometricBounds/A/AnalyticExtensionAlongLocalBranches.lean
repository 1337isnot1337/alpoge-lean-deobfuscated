/- Reading edition
Extends algebra evaluations analytically across branch centers, obtains limiting points in
the central fiber, and converts vanishing derivatives into bounds on the order at zero.
-/

import P.GeometricBounds.R.RegularCoverChartsAndLocalBranches
import P.GeometricBounds.P.PlaneCurveChartConstructionAndContinuity

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : WeightedPlaneAndMonicCoefficients k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}
  {β : ℂ} {ι : Type} [Fintype ι] {e : ι → ℕ} {σ : ι → ℂ → ℂ × ℂ} {r : ℝ}

private theorem norm_pow_lt_mem_nhds_zero {n : ℕ} (hn : 0 < n) (hr : 0 < r) : {s : ℂ | ‖s‖ ^ n < r} ∈ 𝓝 (0 : ℂ) :=
  (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa [hn.ne'] using hr)

theorem HasLocalBranchCharts.exists_analytic_extension_at_zero (hE : HasLocalBranchCharts u Δ β e σ r) (H : RegularPlaneModel φ f b u Δ x) (i : ι) (y : B) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G =ᶠ[𝓝[≠] 0] fun s => x (σ i s) y := by
  obtain ⟨⟨hDiff27, -⟩, hRegular⟩ := (H.regular fun z => x z y).1 ⟨y, fun _ _ => rfl⟩
  obtain ⟨ρ, hρ, M, hM⟩ := hRegular β
  have hs := norm_pow_lt_mem_nhds_zero (hE.index_pos i) (lt_min hE.pos hρ)
  have hsub : {s : ℂ | ‖s‖ ^ e i < min r ρ} \ {0} ⊆ puncturedRootDisc (e i) r := fun s h => ⟨h.2, (lt_min_iff.1 h.1).1⟩
  refine ⟨_, (Complex.differentiableOn_update_limUnder_of_bddAbove hs ((hE.hDiff27 _ hDiff27 i).mono hsub)
    ⟨M, ?_⟩).analyticAt hs, ?_⟩
  · rintro _ ⟨s, h, rfl⟩
    obtain ⟨h₁, h₂⟩ := hE.mem i s (hsub h)
    refine hM _ ⟨?_, h₁.2⟩
    rw [h₂, mem_ball_iff_norm, add_sub_cancel_left, norm_pow]
    exact (lt_min_iff.1 h.1).2
  · filter_upwards [self_mem_nhdsWithin] with s h
    exact Function.update_of_ne h _ _

theorem HasLocalBranchCharts.exists_periodPoint_tendsto (hE : HasLocalBranchCharts u Δ β e σ r) (H : RegularPlaneModel φ f b u Δ x) (i : ι) :
    ∃ p ∈ periodPoints2 φ β, ∀ y, Tendsto (fun s => x (σ i s) y) (𝓝[≠] 0) (𝓝 (p y)) := by
  have h : ∀ y, ∃ c, Tendsto (fun s => x (σ i s) y) (𝓝[≠] 0) (𝓝 c) := fun y =>
    let ⟨G, hG, hG'⟩ := hE.exists_analytic_extension_at_zero H i y
    ⟨G 0, hG.continuousAt.continuousWithinAt.tendsto.congr' hG'⟩
  choose p hp using h
  have hc : ∀ c, p (algebraMap ℂ B c) = algebraMap ℂ ℂ c := fun c =>
    tendsto_nhds_unique (hp _) (by simpa only [AlgHom.commutes] using tendsto_const_nhds)
  refine ⟨{ toFun := p
            map_one' := by simpa only [map_one] using hc 1
            map_mul' := fun y z => tendsto_nhds_unique (hp _) (by simpa only [map_mul] using (hp y).mul (hp z))
            map_zero' := by simpa only [map_zero] using hc 0
            map_add' := fun y z => tendsto_nhds_unique (hp _) (by simpa only [map_add] using (hp y).add (hp z))
            commutes' := hc }, tendsto_nhds_unique (hp φ) ?_, hp⟩
  have h₀ : Tendsto (fun s : ℂ => β + s ^ e i) (𝓝[≠] 0) (𝓝 β) := tendsto_nhdsWithin_of_tendsto_nhds
    (Continuous.tendsto' (by fun_prop) _ _ (by simp [(hE.index_pos i).ne']))
  refine h₀.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (norm_pow_lt_mem_nhds_zero (hE.index_pos i) hE.pos)]
    with s h₁ h₂
  obtain ⟨h₃, h₄⟩ := hE.mem i s ⟨h₁, h₂⟩
  rw [(H.point _ h₃).1, h₄]

theorem order_bound_of_derivs_eq_zero {F G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (hF : G =ᶠ[𝓝[≠] 0] F) {n : ℕ}
    (h : ∀ m < n, iteratedDeriv m G 0 = 0) : Count2.orderBoundAtZero F n := by
  obtain ⟨g, hg, hFactor⟩ := (natCast_le_analyticOrderAt hG).1
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hG).2 h)
  refine ⟨‖g 0‖ + 1, ?_⟩
  filter_upwards [hF, nhdsWithin_le_nhds hFactor,
    nhdsWithin_le_nhds (hg.continuousAt.norm.eventually_lt_const (lt_add_one ‖g 0‖))] with s h₁ h₂ h₃
  rw [← h₁, h₂, sub_zero, norm_smul, norm_pow, zpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right h₃.le (by positivity)

end ArithmeticCore.MilnorWood2.LaurentBasics
