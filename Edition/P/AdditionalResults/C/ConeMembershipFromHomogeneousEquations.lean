/- Reading edition
Combines analytic charts, closure properties, and polynomial continuation to characterize
cone membership by homogeneous equations where the selected coordinates are nonzero.
-/

import P.Periods.E.EffectiveThetaConstantLocusCriteria
import P.AdditionalResults.H.HypersurfacesOfProjectedConeClosures
import P.AdditionalResults.C.ClosureFromProjectedHypersurfaces
import P.AdditionalResults.D.DominatedCoordinateHeightComparison

namespace HeightConstants

open MvPolynomial Filter Topology

namespace System

variable {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} {X : System σ ι S B} {χ : γ → ι}

private def scaledValue (X : System σ ι S B) (s : S) (x : ℂ × (σ → ℂ)) : ι → ℂ := x.1 • X.value s x.2

private theorem exists_reduced_chart_preimage {p : ι → ℂ} (hp : p ∈ X.cone2) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ scaledValue X s x = p := by
  obtain ⟨s, ξ, hξ, c, hc, rfl⟩ := hp
  obtain ⟨s', hsReduced, hsSpec, c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', hsReduced), mul_ne_zero hc hc', hsSpec, by rw [scaledValue, h, smul_smul]⟩

private theorem analytic_at_scaled_value (s : S) {x : ℂ × (σ → ℂ)} (hx : x.2 ∈ X.domain) : AnalyticAt ℂ (scaledValue X s) x :=
  analyticAt_fst.smul ((X.analytic_on_nhd s _ hx).comp analyticAt_snd)

private theorem eventually_scaled_value_mem_cone {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0) (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, scaledValue X s z ∈ X.cone2 := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using ⟨s, z.2, h2, z.1, h1, rfl⟩

private theorem exists_analytic_cone_parametrization (hX : X.IsProjectiveImmersion id) (hχ : X.ProperOnDominantCoords χ) :
    ∀ p ∈ X.cone2, ∃ (φ : ℂ × (σ → ℂ) → ι → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.cone2) ∧ ∀ v, fderiv ℂ φ e v = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := exists_reduced_chart_preimage hp
  have hd := X.hSiegel4 hξ
  refine ⟨scaledValue X s, (c, ξ), analytic_at_scaled_value s hd, rfl, eventually_scaled_value_mem_cone hc hd, ?_⟩
  rintro ⟨a, w⟩ hMem
  have hg := (X.analytic_on_nhd s _ hd).differentiableAt.hasFDerivAt
  have hφ := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).smul (hg.comp (c, ξ) hasFDerivAt_snd)
  have hrel : c • fderiv ℂ (X.value s) ξ w + a • X.value s ξ = 0 := by
    rw [show fderiv ℂ (scaledValue X s) (c, ξ) = _ from hφ.fderiv] at hMem
    simpa using hMem
  have hw : w = 0 := hX s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    refine (hasDerivAt_pi.1 (hg.comp_hasDerivAt_of_eq 0 hl (by simp)) l).congr_deriv ?_
    have hc' : c ≠ 0 := hc
    have e : c * fderiv ℂ (X.value s) ξ w l + a * X.value s ξ l = 0 := congrFun hrel l
    rw [id]
    field_simp
    linear_combination e
  obtain ⟨K, -, -, h1, h2⟩ := hχ s 1 one_pos
  have h0 : X.value s ξ ≠ 0 := fun h => h1 ξ (h2 ξ hξ fun _ => by simp [h]) h
  have ha : a = 0 := by simpa [hw, h0] using hrel
  rw [ha, hw, Prod.mk_zero_zero]

private theorem mem_cone_of_closure_of_coords_ne_zero [Finite γ] [Nonempty γ] (hχ : X.ProperOnDominantCoords χ) :
    ∀ p ∈ closure X.cone2, (∀ c, p (χ c) ≠ 0) → p ∈ X.cone2 := by
  intro p hp h0
  obtain ⟨δ, hδ, hNormLt⟩ : ∃ δ > (0 : ℝ), ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := by
    have h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := eventually_all.2 fun c =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using h0 c)
    exact ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin (f := 𝓝[>] 0)).exists.imp fun _ k => ⟨k.2, k.1⟩
  choose K hK hd h1 h2 using fun s => hχ s δ hδ
  choose m hm hBoundOn using fun s => (hK s).exists_forall_le' ((X.analytic_on_nhd s).continuousOn.mono (hd s)).norm
    fun ξ hξ => norm_pos_iff.2 (h1 s ξ hξ)
  have hU : IsOpen ((⋂ c, {q : ι → ℂ | δ * ‖q‖ < ‖q (χ c)‖}) ∩ {q | ‖q‖ < ‖p‖ + 1}) :=
    (isOpen_iInter_of_finite fun c => isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hT : IsCompact (⋃ s, scaledValue X s '' (Metric.closedBall 0 ((‖p‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (analytic_at_scaled_value s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨Set.mem_iInter.2 hNormLt, lt_add_one ‖p‖⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact ⟨s, x.2, hd s hx.2, x.1, left_ne_zero_of_mul (h0 (Classical.arbitrary γ)), rfl⟩
  · rintro q ⟨⟨hqOpen, hqMem⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := exists_reduced_chart_preimage hq
    have hxK := h2 s _ hx fun c => by
      have k : δ * ‖x.1 • X.value s x.2‖ < ‖x.1 * X.value s x.2 (χ c)‖ := Set.mem_iInter.1 hqOpen c
      rw [norm_smul, norm_mul, mul_left_comm] at k
      exact le_of_mul_le_mul_left k.le (norm_pos_iff.2 hc)
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (hBoundOn s _ hxK) (norm_nonneg _)).trans
      ((norm_smul x.1 (X.value s x.2)).ge.trans (le_of_lt hqMem))

private theorem vanishes_on_cone_of_eventually2 (G : MvPolynomial ι ℂ) :
    ∀ p ∈ X.cone2, (∀ᶠ q in 𝓝[X.cone2] p, eval q G = 0) → ∀ q ∈ X.cone2, eval q G = 0 := by
  rintro p hp hG _ ⟨s', ζ, hζ, d, -, rfl⟩
  obtain ⟨s, x, hc, hx, rfl⟩ := exists_reduced_chart_preimage hp
  obtain ⟨ξ, hξ, c, -, h⟩ := X.conjugate s' s ζ hζ
  have hd := X.hSiegel4 hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (scaledValue X s x) G) (Set.univ ×ˢ X.domain) := fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (analytic_at_scaled_value s hx.2)
  rw [h, smul_smul]
  change eval (scaledValue X s (d * c, ξ)) G = 0
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(analytic_at_scaled_value s hd).continuousAt, eventually_scaled_value_mem_cone hc hd⟩).eventually hG)
    (Set.mk_mem_prod (Set.mem_univ (d * c)) hξ)

end System

theorem System.mem_cone_of_homogeneous_relations {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B)
    (hX : X.IsProjectiveImmersion id) {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → ι} (hχ : X.ProperOnDominantCoords χ) {p : ι → ℂ}
    (h₀ : ∀ c, p (χ c) ≠ 0) (hp : ∀ G : MvPolynomial ι ℂ, G.IsHomogeneous (algebraic_dependence_degree B) →
      (∀ q ∈ X.cone2, eval q G = 0) → eval p G = 0) : p ∈ X.cone2 := by
  have ne (c : γ) : ∃ q ∈ X.cone2, q (χ c) ≠ 0 := by
    by_contra h
    push Not at h
    have r : algebraic_dependence_degree B ≠ 0 := mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
    have k := hp (MvPolynomial.X (χ c) ^ algebraic_dependence_degree B) (isHomogeneous_X_pow _ _) fun q hq => by simp [h q hq, r]
    simp [h₀ c] at k
  obtain ⟨w, hw⟩ := exists_projection_with_hypersurfaces (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := algebraic_dependence_degree B) (T := X.cone2) (by
      rintro _ ⟨s, ξ, hξ, c, hc, rfl⟩ d hd
      exact ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, smul_smul _ _ _⟩)
    (exists_analytic_cone_parametrization hX hχ) ne (mem_cone_of_closure_of_coords_ne_zero hχ) vanishes_on_cone_of_eventually2 (homogeneous_linear_image_relation σ ι S B X)
  exact mem_cone_of_closure_of_coords_ne_zero hχ p
    (mem_closure_of_projected_hypersurfaces hw (fun e => h₀ (Classical.arbitrary γ) (congrFun e _)) hp) h₀

end HeightConstants
