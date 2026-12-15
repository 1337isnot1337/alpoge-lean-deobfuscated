/- Reading edition
Proves that a function holomorphic on an open subset of ℂⁿ is strictly differentiable at
each point, using continuity of its derivative applied to fixed vectors.
-/

module

public import P.AbelianHeights.S.SectionsSeparatingTangentDirections

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Filter Topology Metric

private lemma continuousAt_fderiv_apply {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} {z : Fin n → ℂ} (hV : IsOpen V) (hz : z ∈ V)
    (hf : DifferentiableOn ℂ f V) (y : Fin n → ℂ) :
    ContinuousAt (fun w ↦ fderiv ℂ f w y) z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV z hz
  set ρ : ℝ := ε / 2 with hρ
  have hRhoPos : 0 < ρ := by positivity
  set R : ℝ := ρ / (‖y‖ + 1) with hR
  have hRPos : 0 < R := by positivity
  set F : (Fin n → ℂ) → ℂ → ℂ := fun w s ↦ f (w + s • y)
  have hmem : ∀ w ∈ ball z ρ, ∀ s ∈ ball (0 : ℂ) R, w + s • y ∈ V := by
    intro w hw s hs
    apply hball
    rw [mem_ball] at hw hs ⊢
    rw [dist_zero_right] at hs
    have hy : 0 < ‖y‖ + 1 := by positivity
    have hsy : ‖s • y‖ < ρ := by
      rw [norm_smul]
      calc ‖s‖ * ‖y‖ ≤ ‖s‖ * (‖y‖ + 1) := by gcongr; linarith
        _ < R * (‖y‖ + 1) := by gcongr
        _ = ρ := by rw [hR]; field_simp
    calc dist (w + s • y) z ≤ ‖w - z‖ + ‖s • y‖ := by
          rw [dist_eq_norm]
          calc ‖w + s • y - z‖ = ‖(w - z) + s • y‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
      _ < ρ + ρ := add_lt_add (by rwa [← dist_eq_norm]) hsy
      _ = ε := by rw [hρ]; ring
  have hderiv : ∀ w ∈ ball z ρ, ∀ s ∈ ball (0 : ℂ) R,
      HasDerivAt (F w) (fderiv ℂ f (w + s • y) y) s := by
    intro w hw s hs
    have h1 : HasDerivAt (fun s : ℂ ↦ w + s • y) y s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_add w
    exact ((hf.differentiableAt (hV.mem_nhds (hmem w hw s hs))).hasFDerivAt).comp_hasDerivAt s h1
  have hdiff : ∀ᶠ w in 𝓝 z, DifferentiableOn ℂ (F w) (ball (0 : ℂ) R) := by
    filter_upwards [ball_mem_nhds z hRhoPos] with w hw s hs
    exact (hderiv w hw s hs).differentiableAt.differentiableWithinAt
  have hunif : TendstoLocallyUniformlyOn F (F z) (𝓝 z) (ball (0 : ℂ) R) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro t ht
    have hContAt : ContinuousAt f (z + t • y) :=
      (hf.differentiableAt (hV.mem_nhds (hmem z (mem_ball_self hRhoPos) t ht))).continuousAt
    have hcont : ContinuousAt (fun p : (Fin n → ℂ) × ℂ ↦ f (p.1 + p.2 • y)) (z, t) :=
      hContAt.comp (f := fun p : (Fin n → ℂ) × ℂ ↦ p.1 + p.2 • y) (by fun_prop)
    have hcont' : ContinuousAt (fun p : (Fin n → ℂ) × ℂ ↦ f (z + p.2 • y)) (z, t) :=
      hContAt.comp (f := fun p : (Fin n → ℂ) × ℂ ↦ z + p.2 • y) (by fun_prop)
    have h2 : Tendsto (fun p : (Fin n → ℂ) × ℂ ↦ (F z p.2, F p.1 p.2)) (𝓝 (z, t))
        (𝓝 (f (z + t • y), f (z + t • y))) := hcont'.prodMk_nhds hcont
    refine (h2.mono_left ?_).mono_right (nhds_le_uniformity _)
    rw [nhds_prod_eq]
    exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
  have hlim := (hunif.deriv hdiff isOpen_ball).tendsto_at (mem_ball_self hRPos)
  have hDerivEq : deriv (F z) 0 = fderiv ℂ f z y := by
    simpa using (hderiv z (mem_ball_self hRhoPos) 0 (mem_ball_self hRPos)).deriv
  have heq : (fun w ↦ (deriv ∘ F) w 0) =ᶠ[𝓝 z] fun w ↦ fderiv ℂ f w y := by
    filter_upwards [ball_mem_nhds z hRhoPos] with w hw
    simpa using (hderiv w hw 0 (mem_ball_self hRPos)).deriv
  rw [ContinuousAt, ← hDerivEq]
  exact hlim.congr' heq

theorem holomorphic_hasStrictFDeriv : holomorphicHasStrictFDeriv := by
  intro n f V z hV hz hf
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt ?_ ?_
  · filter_upwards [hV.mem_nhds hz] with w hw
    exact (hf.differentiableAt (hV.mem_nhds hw)).hasFDerivAt
  · exact continuousAt_clm_apply.mpr fun y ↦
      continuousAt_fderiv_apply hV hz hf y

end ArithmeticCore.AbelianHeights2
