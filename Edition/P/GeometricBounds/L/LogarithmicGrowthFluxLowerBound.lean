/- Reading edition
Differentiates circular integrals to obtain a flux lower bound along arbitrarily small
circles from logarithmic growth near a finite point or infinity.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Real

namespace ArithmeticCore.MilnorWood2.Order

private lemma eventually_notMem_finset_punctured (T : Finset ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ T := by
  have h : ((T : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) :=
    (T.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with z hz hzNe19 hzBound3
  exact hz ⟨hzBound3, hzNe19⟩

private lemma hasDerivAt_radial_circle_integral {u : ℂ → ℝ} {ρ r : ℝ}
    (hu : ContDiffOn ℝ 1 u (ball 0 ρ \ {0})) (hr : 0 < r) (hrLt5 : r < ρ) :
    HasDerivAt (fun s : ℝ => ∫ θ in (0 : ℝ)..2 * π, u (circleMap 0 s θ))
      (∫ θ in (0 : ℝ)..2 * π, fderiv ℝ u (circleMap 0 r θ) (exp (θ * I))) r := by
  set δ := min r (ρ - r) / 2 with hδ
  have hm1 : min r (ρ - r) ≤ r := min_le_left _ _
  have hMinLe : min r (ρ - r) ≤ ρ - r := min_le_right _ _
  have hDeltaPos20 : 0 < δ := half_pos (lt_min hr (sub_pos.2 hrLt5))
  have hO : IsOpen (ball (0 : ℂ) ρ \ {0}) := isOpen_ball.sdiff isClosed_singleton
  set K := closedBall (0 : ℂ) (r + δ) ∩ {z | r - δ ≤ ‖z‖} with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hKSub : K ⊆ ball 0 ρ \ {0} := by
    rintro z ⟨hzMem, hz2⟩
    rw [mem_closedBall_zero_iff] at hzMem
    have hzLower : r - δ ≤ ‖z‖ := hz2
    refine ⟨mem_ball_zero_iff.2 (by linarith), fun hz => ?_⟩
    rw [mem_singleton_iff] at hz
    rw [hz, norm_zero] at hzLower
    linarith
  have hmem : ∀ s ∈ ball r δ, ∀ θ, circleMap 0 s θ ∈ K := by
    intro s hs θ
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    have hs0 : 0 < s := by linarith
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [norm_circleMap_zero, abs_of_pos hs0]; linarith
    · show r - δ ≤ ‖circleMap 0 s θ‖
      rw [norm_circleMap_zero, abs_of_pos hs0]; linarith
  have hfc := hu.continuousOn_fderiv_of_isOpen hO le_rfl
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hfc.mono hKSub)
  have hdiff : ∀ z ∈ K, DifferentiableAt ℝ u z := fun z hz =>
    (hu.differentiableOn one_ne_zero z (hKSub hz)).differentiableAt (hO.mem_nhds (hKSub hz))
  have hcont : ∀ s ∈ ball r δ, Continuous fun θ => u (circleMap 0 s θ) := fun s hs =>
    hu.continuousOn.comp_continuous (continuous_circleMap 0 s) fun θ => hKSub (hmem s hs θ)
  have hcont' : Continuous fun θ : ℝ => fderiv ℝ u (circleMap 0 r θ) (exp (θ * I)) :=
    (hfc.comp_continuous (continuous_circleMap 0 r) fun θ =>
      hKSub (hmem r (mem_ball_self hDeltaPos20) θ)).clm_apply (by fun_prop)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (bound := fun _ => B) (F := fun s θ => u (circleMap 0 s θ))
      (F' := fun s θ => fderiv ℝ u (circleMap 0 s θ) (exp (θ * I)))
      (ball_mem_nhds r hDeltaPos20)
      (Filter.eventually_of_mem (ball_mem_nhds r hDeltaPos20) fun s hs => (hcont s hs).aestronglyMeasurable)
      ((hcont r (mem_ball_self hDeltaPos20)).intervalIntegrable _ _)
      hcont'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ _ s hs => ?_)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ s hs => ?_)).2
  · calc ‖fderiv ℝ u (circleMap 0 s θ) (exp (θ * I))‖
          ≤ ‖fderiv ℝ u (circleMap 0 s θ)‖ * ‖exp (θ * I)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ u (circleMap 0 s θ)‖ := by rw [norm_exp_ofReal_mul_I, mul_one]
      _ ≤ B := hB _ (hmem s hs θ)
  · have h1 : HasDerivAt (fun s : ℝ => circleMap 0 s θ) (exp (θ * I)) s := by
      have := ((hasDerivAt_id s).ofReal_comp).mul_const (exp (θ * I))
      simpa [circleMap] using this
    exact (hdiff _ (hmem s hs θ)).hasFDerivAt.comp_hasDerivAt s h1

private lemma frequently_radial_flux_ge {u : ℂ → ℝ} {ρ α C ε : ℝ} (hρ : 0 < ρ)
    (hu : ContDiffOn ℝ 1 u (ball 0 ρ \ {0})) (hε : 0 < ε)
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, u (circleMap 0 r θ) ≤ 2 * α * Real.log r + C) :
    ∃ᶠ r in 𝓝[>] (0 : ℝ), 4 * π * α - ε ≤
      ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ u (circleMap 0 r θ) (circleMap 0 r θ) := by
  set M : ℝ → ℝ := fun s => ∫ θ in (0 : ℝ)..2 * π, u (circleMap 0 s θ) with hM
  set D : ℝ → ℝ := fun s => ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ u (circleMap 0 s θ) (exp (θ * I))
    with hD
  have hIntegral : ∀ s, ∫ θ in (0 : ℝ)..2 * π, fderiv ℝ u (circleMap 0 s θ) (circleMap 0 s θ) =
      s * D s := by
    intro s
    simp only [hD, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hc : circleMap 0 s θ = s • exp (θ * I) := by simp [circleMap, real_smul]
    rw [congrArg (fderiv ℝ u (circleMap 0 s θ)) hc, map_smul, smul_eq_mul]
  have hCircleMem : ∀ s, 0 < s → s < ρ → ∀ θ, circleMap 0 s θ ∈ ball (0 : ℂ) ρ \ {0} :=
    fun s hs hsLt θ => ⟨by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hs]; exact hsLt,
      circleMap_ne_center hs.ne'⟩
  set L := 4 * π * α - ε with hL
  by_contra hneg
  rw [not_frequently] at hneg
  obtain ⟨δ, hδ, hsub⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 ((hb.and hneg).and (Ioo_mem_nhdsGT hρ))
  have hDeltaPos20 : (0 : ℝ) < δ := hδ
  have hderiv : ∀ s ∈ Ioo 0 δ,
      HasDerivAt (fun s => M s - L * Real.log s) (D s - L * s⁻¹) s := fun s hs =>
    (hasDerivAt_radial_circle_integral hu hs.1 (hsub hs).2.2).sub
      ((Real.hasDerivAt_log hs.1.ne').const_mul L)
  have hanti : AntitoneOn (fun s => M s - L * Real.log s) (Ioo 0 δ) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 δ)
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · rw [interior_Ioo]; exact fun s hs => (hderiv s hs).hasDerivWithinAt
    · rw [interior_Ioo]
      intro s hs
      have h1 := (hsub hs).1.2
      rw [hIntegral, not_le] at h1
      have h2 : D s < L * s⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ hs.1]; linarith [mul_comm (D s) s]
      linarith
  have hMBound : ∀ s ∈ Ioo 0 δ, M s ≤ 2 * π * (2 * α * Real.log s + C) := by
    intro s hs
    have hcs : Continuous fun θ => u (circleMap 0 s θ) :=
      hu.continuousOn.comp_continuous (continuous_circleMap 0 s) (hCircleMem s hs.1 (hsub hs).2.2)
    calc M s ≤ ∫ _ in (0 : ℝ)..2 * π, (2 * α * Real.log s + C) :=
          intervalIntegral.integral_mono_on (by positivity) (hcs.intervalIntegrable _ _)
            intervalIntegrable_const fun θ _ => (hsub hs).1.1 θ
      _ = 2 * π * (2 * α * Real.log s + C) := by simp; ring
  set r₀ := δ / 2 with hr₀
  have hrZeroMem : r₀ ∈ Ioo 0 δ := ⟨by positivity, by linarith⟩
  set G := M r₀ - L * Real.log r₀ with hG
  set s := min r₀ (Real.exp ((G - 2 * π * C) / ε - 1)) with hs
  have hs0 : 0 < s := lt_min hrZeroMem.1 (Real.exp_pos _)
  have hsr : s ≤ r₀ := min_le_left _ _
  have hsMem : s ∈ Ioo 0 δ := ⟨hs0, hsr.trans_lt hrZeroMem.2⟩
  have hLogLe : Real.log s ≤ (G - 2 * π * C) / ε - 1 :=
    (Real.log_le_log hs0 (min_le_right _ _)).trans (Real.log_exp _).le
  have hGLe : G ≤ M s - L * Real.log s := hanti hsMem hrZeroMem hsr
  have h3 := hMBound s hsMem
  have h4 : ε * Real.log s ≤ G - 2 * π * C - ε := by
    calc ε * Real.log s ≤ ε * ((G - 2 * π * C) / ε - 1) := mul_le_mul_of_nonneg_left hLogLe hε.le
      _ = G - 2 * π * C - ε := by field_simp
  nlinarith

private lemma frequently_flux_ge_of_chart {S : Finset ℂ} {w : ℂ → ℝ} {β : Option ℂ} {α C ε : ℝ}
    {f f' : ℂ → ℂ} (hw : ContDiffOn ℝ 1 w (↑S)ᶜ) (hε : 0 < ε)
    (hPolar9 : ∀ r θ, punctureCircle β r θ = f (circleMap 0 r θ))
    (hf : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ∉ S ∧ HasDerivAt f (f' z) z ∧ ContDiffAt ℝ 1 f z)
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, w (punctureCircle β r θ) ≤ 2 * α * Real.log r + C) :
    ∃ᶠ r in 𝓝[>] (0 : ℝ), 4 * π * α - ε ≤ punctureCircleIntegral (fun t v => fderiv ℝ w t (-I * v)) β r := by
  obtain ⟨ρ, hρ, hBall⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hf)
  have hLocalProps : ∀ z ∈ ball (0 : ℂ) ρ \ {0},
      f z ∉ S ∧ HasDerivAt f (f' z) z ∧ ContDiffAt ℝ 1 f z :=
    fun z hz => hBall (mem_ball.1 hz.1) hz.2
  have hopen : IsOpen ((S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  have hContDiffImage : ∀ z ∈ ball (0 : ℂ) ρ \ {0}, ContDiffAt ℝ 1 w (f z) := fun z hz =>
    hw.contDiffAt (hopen.mem_nhds (hLocalProps z hz).1)
  have hu : ContDiffOn ℝ 1 (w ∘ f) (ball 0 ρ \ {0}) := fun z hz =>
    ((hContDiffImage z hz).comp z (hLocalProps z hz).2.2).contDiffWithinAt
  have key := frequently_radial_flux_ge hρ hu hε (by simpa only [hPolar9, Function.comp_apply] using hb)
  refine (key.and_eventually (Ioo_mem_nhdsGT hρ)).mono fun r ⟨hr, hr'⟩ => hr.trans_eq ?_
  unfold punctureCircleIntegral
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hc : circleMap 0 r θ ∈ ball (0 : ℂ) ρ \ {0} :=
    ⟨by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr'.1]; exact hr'.2,
      circleMap_ne_center hr'.1.ne'⟩
  have hfd := (hLocalProps _ hc).2.1
  have hl : punctureCircle β r = f ∘ circleMap 0 r := funext (hPolar9 r)
  have hd : deriv (punctureCircle β r) θ = f' (circleMap 0 r θ) * (circleMap 0 r θ * I) := by
    rw [hl]; exact (hfd.comp θ (hasDerivAt_circleMap 0 r θ)).deriv
  have hF := ((hContDiffImage _ hc).differentiableAt one_ne_zero).hasFDerivAt.comp (circleMap 0 r θ)
    (hfd.hasFDerivAt.restrictScalars ℝ)
  simp only [hF.fderiv, hd, hPolar9, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  congr 1
  linear_combination (f' (circleMap 0 r θ) * circleMap 0 r θ) * I_sq

theorem log_growth_flux_lower_bound : LogGrowthFluxLowerBound := by
  intro S w β α C ε hw hε hb
  cases β with
  | none =>
    refine frequently_flux_ge_of_chart (f := fun z => z⁻¹) (f' := fun z => -(z ^ 2)⁻¹) hw hε
      (fun r θ => rfl) ?_ hb
    filter_upwards [eventually_notMem_finset_punctured (S.image Inv.inv), self_mem_nhdsWithin] with z hz hzNe19
    refine ⟨fun h => hz ?_, hasDerivAt_inv hzNe19, contDiffAt_inv ℝ hzNe19⟩
    simpa using Finset.mem_image_of_mem Inv.inv h
  | some b =>
    refine frequently_flux_ge_of_chart (f := fun z => b + z) (f' := fun _ => 1) hw hε
      (fun r θ => by simp [punctureCircle, circleMap]) ?_ hb
    filter_upwards [eventually_notMem_finset_punctured (S.image (· - b))] with z hz
    refine ⟨fun h => hz ?_, (hasDerivAt_id' z).const_add b,
      (contDiff_const.add contDiff_id).contDiffAt⟩
    simpa using Finset.mem_image_of_mem (· - b) h

end ArithmeticCore.MilnorWood2.Order
