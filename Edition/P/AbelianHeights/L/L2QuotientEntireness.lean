/- Reading edition
Proves that if P/Q is locally square integrable for entire P and Q, then Q divides P by an
entire function, using circle integrals on complex lines and infinite L² mass at poles.
-/

module
public import P.AbelianHeights.T.ThetaModelArchimedeanAndLocalInputs

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open MeasureTheory Metric Complex Set Filter Topology Real

private lemma exists_circle_nonvanishing {g : ℕ} {Q : (Fin g → ℂ) → ℂ} (hQ : Differentiable ℂ Q)
    {z₁ : Fin g → ℂ} (hz₁ : Q z₁ ≠ 0) (z₀ : Fin g → ℂ) :
    ∃ r > 0, ∀ ζ ∈ sphere (0 : ℂ) r, Q (z₀ + ζ • (z₁ - z₀)) ≠ 0 := by
  set q : ℂ → ℂ := fun ζ => Q (z₀ + ζ • (z₁ - z₀)) with hqDef
  have hq : Differentiable ℂ q :=
    hQ.comp ((differentiable_const _).add (differentiable_id.smul_const _))
  have hQOne : q 1 ≠ 0 := by simpa [hqDef] using hz₁
  rcases (hq.analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd ((hq.differentiableOn.analyticOnNhd isOpen_univ)
      |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) h
        (mem_univ 1)) hQOne
  · obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
    refine ⟨ε / 2, half_pos hε, fun ζ hζ => hBall ?_ ?_⟩
    · rw [mem_sphere] at hζ
      rw [hζ]
      linarith
    · rintro rfl
      simp at hζ
      linarith

private lemma circle_nonvanishing_nhds {g : ℕ} {Q : (Fin g → ℂ) → ℂ} (hQ : Continuous Q)
    {z₀ v : Fin g → ℂ} {r : ℝ} (h : ∀ ζ ∈ sphere (0 : ℂ) r, Q (z₀ + ζ • v) ≠ 0) :
    ∃ δ > 0, ∀ y ∈ ball z₀ δ, ∀ ζ ∈ sphere (0 : ℂ) r, Q (y + ζ • v) ≠ 0 := by
  have hEventually42 : ∀ᶠ y in 𝓝 z₀, ∀ ζ ∈ sphere (0 : ℂ) r, Q (y + ζ • v) ≠ 0 := by
    refine (isCompact_sphere (0 : ℂ) r).eventually_forall_of_forall_eventually
      (P := fun y ζ => Q (y + ζ • v) ≠ 0) fun ζ hζ => ?_
    have hc : Continuous fun p : (Fin g → ℂ) × ℂ => Q (p.1 + p.2 • v) :=
      hQ.comp (continuous_fst.add (continuous_snd.smul continuous_const))
    exact hc.continuousAt.eventually_ne (h ζ hζ)
  obtain ⟨δ, hδ, hDeltaBall⟩ := Metric.eventually_nhds_iff.1 hEventually42
  exact ⟨δ, hδ, fun y hy => hDeltaBall hy⟩

private lemma ae_slice_l2_finite {g : ℕ} {P Q : (Fin g → ℂ) → ℂ} (hP : Continuous P)
    (hQ : Continuous Q)
    (hL2 : ∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤)
    (z₀ v : Fin g → ℂ) (r δ : ℝ) :
    ∀ᵐ y, y ∈ ball z₀ δ →
      ∫⁻ ζ in ball (0 : ℂ) r, (‖P (y + ζ • v) / Q (y + ζ • v)‖₊ : ENNReal) ^ 2 < ⊤ := by
  set f : (Fin g → ℂ) → ENNReal := fun z => (‖P z / Q z‖₊ : ENNReal) ^ 2 with hfDef
  have hfm : Measurable f :=
    ((hP.measurable.div hQ.measurable).nnnorm.coe_nnreal_ennreal).pow_const 2
  set K := closedBall z₀ (|δ| + |r| * ‖v‖)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hmaps : ∀ y ∈ ball z₀ δ, ∀ ζ ∈ ball (0 : ℂ) r, y + ζ • v ∈ K := by
    intro y hy ζ hζ
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_ball, dist_zero_right] at hζ
    rw [mem_closedBall, dist_eq_norm]
    calc ‖y + ζ • v - z₀‖ = ‖(y - z₀) + ζ • v‖ := by congr 1; abel
      _ ≤ ‖y - z₀‖ + ‖ζ‖ * ‖v‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ ≤ |δ| + |r| * ‖v‖ := by
          gcongr
          exacts [hy.le.trans (le_abs_self _), hζ.le.trans (le_abs_self _)]
  have hF : Measurable (Function.uncurry fun y (ζ : ℂ) => f (y + ζ • v)) :=
    hfm.comp (measurable_fst.add (measurable_snd.smul measurable_const))
  have hint : ∫⁻ y in ball z₀ δ, ∫⁻ ζ in ball (0 : ℂ) r, f (y + ζ • v) < ⊤ := by
    rw [lintegral_lintegral_swap hF.aemeasurable]
    calc ∫⁻ ζ in ball (0 : ℂ) r, ∫⁻ y in ball z₀ δ, f (y + ζ • v)
        ≤ ∫⁻ ζ in ball (0 : ℂ) r, ∫⁻ z in K, f z := by
          refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
          calc ∫⁻ y in ball z₀ δ, f (y + ζ • v) ≤ ∫⁻ y, K.indicator f (y + ζ • v) := by
                rw [← lintegral_indicator measurableSet_ball]
                refine lintegral_mono fun y => ?_
                by_cases hy : y ∈ ball z₀ δ
                · simp [indicator_of_mem, hy, hmaps y hy ζ hζ]
                · simp [indicator_of_notMem, hy]
            _ = ∫⁻ z, K.indicator f z := lintegral_add_right_eq_self (K.indicator f) (ζ • v)
            _ = ∫⁻ z in K, f z := lintegral_indicator hK.measurableSet f
      _ = (∫⁻ z in K, f z) * volume (ball (0 : ℂ) r) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top (hL2 K hK) measure_ball_lt_top
  have hm : Measurable fun y => ∫⁻ ζ in ball (0 : ℂ) r, f (y + ζ • v) :=
    hF.lintegral_prod_right'
  exact (ae_restrict_iff' measurableSet_ball).1 (ae_lt_top' hm.aemeasurable hint.ne)

private lemma lintegral_inv_sq_norm_ball_eq_top {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ z in ball (0 : ℂ) ε, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) = ⊤ := by
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  have key : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • (ball (0 : ℂ) ε).indicator
      (fun z => ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)) (Complex.polarCoord.symm p) =
      (Ioo 0 ε).indicator (fun ρ => ENNReal.ofReal ρ⁻¹) p.1 := by
    rintro ⟨ρ, θ⟩ hp
    simp only [polarCoord_target, mem_prod, mem_Ioi] at hp
    have hn : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
      simp [Complex.polarCoord_symm_apply, abs_of_pos hp.1]
    dsimp only
    by_cases hρ : ρ < ε
    · have h1 : Complex.polarCoord.symm (ρ, θ) ∈ ball (0 : ℂ) ε := by
        rw [mem_ball_zero_iff, hn]; exact hρ
      have h2 : ρ ∈ Ioo 0 ε := ⟨hp.1, hρ⟩
      rw [indicator_of_mem h1, indicator_of_mem h2, hn, smul_eq_mul,
        ← ENNReal.ofReal_mul hp.1.le]
      congr 1
      field_simp
    · have h1 : Complex.polarCoord.symm (ρ, θ) ∉ ball (0 : ℂ) ε := by
        rw [mem_ball_zero_iff, hn]; exact hρ
      have h2 : ρ ∉ Ioo 0 ε := fun h => hρ h.2
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
      simp
  have hT : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have hm : Measurable ((Ioo 0 ε).indicator fun ρ : ℝ => ENNReal.ofReal ρ⁻¹) :=
    (ENNReal.measurable_ofReal.comp measurable_inv).indicator measurableSet_Ioo
  rw [setLIntegral_congr_fun hT key, polarCoord_target,
    Measure.volume_eq_prod, setLIntegral_prod (fun x : ℝ × ℝ =>
      (Ioo 0 ε).indicator (fun ρ => ENNReal.ofReal ρ⁻¹) x.1) (hm.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo]
  rw [lintegral_mul_const _ hm, ENNReal.mul_eq_top]
  right
  refine ⟨?_, by simp [Real.pi_pos]⟩
  rw [setLIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioi, max_self]
  by_contra h
  have hi : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 ε) := by
    refine ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · refine lt_of_le_of_lt (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo ?_))
        (lt_top_iff_ne_top.2 h)
      intro x _
      simp [Real.rpow_neg_one]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact Real.rpow_nonneg hx.1.le _
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hε] at hi
  norm_num at hi

private lemma nnnorm_sq_eq_ofReal (w : ℂ) :
    (‖w‖₊ : ENNReal) ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]

private lemma l2_infinite_at_pole {f : ℂ → ℂ} {x : ℂ}
    (hf : MeromorphicAt f x) (hneg : meromorphicOrderAt f x < 0) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ z in ball x ε, (‖f z‖₊ : ENNReal) ^ 2 = ⊤ := by
  have hOrderNeTop : meromorphicOrderAt f x ≠ ⊤ := ne_top_of_lt hneg
  lift meromorphicOrderAt f x to ℤ using hOrderNeTop with n hn
  obtain ⟨g, hg, hgx, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn.symm
  have hNLe : n ≤ -1 := by
    have : n < 0 := by exact_mod_cast hneg
    omega
  set c := ‖g x‖ / 2 with hc
  have hc0 : 0 < c := by have := norm_pos_iff.2 hgx; positivity
  have hEventuallyNormGt : ∀ᶠ z in 𝓝 x, c < ‖g z‖ :=
    hg.continuousAt.norm.eventually (lt_mem_nhds (by linarith [norm_pos_iff.2 hgx]))
  have hEventually : ∀ᶠ z in 𝓝[≠] x, c < ‖g z‖ ∧ f z = (z - x) ^ n • g z :=
    (hEventuallyNormGt.filter_mono nhdsWithin_le_nhds).and hfg
  obtain ⟨δ, hδ, hBall5⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hEventually)
  set δ' := min (min δ ε) 1 with hDeltaPos
  have hDeltaPos2 : 0 < δ' := by positivity
  have hbound : ∀ z ∈ ball x δ', ENNReal.ofReal (c ^ 2 * (‖z - x‖ ^ 2)⁻¹) ≤
      (‖f z‖₊ : ENNReal) ^ 2 := by
    intro z hz
    rw [nnnorm_sq_eq_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hzx : z = x
    · simp [hzx]
    have hd : dist z x < δ' := hz
    have hNormLt : ‖z - x‖ < 1 := by
      rw [← dist_eq_norm]; exact hd.trans_le (min_le_right _ _)
    have hDist : dist z x < δ := hd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    obtain ⟨hgBound, hfz⟩ := hBall5 hDist (mem_compl_singleton_iff.2 hzx)
    have hpos : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
    have hInvLe : ‖z - x‖⁻¹ ≤ ‖z - x‖ ^ n := by
      rw [← zpow_neg_one]
      exact zpow_le_zpow_right_of_le_one₀ hpos hNormLt.le hNLe
    have hNormLower : c * ‖z - x‖⁻¹ ≤ ‖f z‖ := by
      rw [hfz, norm_smul, norm_zpow]
      calc c * ‖z - x‖⁻¹ ≤ ‖g z‖ * ‖z - x‖ ^ n :=
            mul_le_mul hgBound.le hInvLe (by positivity) (norm_nonneg _)
        _ = ‖z - x‖ ^ n * ‖g z‖ := mul_comm _ _
    calc c ^ 2 * (‖z - x‖ ^ 2)⁻¹ = (c * ‖z - x‖⁻¹) ^ 2 := by ring
      _ ≤ ‖f z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hNormLower 2
  have hLintegralEq : ∫⁻ z in ball x δ', ENNReal.ofReal ((‖z - x‖ ^ 2)⁻¹) =
      ∫⁻ z in ball (0 : ℂ) δ', ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) := by
    calc _ = ∫⁻ z, (ball (0 : ℂ) δ').indicator (fun w => ENNReal.ofReal ((‖w‖ ^ 2)⁻¹))
          (z - x) := by
          rw [← lintegral_indicator measurableSet_ball]
          congr 1
          ext z
          simp only [indicator, mem_ball, dist_eq_norm, sub_zero]
      _ = _ := by
          rw [lintegral_sub_right_eq_self (fun w => (ball (0 : ℂ) δ').indicator
            (fun w => ENNReal.ofReal ((‖w‖ ^ 2)⁻¹)) w) x, lintegral_indicator measurableSet_ball]
  have hLintegralTop : ∫⁻ z in ball x δ', ENNReal.ofReal (c ^ 2 * (‖z - x‖ ^ 2)⁻¹) = ⊤ := by
    simp_rw [ENNReal.ofReal_mul (sq_nonneg c)]
    rw [lintegral_const_mul _ (by fun_prop), hLintegralEq, lintegral_inv_sq_norm_ball_eq_top hDeltaPos2]
    exact ENNReal.mul_top (by simp [hc0.ne'])
  refine eq_top_iff.2 ?_
  calc ⊤ = ∫⁻ z in ball x δ', ENNReal.ofReal (c ^ 2 * (‖z - x‖ ^ 2)⁻¹) := hLintegralTop.symm
    _ ≤ ∫⁻ z in ball x δ', (‖f z‖₊ : ENNReal) ^ 2 :=
        setLIntegral_mono' measurableSet_ball hbound
    _ ≤ ∫⁻ z in ball x ε, (‖f z‖₊ : ENNReal) ^ 2 :=
        lintegral_mono_set (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))

private lemma value_eq_circle_integral_of_l2 {p q : ℂ → ℂ} (hp : Differentiable ℂ p)
    (hq : Differentiable ℂ q) {r : ℝ} (hr : 0 < r) (hQZeroNe2 : q 0 ≠ 0)
    (hqs : ∀ ζ ∈ sphere (0 : ℂ) r, q ζ ≠ 0)
    (hL2 : ∫⁻ ζ in ball (0 : ℂ) r, (‖p ζ / q ζ‖₊ : ENNReal) ^ 2 < ⊤) :
    p 0 / q 0 = (2 * π * I)⁻¹ • circleIntegral (fun ζ => ζ⁻¹ • (p ζ / q ζ)) 0 r := by
  set f : ℂ → ℂ := fun ζ => p ζ / q ζ with hF4
  have hMero : MeromorphicOn f univ := fun x _ =>
    (hp.analyticAt x).meromorphicAt.div (hq.analyticAt x).meromorphicAt
  have hAnalytic : ∀ x, q x ≠ 0 → AnalyticAt ℂ f x := fun x hx =>
    (hp.analyticAt x).div (hq.analyticAt x) hx
  set F := toMeromorphicNFOn f univ with hF
  have hOrderNonneg : ∀ x ∈ closedBall (0 : ℂ) r, 0 ≤ meromorphicOrderAt f x := by
    intro x hx
    rcases (mem_closedBall.1 hx).lt_or_eq with hlt | heq
    · by_contra hneg
      rw [not_le] at hneg
      have hsub : ball x (r - dist x 0) ⊆ ball (0 : ℂ) r := ball_subset_ball' (by linarith)
      have htop := l2_infinite_at_pole (hMero x trivial) hneg
        (sub_pos.2 hlt)
      exact (lt_top_iff_ne_top.1 hL2) (eq_top_iff.2 (htop ▸ lintegral_mono_set hsub))
    · exact (hAnalytic x (hqs x (by simpa [mem_sphere] using heq))).meromorphicOrderAt_nonneg
  have hFAnalytic : ∀ x ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ F x := fun x hx =>
    ((hMero x trivial).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.1
      (hOrderNonneg x hx)).congr (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hMero (mem_univ x)).symm
  have hFEq : ∀ x, q x ≠ 0 → F x = f x := by
    intro x hx
    rw [hF, toMeromorphicNFOn_eq_toMeromorphicNFAt hMero (mem_univ x),
      toMeromorphicNFAt_eq_self.2 (hAnalytic x hx).meromorphicNFAt]
  have hdc : DiffContOnCl ℂ F (ball 0 r) :=
    ⟨fun x hx => (hFAnalytic x (ball_subset_closedBall hx)).differentiableAt.differentiableWithinAt,
      by
        rw [closure_ball _ hr.ne']
        exact fun x hx => (hFAnalytic x hx).continuousAt.continuousWithinAt⟩
  have hCauchy := hdc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_self hr)
  simp only [sub_zero] at hCauchy
  show f 0 = _
  rw [← hFEq 0 hQZeroNe2, ← hCauchy]
  congr 1
  refine circleIntegral.integral_congr hr.le fun ζ hζ => ?_
  rw [hFEq ζ (hqs ζ hζ)]

private lemma fderiv_norm_le_cauchy {g : ℕ} {f : (Fin g → ℂ) → ℂ} {w : Fin g → ℂ} {ρ M : ℝ}
    (hρ : 0 < ρ) (hd : ∀ x ∈ closedBall w ρ, DifferentiableAt ℂ f x)
    (hM : ∀ x ∈ closedBall w ρ, ‖f x‖ ≤ M) : ‖fderiv ℂ f w‖ ≤ M / ρ := by
  have hMNonneg : 0 ≤ M := (norm_nonneg _).trans (hM w (mem_closedBall_self hρ.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hMNonneg hρ.le) fun u => ?_
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hmem : ∀ ζ ∈ closedBall (0 : ℂ) (ρ / ‖u‖), w + ζ • u ∈ closedBall w ρ := by
    intro ζ hζ
    rw [mem_closedBall, dist_self_add_left, norm_smul]
    rw [mem_closedBall, dist_zero_right] at hζ
    calc ‖ζ‖ * ‖u‖ ≤ ρ / ‖u‖ * ‖u‖ := by gcongr
      _ = ρ := div_mul_cancel₀ _ hu'.ne'
  have hdiff : ∀ ζ ∈ closedBall (0 : ℂ) (ρ / ‖u‖),
      DifferentiableAt ℂ (fun ζ : ℂ => f (w + ζ • u)) ζ :=
    fun ζ hζ => (hd _ (hmem ζ hζ)).comp ζ ((differentiableAt_id.smul_const u).const_add w)
  have hderiv : deriv (fun ζ : ℂ => f (w + ζ • u)) 0 = fderiv ℂ f w u := by
    have h1 : HasDerivAt (fun ζ : ℂ => w + ζ • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add w
    have h2 : HasFDerivAt f (fderiv ℂ f w) (w + (0 : ℂ) • u) := by
      simpa using (hd w (mem_closedBall_self hρ.le)).hasFDerivAt
    exact (h2.comp_hasDerivAt (0 : ℂ) h1).deriv
  have hR : 0 < ρ / ‖u‖ := div_pos hρ hu'
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    (DifferentiableOn.diffContOnCl (by
      rw [closure_ball _ hR.ne']
      exact fun ζ hζ => (hdiff ζ hζ).differentiableWithinAt))
    (fun ζ hζ => hM _ (hmem ζ (sphere_subset_closedBall hζ)))
  rw [hderiv] at key
  calc ‖fderiv ℂ f w u‖ ≤ M / (ρ / ‖u‖) := key
    _ = M / ρ * ‖u‖ := by field_simp

private lemma circle_average_differentiableOn {g : ℕ} {P Q : (Fin g → ℂ) → ℂ}
    (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q) {v z₀ : Fin g → ℂ} {r δ : ℝ} (hr : 0 ≤ r)
    (hQs : ∀ y ∈ ball z₀ δ, ∀ ζ ∈ sphere (0 : ℂ) r, Q (y + ζ • v) ≠ 0) :
    DifferentiableOn ℂ (fun y => (2 * π * I)⁻¹ • circleIntegral
      (fun ζ => ζ⁻¹ • (P (y + ζ • v) / Q (y + ζ • v))) 0 r) (ball z₀ δ) := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp [circleIntegral.integral_radius_zero]
  set f : (Fin g → ℂ) → ℂ := fun w => P w / Q w
  have hfd : ∀ w, Q w ≠ 0 → DifferentiableAt ℂ f w := fun w hw => by
    show DifferentiableAt ℂ (fun w => P w / Q w) w
    simp only [div_eq_mul_inv]
    exact (hP w).mul ((hQ w).inv hw)
  have hfc : ∀ w, Q w ≠ 0 → ContinuousAt f w := fun w hw => (hfd w hw).continuousAt
  have hO : IsOpen {w | Q w ≠ 0} := isOpen_ne_fun hQ.continuous continuous_const
  have hQNe : ∀ y ∈ ball z₀ δ, ∀ θ : ℝ, Q (y + circleMap 0 r θ • v) ≠ 0 :=
    fun y hy θ => hQs y hy _ (circleMap_mem_sphere 0 hr θ)
  intro y₀ hy₀
  suffices h : DifferentiableAt ℂ (fun y => circleIntegral
      (fun ζ => ζ⁻¹ • (P (y + ζ • v) / Q (y + ζ • v))) 0 r) y₀ from
    (h.const_smul ((2 * π * I)⁻¹ : ℂ)).differentiableWithinAt
  obtain ⟨ε, hε, hSubBall⟩ : ∃ ε > 0, closedBall y₀ ε ⊆ ball z₀ δ :=
    nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds hy₀)
  set C : Set (Fin g → ℂ) := (fun p : (Fin g → ℂ) × ℂ => p.1 + p.2 • v) ''
    (closedBall y₀ ε ×ˢ sphere (0 : ℂ) r)
  have hCompact : IsCompact C :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).image (by fun_prop)
  have hSubset : C ⊆ {w | Q w ≠ 0} := by
    rintro _ ⟨⟨y, ζ⟩, ⟨hy, hζ⟩, rfl⟩
    exact hQs y (hSubBall hy) ζ hζ
  obtain ⟨ρ, hρ, hThick⟩ := hCompact.exists_cthickening_subset_open hO hSubset
  obtain ⟨M, hM⟩ := hCompact.cthickening.exists_bound_of_continuousOn (f := f)
    (fun w hw => (hfc w (hThick hw)).continuousWithinAt)
  have hbound : ∀ w ∈ C, ‖fderiv ℂ f w‖ ≤ M / ρ := fun w hw =>
    fderiv_norm_le_cauchy hρ
      (fun x hx => hfd x (hThick (closedBall_subset_cthickening hw ρ hx)))
      (fun x hx => hM x (closedBall_subset_cthickening hw ρ hx))
  set F : (Fin g → ℂ) → ℝ → ℂ := fun y θ =>
    deriv (circleMap 0 r) θ • ((circleMap 0 r θ)⁻¹ • f (y + circleMap 0 r θ • v)) with hF
  set F' : (Fin g → ℂ) → ℝ → (Fin g → ℂ) →L[ℂ] ℂ := fun y θ =>
    deriv (circleMap 0 r) θ • ((circleMap 0 r θ)⁻¹ • fderiv ℂ f (y + circleMap 0 r θ • v))
    with hF'
  have hinv : Continuous fun θ => (circleMap 0 r θ)⁻¹ :=
    (continuous_circleMap 0 r).inv₀ fun θ => circleMap_ne_center hr'.ne'
  have hγ : ∀ y : Fin g → ℂ, Continuous fun θ : ℝ => y + circleMap 0 r θ • v := fun y => by
    fun_prop
  have hCont : ∀ y ∈ ball z₀ δ, Continuous (F y) := by
    intro y hy
    have hfy : Continuous fun θ => f (y + circleMap 0 r θ • v) :=
      continuous_iff_continuousAt.2 fun θ => (hfc _ (hQNe y hy θ)).comp
        (f := fun θ : ℝ => y + circleMap 0 r θ • v) (hγ y).continuousAt
    simp only [hF, deriv_circleMap]
    exact ((continuous_circleMap 0 r).mul continuous_const).smul (hinv.smul hfy)
  have hint : HasFDerivAt (fun y => ∫ θ in (0 : ℝ)..2 * π, F y θ)
      (∫ θ in (0 : ℝ)..2 * π, F' y₀ θ) y₀ := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ => r * (r⁻¹ * (M / ρ))) (closedBall_mem_nhds y₀ hε) ?_ ?_ ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [isOpen_ball.mem_nhds hy₀] with y hy
      exact (hCont y hy).aestronglyMeasurable
    · exact (hCont y₀ hy₀).intervalIntegrable _ _
    · have hm : Measurable fun θ : ℝ => fderiv ℂ f (y₀ + circleMap 0 r θ • v) :=
        (measurable_fderiv ℂ f).comp (hγ y₀).measurable
      simp only [hF', deriv_circleMap]
      exact (((continuous_circleMap 0 r).mul continuous_const).aestronglyMeasurable).smul
        (hinv.aestronglyMeasurable.smul hm.aestronglyMeasurable)
    · refine Eventually.of_forall fun θ _ x hx => ?_
      have hw : x + circleMap 0 r θ • v ∈ C := ⟨(x, _), ⟨hx, circleMap_mem_sphere 0 hr θ⟩, rfl⟩
      simp only [hF', deriv_circleMap, norm_smul, norm_mul, norm_inv, norm_circleMap_zero,
        norm_I, mul_one, abs_of_pos hr']
      gcongr
      exact hbound _ hw
    · refine Eventually.of_forall fun θ _ x hx => ?_
      have h1 : HasFDerivAt f (fderiv ℂ f (x + circleMap 0 r θ • v))
          (x + circleMap 0 r θ • v) :=
        (hfd _ (hQNe x (hSubBall hx) θ)).hasFDerivAt
      have h2 : HasFDerivAt (fun x => f (x + circleMap 0 r θ • v))
          (fderiv ℂ f (x + circleMap 0 r θ • v)) x := by
        have h3 := h1.comp x ((hasFDerivAt_id x).add_const (circleMap 0 r θ • v))
        rw [ContinuousLinearMap.comp_id] at h3
        exact h3
      exact (h2.const_smul (circleMap 0 r θ)⁻¹).const_smul (deriv (circleMap 0 r) θ)
  exact hint.differentiableAt

private lemma local_l2_quotient_holomorphic {g : ℕ} {P Q : (Fin g → ℂ) → ℂ} (hP : Differentiable ℂ P)
    (hQ : Differentiable ℂ Q) (hae : ∀ᵐ z, Q z ≠ 0)
    (hL2 : ∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤)
    (z₀ : Fin g → ℂ) :
    ∃ U : Set (Fin g → ℂ), IsOpen U ∧ z₀ ∈ U ∧
      ∃ G : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ G U ∧ ∀ z ∈ U, P z = G z * Q z := by
  obtain ⟨z₁, hz₁⟩ := hae.exists
  obtain ⟨r, hr, hrs⟩ := exists_circle_nonvanishing hQ hz₁ z₀
  obtain ⟨δ, hδ, hBall5⟩ := circle_nonvanishing_nhds hQ.continuous hrs
  set v := z₁ - z₀
  set G : (Fin g → ℂ) → ℂ := fun y => (2 * π * I)⁻¹ • circleIntegral
    (fun ζ => ζ⁻¹ • (P (y + ζ • v) / Q (y + ζ • v))) 0 r with hGDef
  have hG : DifferentiableOn ℂ G (ball z₀ δ) := circle_average_differentiableOn hP hQ hr.le hBall5
  refine ⟨ball z₀ δ, isOpen_ball, mem_ball_self hδ, G, hG, ?_⟩
  have h1 : ∀ᵐ y, y ∈ ball z₀ δ → Q y ≠ 0 → G y = P y / Q y := by
    filter_upwards [ae_slice_l2_finite hP.continuous hQ.continuous hL2 z₀ v r δ]
      with y hy hyb hQNe7
    have hDiff : Differentiable ℂ fun ζ : ℂ => y + ζ • v :=
      (differentiable_const _).add (differentiable_id.smul_const _)
    have := value_eq_circle_integral_of_l2 (p := fun ζ => P (y + ζ • v))
      (q := fun ζ => Q (y + ζ • v)) (hP.comp hDiff) (hQ.comp hDiff) hr (by simpa using hQNe7)
      (hBall5 y hyb) (hy hyb)
    simpa [hGDef] using this.symm
  have h2 : (fun z => P z) =ᵐ[volume.restrict (ball z₀ δ)] fun z => G z * Q z := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
    filter_upwards [h1, hae] with y hEqDiv2 hQNe7 hyb
    rw [hEqDiv2 hyb hQNe7, div_mul_cancel₀ _ hQNe7]
  exact fun z hz => Measure.eqOn_open_of_ae_eq h2 isOpen_ball hP.continuous.continuousOn
    (hG.continuousOn.mul hQ.continuous.continuousOn) hz

theorem l2_quotient_entire : l2QuotientEntire := by
  intro g P Q hP hQ hae hL2
  choose U hUo hMemU10 G hG hPG using local_l2_quotient_holomorphic hP hQ hae hL2
  have hEqOn : ∀ a b, EqOn (G a) (G b) (U a ∩ U b) := by
    intro a b
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ ((hUo a).inter (hUo b))
      ((hG a).continuousOn.mono inter_subset_left) ((hG b).continuousOn.mono inter_subset_right)
    rw [EventuallyEq, ae_restrict_iff' ((hUo a).inter (hUo b)).measurableSet]
    filter_upwards [hae] with z hQz hz
    exact mul_right_cancel₀ hQz ((hPG a z hz.1).symm.trans (hPG b z hz.2))
  refine ⟨fun z => G z z, fun z₀ => ?_, fun z => hPG z z (hMemU10 z)⟩
  have hEventually42 : (fun z => G z z) =ᶠ[𝓝 z₀] G z₀ := by
    filter_upwards [(hUo z₀).mem_nhds (hMemU10 z₀)] with z hz
    exact hEqOn z z₀ ⟨hMemU10 z, hz⟩
  exact ((hG z₀).differentiableAt ((hUo z₀).mem_nhds (hMemU10 z₀))).congr_of_eventuallyEq hEventually42

end ArithmeticCore.AbelianHeights2
