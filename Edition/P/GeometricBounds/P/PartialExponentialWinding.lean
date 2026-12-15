/- Reading edition
Introduces coordinatewise exponentials and their 2πi period shifts, proves analyticity and
convexity properties, and lifts small circles through them to compute winding behavior for
the combined export stage.
-/

import P.GeometricBounds.O.OrderedLevelStageInterfaces

noncomputable section

open Set Filter Topology Metric Complex

namespace ArithmeticCore.MilnorWood2.OrderedLevels
open Hyperbolic2 (ComplexVec)
open ArithmeticModel

variable {n : ℕ}

private def partialExp (S : Fin n → Prop) [DecidablePred S] (w : ComplexVec n) : ComplexVec n :=
  fun i => if S i then exp (w i) else w i

private def shiftPeriod (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) (w : ComplexVec n) : ComplexVec n :=
  fun i => if S i then w i + 2 * Real.pi * I * k i else w i

private lemma partialExp_shift (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) (w : ComplexVec n) :
    partialExp S (shiftPeriod S k w) = partialExp S w := by
  funext i
  by_cases h : S i
  · simp only [partialExp, shiftPeriod, h, ↓reduceIte]
    rw [Complex.exp_add, show 2 * (Real.pi : ℂ) * I * (k i : ℂ) = (k i : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · simp [partialExp, shiftPeriod, h]

private lemma continuous_shiftPeriod (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) :
    Continuous (shiftPeriod S k) := by
  refine continuous_pi fun i => ?_
  by_cases h : S i
  · simp only [shiftPeriod, h, ↓reduceIte]; fun_prop
  · simp only [shiftPeriod, h, ↓reduceIte]; fun_prop

private lemma analyticAt_partialExp_line (S : Fin n → Prop) [DecidablePred S] (w v : ComplexVec n) :
    AnalyticAt ℂ (fun s : ℂ => partialExp S (w + s • v)) 0 := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  by_cases h : S i
  · simp only [partialExp, h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · simp only [partialExp, h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

private lemma analyticOnNhd_partialExp (S : Fin n → Prop) [DecidablePred S] :
    AnalyticOnNhd ℂ (partialExp S) univ := by
  intro x _
  refine analyticAt_pi_iff.mpr fun i => ?_
  have hp : AnalyticAt ℂ (fun w : ComplexVec n => w i) x := (ContinuousLinearMap.proj (R := ℂ) i).analyticAt x
  by_cases h : S i
  · simp only [partialExp, h, ↓reduceIte]
    exact analyticAt_cexp.comp hp
  · simp only [partialExp, h, ↓reduceIte]
    exact hp

private lemma convex_preimage_partialExp (S : Fin n → Prop) [DecidablePred S] (basePoint32 : ComplexVec n) (ρ : ℝ)
    (h : ∀ i, S i → basePoint32 i = 0) : Convex ℝ (partialExp S ⁻¹' ball basePoint32 ρ) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [ball_eq_empty.mpr hρ, preimage_empty]; exact convex_empty
  intro x hx y hy a b ha hb hab
  simp only [mem_preimage, mem_ball, dist_pi_lt_iff hρ] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  by_cases hS : S i
  · simp only [partialExp, hS, ↓reduceIte, h i hS, dist_zero_right, Complex.norm_exp, Pi.add_apply, Pi.smul_apply,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] at hxi hyi ⊢
    rw [← Real.lt_log_iff_exp_lt hρ] at hxi hyi ⊢
    calc a * (x i).re + b * (y i).re < a * Real.log ρ + b * Real.log ρ := by
          rcases ha.lt_or_eq with ha' | ha'
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi ha')
              (mul_le_mul_of_nonneg_left hyi.le hb)
          · subst ha'
            have hb' : b = 1 := by linarith
            subst hb'; simpa using hyi
      _ = Real.log ρ := by rw [← add_mul, hab, one_mul]
  · simp only [partialExp, hS, ↓reduceIte, Pi.add_apply, Pi.smul_apply, dist_eq_norm] at hxi hyi ⊢
    have : a • x i + b • y i - basePoint32 i = a • (x i - basePoint32 i) + b • (y i - basePoint32 i) := by
      conv_lhs => rw [show basePoint32 i = a • basePoint32 i + b • basePoint32 i by rw [← add_smul, hab, one_smul]]
      rw [smul_sub, smul_sub]; abel
    rw [this]
    calc ‖a • (x i - basePoint32 i) + b • (y i - basePoint32 i)‖ ≤ a * ‖x i - basePoint32 i‖ + b * ‖y i - basePoint32 i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < ρ := by
          rcases ha.lt_or_eq with ha' | ha'
          · nlinarith [mul_lt_mul_of_pos_left hxi ha', mul_le_mul_of_nonneg_left hyi.le hb]
          · subst ha'
            have hb' : b = 1 := by linarith
            subst hb'; simpa using hyi

private lemma eqOn_of_lift_agree {X Z G A : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace A] [Group G]
    [MulAction G Z] {π : Z → X} (hπ : Order.IsPrincipalCoverOn G π univ) {s : Set A} (hs : IsPreconnected s) {f g : A → Z}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hfg : ∀ a ∈ s, π (f a) = π (g a)) {a₀ : A} (ha₀ : a₀ ∈ s)
    (he : f a₀ = g a₀) : EqOn f g s := by
  have hcov : IsCoveringMap π := fun x => hπ.covering x (mem_univ x)
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have := hcov.eq_of_comp_eq (g₁ := s.domRestrict f) (g₂ := s.domRestrict g) hf.domRestrict hg.domRestrict
    (funext fun a => hfg a a.2) ⟨a₀, ha₀⟩ he
  intro a ha
  exact congrFun this ⟨a, ha⟩

private lemma exists_analytic_unit_factor_at_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), f s = s ^ analyticOrderNatAt f 0 * u s := by
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro ht
    rw [analyticOrderAt_eq_top] at ht
    have := (h.and (nhdsWithin_le_nhds ht)).exists
    obtain ⟨s, hs, hs'⟩ := this
    exact hs hs'
  obtain ⟨u, hu, hu0, hfu⟩ := (hf.analyticOrderAt_eq_natCast).1 (Nat.cast_analyticOrderNatAt htop).symm
  exact ⟨u, hu, hu0, hfu.mono fun s hs => by simpa [smul_eq_mul] using hs⟩

private lemma exists_circle_log_lift (S : Fin n → Prop) [DecidablePred S] (ζ : ℂ → ComplexVec n) (hζ : AnalyticAt ℂ ζ 0)
    (hS : ∀ i, S i → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s i ≠ 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w : ℝ → ComplexVec n, Continuous w ∧
      (∀ θ, partialExp S (w θ) = ζ (circleMap 0 r θ)) ∧
        w (2 * Real.pi) = shiftPeriod S (fun i => analyticOrderNatAt (fun s => ζ s i) 0) (w 0) := by
  set k : Fin n → ℕ := fun i => analyticOrderNatAt (fun s => ζ s i) 0 with hk
  have hExp2 : ∀ i, AnalyticAt ℂ (fun s => ζ s i) 0 := analyticAt_pi_iff.1 hζ
  have hex : ∀ i, ∃ u : ℂ → ℂ, S i → AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), ζ s i = s ^ k i * u s := by
    intro i
    by_cases hi : S i
    · obtain ⟨u, h1, h2, h3⟩ := exists_analytic_unit_factor_at_zero (hExp2 i) (hS i hi)
      exact ⟨u, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 1, fun h => absurd h hi⟩
  choose u hu using hex
  have hEventually70 : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt ζ s ∧ ∀ i, S i →
      (ζ s i = s ^ k i * u i s ∧ ContinuousAt (u i) s ∧ u i s / u i 0 ∈ slitPlane) := by
    refine (hζ.eventually_analyticAt.mono fun s hs => hs.continuousAt).and ?_
    rw [eventually_all]
    intro i
    by_cases hi : S i
    · obtain ⟨h1, h2, h3⟩ := hu i hi
      have hSlitEventually : ∀ᶠ s in 𝓝 (0 : ℂ), u i s / u i 0 ∈ slitPlane := by
        have ht : Tendsto (fun s => u i s / u i 0) (𝓝 0) (𝓝 (u i 0 / u i 0)) :=
          h1.continuousAt.tendsto.div_const _
        rw [div_self h2] at ht
        exact ht (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
      filter_upwards [h3, h1.eventually_analyticAt, hSlitEventually] with s hs1 hAnalytic63 hSlit _
      exact ⟨hs1, hAnalytic63.continuousAt, hSlit⟩
    · exact Eventually.of_forall fun s h => absurd h hi
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1 hEventually70
  filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr
  have hmem : ∀ θ : ℝ, dist (circleMap 0 r θ) 0 < r₁ := by
    intro θ
    rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2
  have hBallMem := fun θ => hball (hmem θ)
  refine ⟨fun θ i => if S i then (k i : ℂ) * ((Real.log r : ℂ) + θ * I) +
      (log (u i 0) + log (u i (circleMap 0 r θ) / u i 0)) else ζ (circleMap 0 r θ) i, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    by_cases hi : S i
    · simp only [hi, ↓reduceIte]
      refine continuous_iff_continuousAt.2 fun θ => ?_
      refine (show Continuous fun θ : ℝ => (k i : ℂ) * ((Real.log r : ℂ) + θ * I) by fun_prop).continuousAt.add ?_
      refine continuousAt_const.add (ContinuousAt.clog ?_ ((hBallMem θ).2 i hi).2.2)
      exact (((hBallMem θ).2 i hi).2.1.comp (continuous_circleMap 0 r).continuousAt).div_const _
    · simp only [hi, ↓reduceIte]
      refine continuous_iff_continuousAt.2 fun θ => ?_
      exact (continuous_apply i).continuousAt.comp ((hBallMem θ).1.comp (continuous_circleMap 0 r).continuousAt)
  · intro θ
    funext i
    simp only [partialExp]
    by_cases hi : S i
    · simp only [hi, ↓reduceIte]
      obtain ⟨h1, -, h3⟩ := (hBallMem θ).2 i hi
      have hu0 : u i 0 ≠ 0 := (hu i hi).2.1
      rw [h1, exp_add, exp_add, exp_log hu0, exp_log (slitPlane_ne_zero h3), exp_nat_mul, exp_add,
        ← ofReal_exp, Real.exp_log hr.1, circleMap, zero_add]
      field_simp
    · simp [hi]
  · funext i
    simp only [shiftPeriod]
    have hper : circleMap 0 r (2 * Real.pi) = circleMap 0 r 0 := by
      simpa using periodic_circleMap 0 r 0
    by_cases hi : S i
    · simp only [hi, ↓reduceIte, hper]
      push_cast
      ring
    · simp only [hi, ↓reduceIte, hper]

private lemma eventually_circle_of_punctured {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, p (circleMap 0 r θ) := by
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ
  refine hp ?_ (circleMap_ne_center hr.1.ne')
  simpa [abs_of_pos hr.1] using hr.2

theorem combined_export_step : CombinedExportStep := by
  intro levelPair hExportStage n X _ U A T θ a hU hT hθ hA basePoint32 hZetaZero
  classical
  obtain ⟨hRefl, hr, hSection⟩ := hT
  obtain ⟨ρ₁, hRhoPos2, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hZetaZero)
  have hRhoEventually : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ < ρ₁ ∧ ∀ i, basePoint32 i ≠ 0 → ρ ≤ ‖basePoint32 i‖ := by
    have hlt : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ρ₁ := nhdsWithin_le_nhds (eventually_lt_nhds hRhoPos2)
    refine (eventually_mem_nhdsWithin.mono fun ρ (h : 0 < ρ) => h).and (hlt.and ?_)
    exact (eventually_all.2 fun i => by
        by_cases h0 : basePoint32 i = 0
        · exact Eventually.of_forall fun _ h => (h h0).elim
        · have hlt' : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ‖basePoint32 i‖ := nhdsWithin_le_nhds (eventually_lt_nhds (norm_pos_iff.2 h0))
          exact hlt'.mono fun _ h _ => h.le)
  obtain ⟨ρ, hRhoPos, hRhoIneq, hRhoLeZeta⟩ := hRhoEventually.exists
  let S : Fin n → Prop := fun i => 0 < a i ∧ basePoint32 i = 0
  let E := partialExp S
  let O := E ⁻¹' ball basePoint32 ρ
  let hh : ComplexVec n → ℂ := fun w => MvPolynomial.eval (E w) T.V.Δ
  let P := {w ∈ O | hh w ≠ 0}
  let x : ComplexVec n → X := T.ι ∘ E
  have hEContinuous : Continuous E := continuousOn_univ.mp (analyticOnNhd_partialExp S).continuousOn
  have hEMapsBall : ∀ w ∈ O, E w ∈ ball T.c (2 * T.r) := fun w hw => hball (ball_subset_ball hRhoIneq.le hw)
  have hEMapsP : ∀ w ∈ P, E w ∈ T.regularLocus := fun w hw => ⟨hEMapsBall w hw.1, hw.2⟩
  have hOOpen : IsOpen O := isOpen_ball.preimage hEContinuous
  have hOConvex : Convex ℝ O := convex_preimage_partialExp S basePoint32 ρ fun _ hi => hi.2
  have hdiff : DifferentiableOn ℂ hh O :=
    (((AnalyticOnNhd.eval_mvPolynomial T.V.Δ).comp (analyticOnNhd_partialExp S) (mapsTo_univ _ _)).mono
      (subset_univ _)).differentiableOn
  have hxc : ContinuousOn x P := hSection.2.1.comp hEContinuous.continuousOn hEMapsP
  have hNonvanLine : ∀ w ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), hh (w + s • v) ≠ 0) →
      HasLocalMonodromyProperty A.G A.π (fun s => x (w + s • v)) (· = 1) := by
    intro w hw v hEventuallyNe
    have hD : IsAdmissibleAnalyticArc T fun s => E (w + s • v) := by
      refine ⟨analyticAt_partialExp_line S w v, by simpa using hEMapsBall w hw, ?_⟩
      have hEventuallyMem : ∀ᶠ s in 𝓝[≠] (0 : ℂ), w + s • v ∈ O := by
        apply nhdsWithin_le_nhds
        have : ContinuousAt (fun s : ℂ => w + s • v) 0 := by fun_prop
        exact this.preimage_mem_nhds (by simpa using hOOpen.mem_nhds hw)
      filter_upwards [hEventuallyNe, hEventuallyMem] with s hs1 hAnalytic63
      exact ⟨hEMapsBall _ hAnalytic63, hs1⟩
    obtain ⟨hExportPart, hExportSecond⟩ := hExportStage n X U T θ a _ hU ⟨hRefl, hr, hSection⟩ hθ hD
    have hWeightedOrderZero : ∀ i, a i * analyticOrderNatAt (fun s : ℂ => E (w + s • v) i) 0 = 0 := by
      intro i
      rcases Nat.eq_zero_or_pos (a i) with ha | ha
      · simp [ha]
      have hENe : E (w + (0 : ℂ) • v) i ≠ 0 := by
        simp only [zero_smul, add_zero, E, partialExp]
        split_ifs with hS
        · exact exp_ne_zero _
        · have hExp2 : basePoint32 i ≠ 0 := fun h => hS ⟨ha, h⟩
          have hd : dist (E w i) (basePoint32 i) < ρ := (dist_le_pi_dist _ _ i).trans_lt (mem_ball.mp hw)
          simp only [E, partialExp, hS, ↓reduceIte] at hd
          intro h0
          rw [h0, dist_zero_left] at hd
          exact absurd (hRhoLeZeta i hExp2) (not_le.2 hd)
      have han : AnalyticAt ℂ (fun s : ℂ => E (w + s • v) i) 0 :=
        analyticAt_pi_iff.mp (analyticAt_partialExp_line S w v) i
      simp [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr hENe]
    have hmono := hA _ _ hExportPart hExportSecond
    simp only [hWeightedOrderZero, Nat.cast_zero, Finset.sum_const_zero, neg_zero, iff_true] at hmono
    exact hmono
  obtain ⟨z₀, hz₀⟩ := A.principal.surj (x 0) (mem_univ _)
  obtain ⟨hConnected2, hlift⟩ := levelPair n X A.Z A.G A.π x O hh A.principal hOOpen hOConvex hdiff hxc hNonvanLine
  obtain ⟨τ, hTauLift, -, hTauProj⟩ := hlift 0 z₀ hz₀
  have hshift : ∀ k : Fin n → ℕ, ∃ g : A.G, ∀ w ∈ P, τ (shiftPeriod S k w) = g • τ w := by
    intro k
    by_cases hENe : P.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hENe
      have hShiftMaps : MapsTo (shiftPeriod S k) P P := by
        intro w hw
        simpa [P, O, hh, E, partialExp_shift] using hw
      obtain ⟨g, hg, -⟩ := A.principal.trans (τ w₀) (τ (shiftPeriod S k w₀)) (mem_univ _)
        (by rw [hTauProj, hTauProj]; simp [x, E, partialExp_shift])
      refine ⟨g, fun w hw => eqOn_of_lift_agree A.principal hConnected2 (hTauLift.comp (continuous_shiftPeriod S k).continuousOn hShiftMaps)
        ((A.principal.cont g).comp_continuousOn hTauLift) ?_ hw₀ hg.symm hw⟩
      intro w' _
      simp [hTauProj, A.principal.inv, x, E, partialExp_shift]
    · exact ⟨1, fun w hw => (hENe ⟨w, hw⟩).elim⟩
  choose g hg using hshift
  refine ⟨ρ, hRhoPos, fun v => g fun i => v i / a i, ?_⟩
  intro ζ hζ hZetaProp
  obtain ⟨hZetaMem, -, hZetaOrder⟩ := hζ
  have hk : shiftPeriod S (fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) =
      shiftPeriod S fun i => analyticOrderNatAt (fun s => ζ s i) 0 := by
    funext w i
    by_cases hS : S i
    · simp [shiftPeriod, hS, Nat.mul_div_cancel_left _ hS.1]
    · simp [shiftPeriod, hS]
  have hS : ∀ i, S i → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s i ≠ 0 := by
    intro i hi
    obtain ⟨C, hC⟩ := hθ
    filter_upwards [hZetaOrder] with s hs h0
    have h1 := (hC _ hs).1
    rw [Ne, inv_eq_zero, Finset.prod_eq_zero_iff] at h1
    exact h1 ⟨i, Finset.mem_univ _, by rw [h0, zero_pow hi.1.ne']⟩
  have hEventually70 : ∀ᶠ s in 𝓝 (0 : ℂ), ζ s ∈ ball basePoint32 ρ :=
    hZetaMem.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hZetaProp)
  unfold TowerConstants2.EventuallyMonodromySatisfies
  filter_upwards [exists_circle_log_lift S ζ hZetaMem hS, eventually_circle_of_punctured (hZetaOrder.and (nhdsWithin_le_nhds hEventually70))]
    with r hCircleData hr γ hGammaCont2 hGammaZero7 g' hg'
  obtain ⟨w, hwc, hwEq, hwEnd⟩ := hCircleData
  have hCircleEq : ∀ θ, E (w θ) = ζ (circleMap 0 r θ) := hwEq
  have hwP : ∀ θ, w θ ∈ P := fun θ => ⟨by simpa [O, hCircleEq] using (hr θ).2, by simpa [hh, hCircleEq] using (hr θ).1.2⟩
  have hTauWCont : ContinuousOn (fun θ => τ (w θ)) (Icc 0 (2 * Real.pi)) :=
    hTauLift.comp hwc.continuousOn fun θ _ => hwP θ
  have hCircleProj : ∀ θ, A.π (τ (w θ)) = T.ι (ζ (circleMap 0 r θ)) := fun θ => by simp [hTauProj, x, hCircleEq]
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := left_mem_Icc.2 (by positivity)
  obtain ⟨h₀, hh₀, -⟩ := A.principal.trans (τ (w 0)) (γ 0) (mem_univ _) (by rw [hGammaZero7 0 h0, hCircleProj]; rfl)
  have heq := eqOn_of_lift_agree A.principal isPreconnected_Icc hGammaCont2 ((A.principal.cont h₀).comp_continuousOn hTauWCont)
    (fun θ hθ => by
      show A.π (γ θ) = A.π (h₀ • τ (w θ))
      rw [A.principal.inv, hGammaZero7 θ hθ, hCircleProj]; rfl) h0 hh₀.symm
    (right_mem_Icc.2 (by positivity))
  have hTauWEnd : τ (w (2 * Real.pi)) = g (fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) • τ (w 0) := by
    rw [hwEnd, ← hk]
    exact hg _ _ (hwP 0)
  rw [isConj_iff]
  refine ⟨h₀, ?_⟩
  have h1 : (h₀ * g fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) • τ (w 0) = (g' * h₀) • τ (w 0) := by
    rw [mul_smul, mul_smul, ← hTauWEnd, hh₀, ← hg', heq]
    rfl
  have h2 := (A.principal.trans (τ (w 0)) ((g' * h₀) • τ (w 0)) (mem_univ _) (A.principal.inv _ _)).unique h1 rfl
  rw [h2, mul_inv_cancel_right]

end ArithmeticCore.MilnorWood2.OrderedLevels
