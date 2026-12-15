/- Reading edition
Combines Stokes estimates and arbitrarily small weighted circles around separated
exceptional points to derive the plane bound.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.MilnorWood2.Order

private lemma continuousOn_laplacian_of_contDiffOn2 {w : ℂ → ℝ} {s : Set ℂ} (hw : ContDiffOn ℝ 2 w s) (hs : IsOpen s) :
    ContinuousOn (laplacian w) s := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ w) s := hw.fderiv_of_isOpen hs (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ w)) s := h1.continuousOn_fderiv_of_isOpen hs le_rfl
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private lemma weighted_circle_integral_nonneg (g : ℂ → ℝ) (β : Option ℂ) (r : ℝ) :
    0 ≤ punctureCircleIntegral (fun t v => √(g t) * ‖v‖) β r :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity

private lemma exists_separating_radius (S : Finset ℂ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * η < ‖b' - b‖ := by
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * r < ‖b' - b‖ := by
    refine Eventually.and (Iic_mem_nhds one_pos : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1) ?_
    rw [Filter.eventually_all_finset]
    intro b _
    rw [Filter.eventually_all_finset]
    intro b' _
    by_cases hb : b' = b
    · exact Eventually.of_forall fun _ h => absurd hb h
    · have hd : 0 < ‖b' - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
      filter_upwards [Iio_mem_nhds (half_pos hd)] with r hr _
      have hr' : r < ‖b' - b‖ / 2 := hr
      linarith
  have h' : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * r < ‖b' - b‖ :=
    nhdsWithin_le_nhds h
  obtain ⟨η, ⟨h1, h2⟩, h3⟩ := (h'.and self_mem_nhdsWithin).exists
  exact ⟨η, h3, h1, h2⟩

theorem plane_bound_from_mass_and_stokes : PlaneBoundFromMassAndStokes := by
  intro hSecondary hDivisibility hMinimal S w a m δ K hw ha hEqOn hm
  have hSo : IsOpen ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨hint, hDivRest⟩ := hDivisibility S w δ hw
  have hConstraintNonneg : ∀ t ∉ S, 0 ≤ laplacian w t := hw.2.1
  have hcont : ContinuousOn (laplacian w) (↑S)ᶜ := continuousOn_laplacian_of_contDiffOn2 hw.1 hSo
  obtain ⟨η, hη, hEtaProp, hsep⟩ := exists_separating_radius S
  have hR : 0 < ∑ b ∈ S, ‖b‖ + 2 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < (S.insertNone.card : ℝ) * |K| + 1 := by positivity
  obtain ⟨ε', hε', hEpsSplit⟩ : ∃ ε', 0 < ε' ∧ ((S.insertNone.card : ℝ) * |K| + 1) * ε' = ε :=
    ⟨ε / ((S.insertNone.card : ℝ) * |K| + 1), div_pos hε hc, mul_div_cancel₀ ε hc.ne'⟩
  let ρ : Option ℂ → ℝ := fun β => β.elim (∑ b ∈ S, ‖b‖ + 2)⁻¹ fun _ => η
  have hρ : ∀ β, 0 < ρ β := fun β => by cases β <;> simp [ρ, hη, hR]
  have hRadiusExists : ∀ β, ∃ r, 0 < r ∧ r < ρ β ∧ punctureCircleIntegral (fun t v => √(laplacian w t) * ‖v‖) β r ≤ ε' ∧
      (β ∈ S.insertNone →
        |punctureCircleIntegral (fun t => a t) β r - m β| ≤ K * punctureCircleIntegral (fun t v => √(laplacian w t) * ‖v‖) β r) := by
    intro β
    have hEventually : ∀ᶠ r in 𝓝[>] (0 : ℝ), (0 < r ∧ r < ρ β) ∧ (β ∈ S.insertNone →
        |punctureCircleIntegral (fun t => a t) β r - m β| ≤ K * punctureCircleIntegral (fun t v => √(laplacian w t) * ‖v‖) β r) := by
      refine Eventually.and (Ioo_mem_nhdsGT (hρ β)) ?_
      by_cases hβ : β ∈ S.insertNone
      · exact (hm β hβ).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hβ
    obtain ⟨r, ⟨⟨h0, h1⟩, h3⟩, h2⟩ :=
      (hEventually.and_frequently (hMinimal S (laplacian w) β ε' hcont hConstraintNonneg hint hε')).exists
    exact ⟨r, h0, h1, h2, h3⟩
  choose r hr0 hLt27 hEpsBound16 hrm using hRadiusExists
  have hBallSep : ∀ b ∈ S, ‖b‖ + r (some b) < (r none)⁻¹ ∧
      ∀ b' ∈ S, b' ≠ b → r (some b) + r (some b') < ‖b' - b‖ := by
    intro b hb
    have hrSomeLt : r (some b) < η := hLt27 (some b)
    refine ⟨?_, fun b' hb' hbNe => ?_⟩
    · have hn : r none < (∑ b ∈ S, ‖b‖ + 2)⁻¹ := hLt27 none
      have hn' : ∑ b ∈ S, ‖b‖ + 2 < (r none)⁻¹ := (lt_inv_comm₀ (hr0 none) hR).1 hn
      have hb' : ‖b‖ ≤ ∑ b ∈ S, ‖b‖ := Finset.single_le_sum (f := fun x => ‖x‖) (fun _ _ => norm_nonneg _) hb
      linarith
    · have hrPrimeLt : r (some b') < η := hLt27 (some b')
      have := hsep b hb b' hb' hbNe
      linarith
  obtain ⟨hSecFirst, hSecSecond⟩ := hSecondary S a r ha hr0 hBallSep
  have hUS : ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b) ⊆ (↑S)ᶜ := fun t ht htS =>
    ht.2 (mem_iUnion₂.2 ⟨t, htS, mem_ball_self (hr0 _)⟩)
  have hMeasDiff : MeasurableSet (ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) :=
    measurableSet_ball.diff (Finset.measurableSet_biUnion S fun _ _ => measurableSet_ball)
  have hsum : |∑ β ∈ S.insertNone, punctureCircleIntegral (fun t => a t) β (r β)| ≤ 2 * δ := by
    have h1 : |∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), curl a t| ≤
        ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), |curl a t| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (curl a)
    have h2 : ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), 2 * Real.pi * |curl a t| ≤
        ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), laplacian w t :=
      setIntegral_mono_on (hSecFirst.abs.const_mul _) (hint.mono_set hUS) hMeasDiff
        fun t ht => hEqOn t (hUS ht)
    have h3 : ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), laplacian w t ≤
        ∫ t in (↑S)ᶜ, laplacian w t :=
      setIntegral_mono_set hint ((ae_restrict_iff' hSo.measurableSet).2
        (Eventually.of_forall hConstraintNonneg)) hUS.eventuallyLE
    rw [integral_const_mul] at h2
    rw [hSecSecond, abs_neg] at h1
    have hpi := Real.pi_pos
    nlinarith
  have hLocalErr : ∀ β ∈ S.insertNone, |m β - punctureCircleIntegral (fun t => a t) β (r β)| ≤ |K| * ε' := by
    intro β hβ
    have h0 := weighted_circle_integral_nonneg (laplacian w) β (r β)
    rw [abs_sub_comm]
    calc _ ≤ K * punctureCircleIntegral (fun t v => √(laplacian w t) * ‖v‖) β (r β) := hrm β hβ
      _ ≤ |K| * punctureCircleIntegral (fun t v => √(laplacian w t) * ‖v‖) β (r β) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) h0
      _ ≤ |K| * ε' := mul_le_mul_of_nonneg_left (hEpsBound16 β) (abs_nonneg K)
  have hdiff : |∑ β ∈ S.insertNone, m β - ∑ β ∈ S.insertNone, punctureCircleIntegral (fun t => a t) β (r β)| ≤
      S.insertNone.card * (|K| * ε') := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ β ∈ S.insertNone, |m β - punctureCircleIntegral (fun t => a t) β (r β)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _β ∈ S.insertNone, |K| * ε' := Finset.sum_le_sum hLocalErr
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsub := abs_sub_abs_le_abs_sub (∑ β ∈ S.insertNone, m β)
    (∑ β ∈ S.insertNone, punctureCircleIntegral (fun t => a t) β (r β))
  have hErrNonneg : 0 ≤ |K| * ε' := by positivity
  nlinarith

end ArithmeticCore.MilnorWood2.Order
