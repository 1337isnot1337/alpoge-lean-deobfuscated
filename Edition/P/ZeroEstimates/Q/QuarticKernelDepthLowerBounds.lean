/- Reading edition
Defines depth from a positive profile difference, proves monotonicity and upper bounds,
and integrates weighted quartic kernel comparisons to obtain a lower bound.
-/

module
public import P.ZeroEstimates.Q.QuarticKernelIntegralBounds

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory

noncomputable def depth (F t : ℝ → ℝ) (j₀ vr μ : ℝ) : ℝ := μ * max (F (max μ j₀) - t (vr * μ)) 0

variable {σ : Type} [Fintype σ] {r n : σ → ℝ} {F t : σ → ℝ → ℝ} {m c M j₀ vr w a integerShift B top : ℝ}

private theorem integrableOn_Ioc_of_abs_le {f : ℝ → ℝ} {b C : ℝ} (hf : Measurable f)
    (hC : ∀ x ∈ Set.Ioc 0 b, |f x| ≤ C) : IntegrableOn f (Set.Ioc 0 b) := by
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Real.norm_eq_abs] using hC x hx

private theorem measurable_quartic_kernel2 : Measurable quarticKernel := by
  unfold quarticKernel
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

private theorem measurable_depth {F t : ℝ → ℝ} (hF : Measurable F) (ht : Antitone t) (j₀ vr : ℝ) :
    Measurable (depth F t j₀ vr) := by
  unfold depth
  exact measurable_id.mul (((hF.comp (measurable_id.max measurable_const)).sub
    (ht.measurable.comp (measurable_const.mul measurable_id))).max measurable_const)

private theorem integral_quartic_kernel_div {b c : ℝ} (hc : 0 < c) :
    ∫ ν in (0 : ℝ)..b, quarticKernel (ν / c) = c * quarticKernelIntegral (b / c) := by
  rw [intervalIntegral.integral_comp_div (f := quarticKernel) hc.ne', zero_div, smul_eq_mul]
  rfl

structure DepthProfileBounds (r n : ℝ) (F t : ℝ → ℝ) (m c M j₀ vr a top : ℝ) : Prop where
  hHalfLeR : 1 / 2 ≤ r
  r_le : r ≤ 2
  hFNonneg : ∀ μ, j₀ ≤ μ → 0 ≤ F μ
  hFLeM2 : ∀ μ, j₀ ≤ μ → F μ ≤ m
  hMulFLe : ∀ μ, j₀ ≤ μ → μ * F μ ≤ c * M
  hFAlmostAntitone : ∀ μ μ', j₀ ≤ μ → μ ≤ μ' → F μ' ≤ F μ + 10
  hMulFMonotone : MonotoneOn (fun μ => μ * F μ) (Set.Ici j₀)
  hFMeasurable : Measurable F
  hTAntitone : Antitone t
  htNonneg : ∀ μ, 0 ≤ t μ
  hTLeN2 : ∀ μ, t μ ≤ n
  htZeroAbove : ∀ μ, top ≤ μ → t μ = 0
  hFLeT : ∀ μ ∈ Set.Icc j₀ (r * a), F μ ≤ t μ
  hJZeroPos : 0 < j₀
  hJZeroLeRA : j₀ ≤ r * a
  hParameterBound7 : 1 ≤ vr
  top_le : top ≤ vr * j₀

theorem monotoneOn_depth {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : DepthProfileBounds r n F t m c M j₀ vr a top) :
    MonotoneOn (depth F t j₀ vr) (Set.Ioi 0) := by
  intro μ hμ μ' hμ' hle
  simp only [Set.mem_Ioi] at hμ hμ'
  have hPos15 : 0 < vr := lt_of_lt_of_le one_pos h.hParameterBound7
  unfold depth
  by_cases h' : j₀ ≤ μ'
  · have ht' : t (vr * μ') = 0 := h.htZeroAbove _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h' hPos15.le))
    rw [ht', max_eq_left h', sub_zero, max_eq_left (h.hFNonneg _ h')]
    by_cases h'' : j₀ ≤ μ
    · have ht'' : t (vr * μ) = 0 :=
        h.htZeroAbove _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h'' hPos15.le))
      rw [ht'', max_eq_left h'', sub_zero, max_eq_left (h.hFNonneg _ h'')]
      exact h.hMulFMonotone (Set.mem_Ici.2 h'') (Set.mem_Ici.2 h') hle
    · push_neg at h''
      rw [max_eq_right h''.le]
      calc μ * max (F j₀ - t (vr * μ)) 0 ≤ μ * F j₀ := by
            apply mul_le_mul_of_nonneg_left _ hμ.le
            exact max_le (by linarith [h.htNonneg (vr * μ)]) (h.hFNonneg _ le_rfl)
        _ ≤ j₀ * F j₀ := mul_le_mul_of_nonneg_right h''.le (h.hFNonneg _ le_rfl)
        _ ≤ μ' * F μ' := h.hMulFMonotone (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h') h'
  · push_neg at h'
    have h'' : μ < j₀ := lt_of_le_of_lt hle h'
    rw [max_eq_right h'.le, max_eq_right h''.le]
    apply mul_le_mul hle _ (le_max_right _ _) hμ'.le
    apply max_le_max _ le_rfl
    have : t (vr * μ') ≤ t (vr * μ) := h.hTAntitone (mul_le_mul_of_nonneg_left hle hPos15.le)
    linarith

theorem depth_le_mul_threshold_drop {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : DepthProfileBounds r n F t m c M j₀ vr a top)
    {μ : ℝ} (hμ : μ ∈ Set.Ioc 0 (r * a)) : depth F t j₀ vr μ ≤ μ * (t μ - t (vr * μ)) := by
  obtain ⟨hμ0, hMuUpper⟩ := hμ
  have hFMaxLeT : F (max μ j₀) ≤ t μ := by
    rcases le_total j₀ μ with hj | hj
    · rw [max_eq_left hj]
      exact h.hFLeT _ ⟨hj, hMuUpper⟩
    · rw [max_eq_right hj]
      exact le_trans (h.hFLeT _ ⟨le_rfl, h.hJZeroLeRA⟩) (h.hTAntitone hj)
  have htv : t (vr * μ) ≤ t μ := h.hTAntitone (le_mul_of_one_le_left hμ0.le h.hParameterBound7)
  unfold depth
  apply mul_le_mul_of_nonneg_left _ hμ0.le
  exact max_le (by linarith) (by linarith)

theorem depth_nonneg_and_le_min {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : DepthProfileBounds r n F t m c M j₀ vr a top)
    {μ : ℝ} (hμ : 0 < μ) : 0 ≤ depth F t j₀ vr μ ∧ depth F t j₀ vr μ ≤ min (m * μ) (c * M) := by
  have hmax : j₀ ≤ max μ j₀ := le_max_right _ _
  have hF0 := h.hFNonneg _ hmax
  have hPosPartLeF : max (F (max μ j₀) - t (vr * μ)) 0 ≤ F (max μ j₀) :=
    max_le (by linarith [h.htNonneg (vr * μ)]) hF0
  unfold depth
  refine ⟨mul_nonneg hμ.le (le_max_right _ _), le_min ?_ ?_⟩
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left hPosPartLeF hμ.le
      _ ≤ μ * m := mul_le_mul_of_nonneg_left (h.hFLeM2 _ hmax) hμ.le
      _ = m * μ := mul_comm _ _
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left hPosPartLeF hμ.le
      _ ≤ max μ j₀ * F (max μ j₀) := mul_le_mul_of_nonneg_right (le_max_left _ _) hF0
      _ ≤ c * M := h.hMulFLe _ hmax

theorem weighted_depth_ratio_lower_bound (h : ∀ α, DepthProfileBounds (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (hKappaNonneg6 : 0 ≤ integerShift) (hKappaJDivLeOne : integerShift * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * integerShift * quarticKernel (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * integerShift * quarticKernel (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * integerShift + Fintype.card σ * B) {μ : ℝ} (hμ : 0 < μ) :
    (∑ α, r α) * integerShift * (quarticKernel (μ / w) - quarticKernel (vr * μ / w)) - Fintype.card σ * (2 * B + 100) ≤
      ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have hJZeroPos2 : 0 < j₀ := (h α₀).hJZeroPos
  have hPos15 : 0 < vr := lt_of_lt_of_le one_pos (h α₀).hParameterBound7
  have hr0 : ∀ α, 0 < r α := fun α => lt_of_lt_of_le (by norm_num) (h α).hHalfLeR
  set S := ∑ α, r α with hS
  set N : ℝ := (Fintype.card σ : ℝ) with hN
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => (hr0 α).le
  have hNNonneg : 0 ≤ N := Nat.cast_nonneg _
  have hS2 : S ≤ 2 * N := by
    calc S = ∑ α, r α := rfl
      _ ≤ ∑ _α : σ, (2 : ℝ) := Finset.sum_le_sum fun α _ => (h α).r_le
      _ = 2 * N := by simp [hN, mul_comm]
  have hSumMulKappaNonneg : 0 ≤ S * integerShift := mul_nonneg hS0 hKappaNonneg6
  have hKappaJBound : S * integerShift * (12 * (j₀ / w)) ≤ 12 * S := by
    have : integerShift * (j₀ / w) ≤ 1 := by rw [← mul_div_assoc]; exact hKappaJDivLeOne
    nlinarith
  set μ' := max μ (2 * j₀) with hμ'
  have hper : ∀ α, r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
      r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
    intro α
    have hRMulMuPos : 0 < r α * μ := mul_pos (hr0 α) hμ
    have hd : depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ) =
        max (F α (max (r α * μ) j₀) - t α (vr * (r α * μ))) 0 := by
      unfold depth
      exact mul_div_cancel_left₀ _ hRMulMuPos.ne'
    rw [hd, show vr * (r α * μ) = r α * (vr * μ) by ring]
    have h1 : F α (r α * μ') ≤ F α (max (r α * μ) j₀) + 10 := by
      apply (h α).hFAlmostAntitone _ _ (le_max_right _ _)
      apply max_le
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
      · calc j₀ ≤ r α * (2 * j₀) := by nlinarith [(h α).hHalfLeR]
          _ ≤ r α * μ' := mul_le_mul_of_nonneg_left (le_max_right _ _) (hr0 α).le
    have h2 := mul_le_mul_of_nonneg_left h1 (hr0 α).le
    calc r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
          r α * (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) := by linarith
      _ ≤ r α * max (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hper α
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hFMuPrime := hF μ' (le_max_right _ _)
  have hT : ∑ α, r α * t α (r α * (vr * μ)) ≤ S * integerShift * quarticKernel (vr * μ / w) + N * B + 12 * S := by
    by_cases hc : 2 * j₀ ≤ vr * μ
    · have := ht (vr * μ) hc
      linarith
    · push_neg at hc
      have hsn : ∑ α, r α * t α (r α * (vr * μ)) ≤ ∑ α, r α * n α :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((h α).hTLeN2 _) (hr0 α).le
      have hG := linear_lower_bound_quartic_kernel (div_pos (mul_pos hPos15 hμ) hw)
      have hVrMuDivWBound : vr * μ / w ≤ 2 * j₀ / w := by gcongr
      have h7 : S * integerShift * (6 * (vr * μ / w)) ≤ 12 * S := by
        calc S * integerShift * (6 * (vr * μ / w)) ≤ S * integerShift * (6 * (2 * j₀ / w)) := by gcongr
          _ = S * integerShift * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := hKappaJBound
      have hTPowBound4 := mul_le_mul_of_nonneg_left hG hSumMulKappaNonneg
      linarith
  have hG' : S * integerShift * quarticKernel (μ / w) - 12 * S ≤ S * integerShift * quarticKernel (μ' / w) := by
    by_cases hCarryCardEq : 2 * j₀ ≤ μ
    · rw [hμ', max_eq_left hCarryCardEq]
      linarith
    · push_neg at hCarryCardEq
      rw [hμ', max_eq_right hCarryCardEq.le]
      have hTwiceJDivWEstimate := linear_lower_bound_quartic_kernel (div_pos (mul_pos two_pos hJZeroPos2) hw)
      have hMuDivWEstimate := quartic_kernel_le_four_of_pos (div_pos hμ hw)
      have hTPowBound4 := mul_le_mul_of_nonneg_left hTwiceJDivWEstimate hSumMulKappaNonneg
      have hScaledEstimate := mul_le_mul_of_nonneg_left hMuDivWEstimate hSumMulKappaNonneg
      have hKappaTwiceJBound : S * integerShift * (6 * (2 * j₀ / w)) ≤ 12 * S := by
        calc S * integerShift * (6 * (2 * j₀ / w)) = S * integerShift * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := hKappaJBound
      linarith
  nlinarith

theorem sum_depth_integral_lower_bound (h : ∀ α, DepthProfileBounds (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (hm : 0 < m) (ha : a = m ^ 2 * w) (hKappaNonneg6 : 0 ≤ integerShift) (hKappaJDivLeOne : integerShift * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * integerShift * quarticKernel (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * integerShift * quarticKernel (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * integerShift + Fintype.card σ * B) {P : ℝ} (hP : 0 < P) :
    (∑ α, r α) * integerShift * a * (quarticKernelIntegral (m ^ 2 / P) / m ^ 2 -
        quarticKernelIntegral (vr * m ^ 2 / P) / (vr * m ^ 2)) - Fintype.card σ * (2 * B + 100) * a / P ≤
      ∑ α, ∫ μ in Set.Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have hPos15 : 0 < vr := lt_of_lt_of_le one_pos (h α₀).hParameterBound7
  have hr0 : ∀ α, 0 < r α := fun α => lt_of_lt_of_le (by norm_num) (h α).hHalfLeR
  have ha0 : 0 < a := by rw [ha]; positivity
  have hADivPPos : 0 < a / P := div_pos ha0 hP
  have hS0 : 0 ≤ ∑ α, r α := Finset.sum_nonneg fun α _ => (hr0 α).le
  have hSumMulKappaNonneg : 0 ≤ (∑ α, r α) * integerShift := mul_nonneg hS0 hKappaNonneg6
  have hsub : ∀ α, ∫ μ in Set.Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ =
      ∫ ν in Set.Ioc 0 (a / P), r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    intro α
    rw [← intervalIntegral.integral_of_le (div_pos (mul_pos (hr0 α) ha0) hP).le,
      ← intervalIntegral.integral_of_le hADivPPos.le]
    have key := intervalIntegral.integral_comp_mul_left (a := 0) (b := a / P)
      (f := fun μ => depth (F α) (t α) j₀ vr μ / μ) (hr0 α).ne'
    simp only [mul_zero, smul_eq_mul] at key
    rw [intervalIntegral.integral_const_mul, key, ← mul_assoc, mul_inv_cancel₀ (hr0 α).ne', one_mul,
      mul_div_assoc]
  have hgm : ∀ α, Measurable fun ν => r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := fun α =>
    measurable_const.mul (((measurable_depth (h α).hFMeasurable (h α).hTAntitone j₀ vr).comp
      (measurable_const.mul measurable_id)).div (measurable_const.mul measurable_id))
  have hgi : ∀ α, IntegrableOn (fun ν => r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)))
      (Set.Ioc 0 (a / P)) := by
    intro α
    refine integrableOn_Ioc_of_abs_le (C := r α * m) (hgm α) fun ν hν => ?_
    have hRMulNuPos : 0 < r α * ν := mul_pos (hr0 α) hν.1
    obtain ⟨h0, h1⟩ := depth_nonneg_and_le_min (h α) hRMulNuPos
    have hDepthRatioNonneg : 0 ≤ depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) := div_nonneg h0 hRMulNuPos.le
    have hDepthRatioLeM : depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) ≤ m := by
      rw [div_le_iff₀ hRMulNuPos]
      exact le_trans h1 (min_le_left _ _)
    rw [abs_of_nonneg (mul_nonneg (hr0 α).le hDepthRatioNonneg)]
    exact mul_le_mul_of_nonneg_left hDepthRatioLeM (hr0 α).le
  have hAbsScaledLeFour : ∀ (k : ℝ), 0 < k → ∀ ν ∈ Set.Ioc 0 (a / P), |quarticKernel (k * ν / w)| ≤ 4 := by
    intro k hk ν hν
    have hpos : 0 < k * ν / w := div_pos (mul_pos hk hν.1) hw
    rw [abs_of_nonneg (quartic_kernel_nonneg_of_pos hpos)]
    exact quartic_kernel_le_four_of_pos hpos
  have hScaledIntervalIntegrable : ∀ (k : ℝ), 0 < k → IntervalIntegrable (fun ν => quarticKernel (k * ν / w)) volume 0 (a / P) :=
    fun k hk => (intervalIntegrable_iff_integrableOn_Ioc_of_le hADivPPos.le).2
      (integrableOn_Ioc_of_abs_le (measurable_quartic_kernel2.comp
        ((measurable_const.mul measurable_id).div_const w)) (hAbsScaledLeFour k hk))
  set L : ℝ → ℝ := fun ν => (∑ α, r α) * integerShift * (quarticKernel (1 * ν / w) - quarticKernel (vr * ν / w)) -
    Fintype.card σ * (2 * B + 100) with hL
  have hLIntervalIntegrable : IntervalIntegrable L volume 0 (a / P) :=
    (((hScaledIntervalIntegrable 1 one_pos).sub (hScaledIntervalIntegrable vr hPos15)).const_mul _).sub intervalIntegrable_const
  have hIntegralLEq : ∫ ν in (0 : ℝ)..(a / P), L ν = (∑ α, r α) * integerShift * (w * quarticKernelIntegral (a / P / w) -
      (w / vr) * quarticKernelIntegral (a / P / (w / vr))) - Fintype.card σ * (2 * B + 100) * (a / P) := by
    have e1 : ∀ ν : ℝ, 1 * ν / w = ν / w := fun ν => by ring
    have e2 : ∀ ν : ℝ, vr * ν / w = ν / (w / vr) := fun ν => by field_simp
    rw [hL, intervalIntegral.integral_sub (((hScaledIntervalIntegrable 1 one_pos).sub (hScaledIntervalIntegrable vr hPos15)).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hScaledIntervalIntegrable 1 one_pos) (hScaledIntervalIntegrable vr hPos15), intervalIntegral.integral_const]
    simp only [e1, e2, integral_quartic_kernel_div hw, integral_quartic_kernel_div (div_pos hw hPos15),
      sub_zero, smul_eq_mul]
    ring
  have hmono : ∫ ν in Set.Ioc 0 (a / P), L ν ≤
      ∫ ν in Set.Ioc 0 (a / P), ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hADivPPos.le).1 hLIntervalIntegrable)
      (integrable_finset_sum _ fun α _ => hgi α) measurableSet_Ioc fun ν hν => ?_
    have := weighted_depth_ratio_lower_bound h hw hKappaNonneg6 hKappaJDivLeOne hB hF ht hn hν.1
    simpa [hL] using this
  rw [← intervalIntegral.integral_of_le hADivPPos.le, hIntegralLEq, integral_finset_sum _ fun α _ => hgi α] at hmono
  rw [Finset.sum_congr rfl fun α _ => hsub α]
  have hADivPDivWEq : a / P / w = m ^ 2 / P := by rw [ha]; field_simp
  have hADivPDivScaledWEq : a / P / (w / vr) = vr * m ^ 2 / P := by rw [ha]; field_simp
  rw [hADivPDivWEq, hADivPDivScaledWEq] at hmono
  have hKappaIntegralEstimate : (∑ α, r α) * integerShift * a * (quarticKernelIntegral (m ^ 2 / P) / m ^ 2 -
        quarticKernelIntegral (vr * m ^ 2 / P) / (vr * m ^ 2)) - Fintype.card σ * (2 * B + 100) * a / P =
      (∑ α, r α) * integerShift * (w * quarticKernelIntegral (m ^ 2 / P) -
        (w / vr) * quarticKernelIntegral (vr * m ^ 2 / P)) - Fintype.card σ * (2 * B + 100) * (a / P) := by
    rw [ha]; field_simp
  rw [hKappaIntegralEstimate]
  exact hmono

end ZeroEstimates
