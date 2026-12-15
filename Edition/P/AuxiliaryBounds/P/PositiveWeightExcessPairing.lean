/- Reading edition
Bounds pairings of positive weight excess profiles against truncated identity weights from
below, first level by level and then summed, using gap hypotheses between adjacent
decreasing profiles.
-/

module
public import P.AuxiliaryBounds.P.PositiveExcessMassBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal

namespace ZeroEstimates.Field.ExcessPairing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone LocalModels ZeroEstimates.Cone MeasureTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (N : Finset (OnePoint (ZMod p)))

theorem positive_excess_pairing_single_level (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {scale12 : ℝ} (hBoundNonneg4 : 0 ≤ scale12) (t : ℝ≥0)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ scale12) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * weightInner p (ZeroEstimates.cut2 p fun μ => a m μ - c m μ) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) -
        2 * t * scale12 ≤
      weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m)) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) := by
  have hSetEqIoo : admissibleInterval p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure (p := p)
  obtain ⟨B, hB⟩ := ha.2.1
  have hCardNPos : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  set k : ℝ := (N.card : ℝ) with hKEqCard
  have hKNonneg : 0 ≤ k := hCardNPos.le
  have hScalarCondition : (0 : ℝ) ≤ t := t.2
  have hB0 : (0 : ℝ) ≤ B := B.2
  set d : ℝ → ℝ := fun μ => (a m μ : ℝ) - c m μ with hdDef2
  have hdm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have hDNonneg : ∀ μ, 0 ≤ d μ := fun μ => sub_nonneg.2 (by exact_mod_cast hca μ)
  have hDLeB : ∀ μ, d μ ≤ B := fun μ => by
    have h1 : (a m μ : ℝ) ≤ B := by exact_mod_cast hB m μ
    have h2 : (0 : ℝ) ≤ c m μ := (c m μ).2
    simp only [hdDef2]; linarith
  set f : ℝ → ℝ := fun μ => (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
    (ZeroEstimates.cut2 p (fun μ => min t μ.toNNReal) μ : ℝ) with hF4
  set q : ℝ → ℝ := fun μ => (ZeroEstimates.cut2 p (fun μ => a m μ - c m μ) μ : ℝ) *
    (ZeroEstimates.cut2 p (fun μ => min t μ.toNNReal) μ : ℝ) with hqDef2
  set g : ℝ → ℝ := (Set.Icc 0 scale12 ∩ Set.Ioo 1 (p : ℝ)).indicator (fun μ => 2 * (t : ℝ) * μ) with hgDef
  have hpf : weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m)) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) =
      ∫ μ, f μ ∂logMeasure p := by simp only [weightInner, hF4]
  have hpq : weightInner p (ZeroEstimates.cut2 p fun μ => a m μ - c m μ) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) =
      ∫ μ, q μ ∂logMeasure p := by simp only [weightInner, hqDef2]
  have hEval13 : ∀ μ, (positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := fun μ => by
    rw [CoordinateMasking.excess_apply_eq, NNReal.coe_sub (hca μ)]
  have hfr : ∀ μ, f μ = (Set.Ioo 1 (p : ℝ)).indicator
      (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min (t : ℝ) μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ admissibleInterval p := hSetEqIoo ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [hF4, ZeroEstimates.cut2, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hμ0.le]
      rw [hEval13 μ]
    · have hμ' : μ ∉ admissibleInterval p := hSetEqIoo ▸ hμ
      simp only [hF4, ZeroEstimates.cut2, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hqr : ∀ μ, q μ = (Set.Ioo 1 (p : ℝ)).indicator (fun μ => d μ * min (t : ℝ) μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ admissibleInterval p := hSetEqIoo ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [hqDef2, hdDef2, ZeroEstimates.cut2, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hμ0.le, NNReal.coe_sub (hca μ)]
    · have hμ' : μ ∉ admissibleInterval p := hSetEqIoo ▸ hμ
      simp only [hqDef2, ZeroEstimates.cut2, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hfg : ∀ μ, k * q μ - g μ ≤ f μ := by
    intro μ
    rw [hfr μ, hqr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
      have hmt : min (t : ℝ) μ ≤ t := min_le_left _ _
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min hScalarCondition hμ0.le
      have hg0 : 0 ≤ g μ := by
        simp only [hgDef]
        exact Set.indicator_nonneg (fun x hx => mul_nonneg (mul_nonneg (by norm_num) hScalarCondition)
          (by linarith [hx.2.1])) μ
      by_cases h0 : d μ = 0
      · have h1 := mul_nonneg (le_max_right (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0) hm0
        have h2 : k * (d μ * min (t : ℝ) μ) = 0 := by rw [h0]; ring
        linarith
      · obtain ⟨⟨hMuLower, hμB⟩, h2, h3⟩ := hd μ h0
        change 2 * μ / k ≤ d μ at h2
        change d μ ≤ μ at h3
        have hTwoMuLeKMulD : 2 * μ ≤ k * d μ := by
          rw [div_le_iff₀ hCardNPos] at h2; linarith
        rw [min_eq_left h3, max_eq_left (by linarith)]
        have hGEqTwoTMulMu : g μ = 2 * t * μ := by
          simp only [hgDef]; exact Set.indicator_of_mem
            (show μ ∈ Set.Icc 0 scale12 ∩ Set.Ioo 1 (p : ℝ) from ⟨⟨hMuLower, hμB⟩, hμ⟩) _
        rw [hGEqTwoTMulMu]
        nlinarith [mul_le_mul_of_nonneg_left hmt hμ0.le]
    · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
      have hg : g μ = 0 := by
        simp only [hgDef]; exact Set.indicator_of_notMem (fun hm => hμ hm.2) _
      rw [hg]; simp
  have hMeasurableMinT : Measurable fun μ : ℝ => min (t : ℝ) μ := measurable_const.min measurable_id
  have hfi : Integrable f (logMeasure p) := by
    have hmeas : Measurable fun μ => (Set.Ioo 1 (p : ℝ)).indicator
        (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min (t : ℝ) μ) μ := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Measurable.mul ?_ hMeasurableMinT
      exact ((measurable_const.mul ((measurable_const.mul (hdm.min measurable_id)).sub hdm)).sub
        (measurable_const.mul measurable_id)).max measurable_const
    refine Integrable.of_bound
      (hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun μ => (hfr μ).symm))
      (k * B * t) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs]
      have h0 : 0 ≤ max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := le_max_right _ _
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min hScalarCondition hμ0.le
      rw [abs_of_nonneg (mul_nonneg h0 hm0)]
      have h1 : max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 ≤ k * B := by
        refine max_le ?_ (by positivity)
        have h2 : 2 * min (d μ) μ - d μ ≤ B := by
          have := hDLeB μ; have : min (d μ) μ ≤ d μ := min_le_left _ _
          linarith
        have := mul_le_mul_of_nonneg_left h2 hKNonneg
        linarith
      exact mul_le_mul h1 (min_le_left _ _) hm0 (by positivity)
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hQIntegrable : Integrable q (logMeasure p) := by
    refine Integrable.of_bound ((((hdm.mul hMeasurableMinT).indicator measurableSet_Ioo).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun μ => (hqr μ).symm)) (B * t) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hqr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min hScalarCondition hμ0.le
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hDNonneg μ) hm0)]
      exact mul_le_mul (hDLeB μ) (min_le_left _ _) hm0 hB0
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hgi : Integrable g (logMeasure p) := by
    refine Integrable.of_bound ((measurable_const.mul measurable_id).indicator
      (measurableSet_Icc.inter measurableSet_Ioo)).aestronglyMeasurable (2 * t * scale12)
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [hgDef]
    by_cases hμ : μ ∈ Set.Icc 0 scale12 ∩ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hμ.1.1])]
      nlinarith [hμ.1.2, hμ.1.1]
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hg2 : ∫ μ, g μ ∂logMeasure p ≤ 2 * t * scale12 := by
    have hGNeZeroImpMemIoo : ∀ μ, g μ ≠ 0 → 1 < μ ∧ μ < p := fun μ hGNeZero => by
      by_contra hc'
      exact hGNeZero (by
        simp only [hgDef]
        exact Set.indicator_of_notMem
          (show μ ∉ Set.Icc 0 scale12 ∩ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm.2) _)
    rw [integral_logMeasure_eq hGNeZeroImpMemIoo]
    have : ∫ μ in Set.Ioi (0 : ℝ), g μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc 0 scale12 ∩ Set.Ioo 1 (p : ℝ)).indicator (fun _ => 2 * (t : ℝ)) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [hgDef]
      by_cases hm : μ ∈ Set.Icc 0 scale12 ∩ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Ioo), setIntegral_const,
      smul_eq_mul]
    have hsub : Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 scale12 ∩ Set.Ioo 1 (p : ℝ)) ⊆ Set.Icc 0 scale12 := fun x hx => hx.2.1
    have hmono : volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 scale12 ∩ Set.Ioo 1 (p : ℝ))) ≤ scale12 - 0 := by
      calc _ ≤ volume.real (Set.Icc 0 scale12) := measureReal_mono hsub measure_Icc_lt_top.ne
        _ = scale12 - 0 := Real.volume_real_Icc_of_le hBoundNonneg4
    have hnn : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 scale12 ∩ Set.Ioo 1 (p : ℝ))) := measureReal_nonneg
    nlinarith
  have hmono : ∫ μ, (k * q μ - g μ) ∂logMeasure p ≤ ∫ μ, f μ ∂logMeasure p :=
    integral_mono ((hQIntegrable.const_mul k).sub hgi) hfi fun μ => hfg μ
  rw [integral_sub (hQIntegrable.const_mul k) hgi, integral_const_mul] at hmono
  rw [hpf, hpq]
  linarith

end ZeroEstimates.Field.ExcessPairing

namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone LocalModels ZeroEstimates.Cone

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {T scale12 : ℝ}

theorem positive_excess_pairing_sum (hW : StandardWindowConventions) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) {a c : ℕ → ℝ → ℝ≥0}
    (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hCoeffBound19 : ∀ m μ, (a m μ : ℝ) ≤ scale12)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    (hEval13 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      μ ≤ scale12 ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ scale12) :
    N.card * (t * mass2 p n c + ∑ m ∈ Finset.range n,
        weightInner p (ZeroEstimates.cut2 p fun μ => a m μ - c m μ) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal)) - 50 * scale12 ^ 2 * T ^ 2 ≤
      t * mass2 p n (lowerProjectiveProfile N (fun _ => a) fun _ => c) +
        ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m))
          (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) -
        3 * t * totalDefectLogIntegral p n N (fun _ => a) (fun _ => c) / (N.card - 2) := by
  have hThreeLeCardN : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  set k : ℝ := (N.card : ℝ) with hKEqCard
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have hBoundNonneg4 : 0 ≤ scale12 := le_trans (a 0 0).2 (hCoeffBound19 0 0)
  have hScalarCondition : (0 : ℝ) ≤ t := t.2
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ scale12) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := by
    intro m μ h0
    obtain ⟨h1, h2, h3⟩ := hEval13 m μ h0
    have h4 : (0 : ℝ) ≤ (a m μ : ℝ) - c m μ := sub_nonneg.2 (by exact_mod_cast hca m μ)
    exact ⟨⟨le_trans h4 h3, h1⟩, h2, h3⟩
  have hC : k * mass2 p n c ≤ mass2 p n (lowerProjectiveProfile N (fun _ => a) fun _ => c) := by
    refine CoordinateMasking.mass_lower_profile_ge N hW ha hc (fun i μ _ => hint i μ) hk fun m μ _ => ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · left; exact_mod_cast (sub_eq_zero.1 h0)
    · right; exact (hEval13 m μ h0).2
  have hScaledMassLe : (t : ℝ) * (k * mass2 p n c) ≤ t * mass2 p n (lowerProjectiveProfile N (fun _ => a) fun _ => c) :=
    mul_le_mul_of_nonneg_left hC hScalarCondition
  have hP : k * ∑ m ∈ Finset.range n,
        weightInner p (ZeroEstimates.cut2 p fun μ => a m μ - c m μ) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) - 2 * n * t * scale12 ≤
      ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m))
        (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n,
        k * weightInner p (ZeroEstimates.cut2 p fun μ => a m μ - c m μ) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) - 2 * t * scale12 ≤
          weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m)) (ZeroEstimates.cut2 p fun μ => min t μ.toNNReal) :=
      fun m _ => ExcessPairing.positive_excess_pairing_single_level N hW ha hc m (hca m) hk hBoundNonneg4 t (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    linarith
  have hHalfLeLogP : (1 : ℝ) / 2 ≤ Real.log p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have := Real.log_le_log (by norm_num) hp2
    linarith [Real.log_two_gt_d9]
  have hNCastNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hNLeTwoT : (n : ℝ) ≤ 2 * T := by nlinarith
  have hG : totalDefectLogIntegral p n N (fun _ => a) (fun _ => c) ≤ k * scale12 * T := by
    have h1 : ∀ m ∈ Finset.range n, weightMass p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m)) ≤
        k * scale12 * Real.log p :=
      fun m _ => CoordinateMasking.excess_weight_le N hW m (hca m) hk (hd m) (fun μ => hCoeffBound19 m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * scale12 * Real.log p) ≤ k * scale12 * T := by
      have : 0 ≤ k * scale12 := by positivity
      nlinarith
    simp only [totalDefectLogIntegral]
    linarith
  have hG' : 3 * t * totalDefectLogIntegral p n N (fun _ => a) (fun _ => c) / (k - 2) ≤ 9 * scale12 ^ 2 * T := by
    have hKSubTwoPos : 0 < k - 2 := by linarith
    rw [div_le_iff₀ hKSubTwoPos]
    have h1 : 3 * (t : ℝ) * totalDefectLogIntegral p n N (fun _ => a) (fun _ => c) ≤ 3 * t * (k * scale12 * T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : (t : ℝ) * scale12 ≤ scale12 ^ 2 := by nlinarith
    have hTNonneg : 0 ≤ T := by linarith
    have h3 : 3 * (t : ℝ) * (k * scale12 * T) ≤ 9 * scale12 ^ 2 * T * (k - 2) := by
      have : 3 * (t : ℝ) * (k * scale12 * T) = 3 * k * T * (t * scale12) := by ring
      rw [this]
      have h4 : 3 * k * T * ((t : ℝ) * scale12) ≤ 3 * k * T * scale12 ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 3 * k * T * scale12 ^ 2 ≤ 9 * scale12 ^ 2 * T * (k - 2) := by
        have : 0 ≤ scale12 ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hnB : 2 * n * t * scale12 ≤ 4 * scale12 ^ 2 * T := by
    have h1 : (t : ℝ) * scale12 ≤ scale12 ^ 2 := by nlinarith
    have h2 : 2 * (n : ℝ) * ((t : ℝ) * scale12) ≤ 2 * n * scale12 ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * (n : ℝ) * scale12 ^ 2 ≤ 2 * (2 * T) * scale12 ^ 2 := by
      have : 0 ≤ scale12 ^ 2 := by positivity
      nlinarith
    nlinarith
  have hScaledTLeScaledTSq : 13 * scale12 ^ 2 * T ≤ 50 * scale12 ^ 2 * T ^ 2 := by
    have : 0 ≤ scale12 ^ 2 := by positivity
    have : T ≤ T ^ 2 := by nlinarith
    nlinarith
  linarith

end ZeroEstimates.Field
