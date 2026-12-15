/- Reading edition
Defines a mass transfer μ/k between consecutive decreasing profiles and shows that it
preserves monotonicity. The log-density Gram sum then improves by at least 2/k times the
windowed profile gap.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.C.ConeMixingProfilesAndEnergy
import P.PrimeCoordinates.L.LogCircleMeasureUniqueness
import P.AuxiliaryBounds.D.DyadicWindowApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.MassTransfer
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

section BasicLemmas

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

theorem transferAmount_props (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hEval13 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (m : ℕ) (μ : ℝ) :
    (Cone.transferAmount k a c m μ : ℝ) + c m μ ≤ a m μ ∧ (Cone.transferAmount k a c m μ : ℝ) ≤ hi / k ∧
      (Cone.transferAmount k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hhi : 0 ≤ hi / k := div_nonneg (hlo.le.trans hlh) hk'.le
  by_cases h : a m μ = c m μ
  · exact ⟨by simp [Cone.transferAmount, h], by simpa [Cone.transferAmount, h] using hhi, by simp [Cone.transferAmount, h]⟩
  · have hd : (a m μ : ℝ) - c m μ ≠ 0 := by
      intro h0
      exact h (NNReal.coe_injective (by linarith))
    obtain ⟨⟨hMuLower3, hMuUpper⟩, h2, -⟩ := hEval13 m μ hd
    have hμ : 0 < μ := hlo.trans_le hMuLower3
    have ht : (Cone.transferAmount k a c m μ : ℝ) = μ / k := by
      simp only [Cone.transferAmount, h, ite_false, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    rw [ht]
    refine ⟨?_, div_le_div_of_nonneg_right hMuUpper hk'.le, rfl⟩
    have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) hk'.le
    linarith

theorem decreasing_after_transfer (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi) (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (hEval13 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    IsDecreasingProfile n (a - Cone.transferAmount k a c) ∧ IsDecreasingProfile n (c + Cone.transferAmount k a c) := by
  have htc : ∀ m μ, Cone.transferAmount k a c m μ + c m μ ≤ a m μ := fun m μ => by
    have := (transferAmount_props hk hlo hlh hEval13 m μ).1
    exact_mod_cast this
  have hConeMeasurable2 : ∀ m, Measurable (Cone.transferAmount k a c m) := fun m => by
    unfold Cone.transferAmount
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  have hConeEventuallyZero : ∀ m, n ≤ m → Cone.transferAmount k a c m = 0 := fun m hm => by
    funext μ
    simp [Cone.transferAmount, ha.2.2.2 m hm, hc.2.2.2 m hm]
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (hConeMeasurable2 m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (hConeMeasurable2 m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩⟩
  · exact (tsub_le_self).trans (hB m μ)
  · simp only [Pi.sub_apply]
    calc a (m + 1) μ - Cone.transferAmount k a c (m + 1) μ ≤ a (m + 1) μ := tsub_le_self
      _ ≤ c m μ := (hac m μ).2
      _ ≤ a m μ - Cone.transferAmount k a c m μ := le_tsub_of_add_le_left (htc m μ)
  · funext μ
    simp [ha.2.2.2 m hm, hConeEventuallyZero m hm]
  · simp only [Pi.add_apply]
    rw [add_comm]
    exact (htc m μ).trans (hB m μ)
  · simp only [Pi.add_apply]
    calc c (m + 1) μ + Cone.transferAmount k a c (m + 1) μ ≤ a (m + 1) μ := by rw [add_comm]; exact htc (m + 1) μ
      _ ≤ c m μ := (hac m μ).2
      _ ≤ c m μ + Cone.transferAmount k a c m μ := le_self_add
  · funext μ
    simp [hc.2.2.2 m hm, hConeEventuallyZero m hm]

end BasicLemmas


section Integrals

open MeasureTheory

private theorem integral_logMeasure_eq3 {p : ℕ} (g : ℝ → ℝ) :
    ∫ μ, g μ ∂PrimeCoordinates.logMeasure p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : PrimeCoordinates.logMeasure p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

private theorem integrable_of_bounded_logMeasure {p : ℕ} {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ μ, |f μ| ≤ C) : Integrable f (PrimeCoordinates.logMeasure p) := by
  have := AuxiliaryTheory.CoordinateModels.ProjectionDecomposition.is_finite_measure_log_measure3 (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using h μ)

private theorem integrable_indicator_sq {p : ℕ} {I : Set ℝ} (hI : MeasurableSet I) {h : ℝ → ℝ≥0}
    (hh : Measurable h) {B : ℝ≥0} (hB : ∀ μ, h μ ≤ B) :
    Integrable (fun μ => ((I.indicator h μ : ℝ≥0) : ℝ) * (I.indicator h μ)) (PrimeCoordinates.logMeasure p) := by
  have hm : Measurable (I.indicator h) := hh.indicator hI
  refine integrable_of_bounded_logMeasure (hm.coe_nnreal_real.mul hm.coe_nnreal_real) (B * B) fun μ => ?_
  have h1 : I.indicator h μ ≤ B := by
    by_cases hμ : μ ∈ I
    · rw [Set.indicator_of_mem hμ]; exact hB μ
    · rw [Set.indicator_of_notMem hμ]; exact bot_le
  have h2 : ((I.indicator h μ : ℝ≥0) : ℝ) ≤ B := by exact_mod_cast h1
  have h0 := (I.indicator h μ).2
  have hB0 := B.2
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end Integrals

section BasicLemmas

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

open MeasureTheory

private theorem logInner_transfer_gain (hSetEq10 : AuxiliaryTheory.CoordinateModels.admissibleInterval p = Set.Ioo 1 (p : ℝ)) (hk : 0 < k)
    {f g t : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (ht : Measurable t) {B : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (htf : ∀ μ, (t μ : ℝ) + g μ ≤ f μ)
    (htd : ∀ μ, (t μ : ℝ) * ((f μ : ℝ) - g μ) = μ / k * ((f μ : ℝ) - g μ)) :
    AuxiliaryTheory.CoordinateModels.weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p f) + AuxiliaryTheory.CoordinateModels.weightInner p (ZeroEstimates.cut2 p g) (ZeroEstimates.cut2 p g) -
        2 / k * ∫ μ in AuxiliaryTheory.CoordinateModels.admissibleInterval p, ((f μ : ℝ) - g μ) ≤
      AuxiliaryTheory.CoordinateModels.weightInner p (ZeroEstimates.cut2 p (f - t)) (ZeroEstimates.cut2 p (f - t)) +
        AuxiliaryTheory.CoordinateModels.weightInner p (ZeroEstimates.cut2 p (g + t)) (ZeroEstimates.cut2 p (g + t)) := by
  set I : Set ℝ := Set.Ioo 1 (p : ℝ) with hI
  have hIm : MeasurableSet I := measurableSet_Ioo
  have hCutOutEqIndicator : ∀ h : ℝ → ℝ≥0, ZeroEstimates.cut2 p h = I.indicator h := fun h => by simp only [ZeroEstimates.cut2, hSetEq10, hI]
  have hTLeF : ∀ μ, t μ ≤ f μ := fun μ => by
    have := htf μ; have := (g μ).2; exact_mod_cast (by linarith : (t μ : ℝ) ≤ f μ)
  have hGLeF : ∀ μ, g μ ≤ f μ := fun μ => by
    have := htf μ; have := (t μ).2; exact_mod_cast (by linarith : (g μ : ℝ) ≤ f μ)
  set q : ℝ → ℝ := I.indicator fun μ => (t μ : ℝ) * ((f μ : ℝ) - g μ) with hq
  have hIntegralQEq : ∫ μ, q μ ∂PrimeCoordinates.logMeasure p = 1 / k * ∫ μ in AuxiliaryTheory.CoordinateModels.admissibleInterval p, ((f μ : ℝ) - g μ) := by
    rw [integral_logMeasure_eq3, hSetEq10, ← integral_const_mul]
    have h1 : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ⁻¹ * q μ = I.indicator (fun μ => 1 / k * ((f μ : ℝ) - g μ)) μ := by
      intro μ hμ
      have hμ0 : μ ≠ 0 := (lt_of_lt_of_le zero_lt_one hμ.1).ne'
      by_cases hMuMem8 : μ ∈ I
      · rw [hq, Set.indicator_of_mem hMuMem8, Set.indicator_of_mem hMuMem8, htd μ]
        field_simp
      · rw [hq, Set.indicator_of_notMem hMuMem8, Set.indicator_of_notMem hMuMem8, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ico h1, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 Set.Ioo_subset_Ico_self]
  have iq : Integrable q (PrimeCoordinates.logMeasure p) := by
    refine integrable_of_bounded_logMeasure ((ht.coe_nnreal_real.mul
      (hf.coe_nnreal_real.sub hg.coe_nnreal_real)).indicator hIm) (B * B) fun μ => ?_
    by_cases hμ : μ ∈ I
    · simp only [hq, Set.indicator_of_mem hμ]
      have h1 : (t μ : ℝ) ≤ B := by exact_mod_cast (hTLeF μ).trans (hfB μ)
      have h2 : (f μ : ℝ) ≤ B := by exact_mod_cast hfB μ
      have h3 : (g μ : ℝ) ≤ f μ := by exact_mod_cast hGLeF μ
      have h4 := (t μ).2
      have h5 := (g μ).2
      have hB0 := B.2
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · simp only [hq, Set.indicator_of_notMem hμ, abs_zero]; positivity
  have hFIntegrable := integrable_indicator_sq (p := p) hIm hf hfB
  have hGIntegrable := integrable_indicator_sq (p := p) hIm hg fun μ => (hGLeF μ).trans (hfB μ)
  have hFSubTIntegrable := integrable_indicator_sq (p := p) hIm (hf.sub ht) fun μ => tsub_le_self.trans (hfB μ)
  have hGAddTIntegrable := integrable_indicator_sq (p := p) hIm (hg.add ht) (B := B) fun μ => by
    have := htf μ
    have h2 : ((g μ + t μ : ℝ≥0) : ℝ) ≤ f μ := by push_cast; linarith
    exact (by exact_mod_cast h2 : g μ + t μ ≤ f μ).trans (hfB μ)
  have e1 : 2 / (k : ℝ) * ∫ μ in AuxiliaryTheory.CoordinateModels.admissibleInterval p, ((f μ : ℝ) - g μ) = 2 * ∫ μ, q μ ∂PrimeCoordinates.logMeasure p := by
    rw [hIntegralQEq]; ring
  have hsub := integral_sub (μ := PrimeCoordinates.logMeasure p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) + ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ))
    (g := fun μ => 2 * q μ) (hFIntegrable.add hGIntegrable) (iq.const_mul 2)
  have hIntegralAddFSq := integral_add (μ := PrimeCoordinates.logMeasure p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ))
    (g := fun μ => ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ)) hFIntegrable hGIntegrable
  have hIntegralAddFSubTSq := integral_add (μ := PrimeCoordinates.logMeasure p)
    (f := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ))
    (g := fun μ => ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ)) hFSubTIntegrable hGAddTIntegrable
  have hIntegralTwoMulQ := integral_const_mul (μ := PrimeCoordinates.logMeasure p) (2 : ℝ) q
  have hmono := integral_mono (μ := PrimeCoordinates.logMeasure p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) +
      ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ) - 2 * q μ)
    (g := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ) +
      ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ))
    ((hFIntegrable.add hGIntegrable).sub (iq.const_mul 2)) (hFSubTIntegrable.add hGAddTIntegrable) (fun μ => ?_)
  · unfold AuxiliaryTheory.CoordinateModels.weightInner
    simp only [hCutOutEqIndicator]
    rw [e1]
    linarith
  dsimp only
  by_cases hμ : μ ∈ I
  · rw [hq]
    simp only [Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
    rw [NNReal.coe_sub (hTLeF μ), NNReal.coe_add]
    nlinarith [sq_nonneg (t μ : ℝ)]
  · rw [hq]
    simp [Set.indicator_of_notMem hμ]

theorem blockMinGram_transfer_gain (hW : StandardWindowConventions) (hk : 0 < k) (hlo : 0 < lo) (ha : IsDecreasingProfile n a)
    (hc : IsDecreasingProfile n c) (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (hEval13 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    Cone.blockMinGram p n a a + Cone.blockMinGram p n c c - 2 / k * windowedProfileGap p n a c ≤
      Cone.blockMinGram p n (a - Cone.transferAmount k a c) (a - Cone.transferAmount k a c) +
        Cone.blockMinGram p n (c + Cone.transferAmount k a c) (c + Cone.transferAmount k a c) := by
  obtain ⟨B, hB⟩ := ha.2.1
  have hKPosReal : (0 : ℝ) < k := by exact_mod_cast hk
  have hConeBounds : ∀ m μ, (Cone.transferAmount k a c m μ : ℝ) + c m μ ≤ a m μ ∧
      (Cone.transferAmount k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
    intro m μ
    by_cases he : a m μ = c m μ
    · have hASubCEqZero : (a m μ : ℝ) - c m μ = 0 := by rw [he]; ring
      have hConeEqZero : Cone.transferAmount k a c m μ = 0 :=  by simp [Cone.transferAmount, he]
      rw [hConeEqZero, hASubCEqZero, NNReal.coe_zero, zero_add, mul_zero, mul_zero]
      exact ⟨by exact_mod_cast (hac m μ).1, rfl⟩
    · have hASubCNeZero : (a m μ : ℝ) - c m μ ≠ 0 := fun h0 => he (NNReal.coe_injective (by linarith))
      obtain ⟨⟨hMuLower3, -⟩, h2, -⟩ := hEval13 m μ hASubCNeZero
      have hμ : 0 < μ := lt_of_lt_of_le hlo hMuLower3
      have ht : (Cone.transferAmount k a c m μ : ℝ) = μ / k := by
        have hConeEqMuDivK : Cone.transferAmount k a c m μ = μ.toNNReal / k := by simp [Cone.transferAmount, he]
        rw [hConeEqMuDivK, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
      rw [ht]
      refine ⟨?_, rfl⟩
      have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) hKPosReal.le
      linarith
  have hmeas : ∀ m, Measurable (Cone.transferAmount k a c m) := fun m =>
    Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  unfold Cone.blockMinGram windowedProfileGap
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => logInner_transfer_gain (hW.1 p) hk (ha.1 m) (hc.1 m) (hmeas m) (hB m)
    (fun μ => (hConeBounds m μ).1) (fun μ => (hConeBounds m μ).2)

end BasicLemmas


private theorem logMeasure_univ_eq_log {p : ℕ} [Fact p.Prime] : (logMeasure p).real Set.univ = Real.log p := by
  have h1 : (logMeasure p).real Set.univ = ((logMeasure p).map Real.log).real Set.univ := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  have hLogPNonneg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, LogCircle.map_logMeasure_log, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero,
    ENNReal.toReal_ofReal hLogPNonneg]

theorem subspaceDistSq_le_of_pointwise {p n : ℕ} [Fact p.Prime] {f g : ℕ → ℝ → ℝ≥0} {C : ℝ}
    (h : ∀ m μ, |(f m μ : ℝ) - g m μ| ≤ C) :
    Cone.logDistanceSq2 p n f g ≤ n * (C ^ 2 * Real.log p) := by
  have := AuxiliaryTheory.CoordinateModels.ProjectionDecomposition.is_finite_measure_log_measure3 (p := p)
  have hi : ∀ i, CoordinateModels.weightDistSq p (ZeroEstimates.cut2 p (f i)) (ZeroEstimates.cut2 p (g i)) ≤ C ^ 2 * Real.log p := by
    intro i
    have hc : ∫ _μ, (C ^ 2) ∂logMeasure p = C ^ 2 * Real.log p := by
      simp only [MeasureTheory.integral_const, smul_eq_mul, logMeasure_univ_eq_log]
      ring
    rw [← hc]
    refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
      (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
    have hb : |(ZeroEstimates.cut2 p (f i) μ : ℝ) - ZeroEstimates.cut2 p (g i) μ| ≤ C := by
      by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p
      · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
        exact h i μ
      · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, sub_self, abs_zero, NNReal.coe_zero]
        exact (abs_nonneg _).trans (h i μ)
    dsimp only
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  calc Cone.logDistanceSq2 p n f g ≤ ∑ _i ∈ Finset.range n, C ^ 2 * Real.log p := Finset.sum_le_sum fun i _ => hi i
    _ = n * (C ^ 2 * Real.log p) := by simp

end ZeroEstimates.MassTransfer
