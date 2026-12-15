/- Reading edition
Computes the positive weight excess pointwise, bounds it above and below, and combines
log-inner and mass estimates to compare lower projective profiles with original profile
masses.
-/

module

public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.AuxiliaryBounds.P.ProjectiveFiltrationPairingBound
public import P.AuxiliaryBounds.C.ConeMixingProfilesAndEnergy
public import P.AuxiliaryBounds.C.ConeGramAndScaleArithmetic
public import P.ZeroEstimates.L.LogMeasureTotalMass
public import P.AuxiliaryBounds.C.ConeLayeredDigitSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.CoordinateMasking
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W}
  {n : ℕ} {T scale12 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [Fact p.Prime] in
open ZeroEstimates.Cone in
theorem excess_apply_eq (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max ((N.card : ℝ) * (2 * min ((a m μ - c m μ : ℝ≥0) : ℝ) μ - (a m μ - c m μ : ℝ≥0)) - 2 * μ) 0 := by
  simp only [positiveWeightExcess, Pi.sub_apply, Finset.sum_const, nsmul_eq_mul, Real.coe_toNNReal']

omit [Fact p.Prime] in
open ZeroEstimates.Cone in
theorem excess_bounds_pointwise (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hca : c m μ ≤ a m μ)
    (hk : 3 ≤ N.card) {lo hi : ℝ}
    (hd : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * ((a m μ : ℝ) - c m μ) ∧
      N.card * ((a m μ : ℝ) - c m μ) * μ - (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ ≤
        (positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ : ℝ) * min hi μ := by
  rw [excess_apply_eq]
  have hsub : ((a m μ - c m μ : ℝ≥0) : ℝ) = (a m μ : ℝ) - c m μ := NNReal.coe_sub hca
  rw [hsub]
  have hCardNe2 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  by_cases h0 : (a m μ : ℝ) - c m μ = 0
  · rw [h0]
    have hind : 0 ≤ (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ := by
      by_cases hm : μ ∈ Set.Icc lo hi
      · rw [Set.indicator_of_mem hm]
        have : 0 ≤ hi := le_trans hμ.le hm.2
        positivity
      · rw [Set.indicator_of_notMem hm]
    have hBelowFind : min (0 : ℝ) μ = 0 := min_eq_left hμ.le
    rw [hBelowFind]
    constructor
    · simp only [mul_zero, sub_zero, zero_sub]
      simp [max_eq_right (by linarith : -(2 * μ) ≤ 0)]
    · have : max ((N.card : ℝ) * (2 * 0 - 0) - 2 * μ) 0 = 0 := by
        simp only [mul_zero, sub_zero, zero_sub]; exact max_eq_right (by linarith)
      rw [this]; simp only [mul_zero, zero_mul, zero_sub]; linarith
  · obtain ⟨⟨hlo, hhi⟩, h2, h3⟩ := hd h0
    have hBelowFind : min ((a m μ : ℝ) - c m μ) μ = (a m μ : ℝ) - c m μ := min_eq_left h3
    rw [hBelowFind]
    have hTwoMuLeCardMulDiff : 2 * μ ≤ (N.card : ℝ) * ((a m μ : ℝ) - c m μ) := by
      rw [div_le_iff₀ hCardNe2] at h2; linarith
    have hmax : max ((N.card : ℝ) * (2 * ((a m μ : ℝ) - c m μ) - ((a m μ : ℝ) - c m μ)) - 2 * μ) 0 =
        (N.card : ℝ) * ((a m μ : ℝ) - c m μ) - 2 * μ := by
      rw [max_eq_left] <;> nlinarith
    rw [hmax, Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from ⟨hlo, hhi⟩), min_eq_right hhi]
    constructor
    · linarith
    · nlinarith

open ZeroEstimates.Cone AuxiliaryTheory.CoordinateModels MeasureTheory in
theorem log_inner_excess_lower (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * (∫ μ in admissibleInterval p, ((a m μ : ℝ) - c m μ)) - 2 * hi ^ 2 ≤
      weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m)) (ZeroEstimates.cut2 p fun μ => min hi.toNNReal μ.toNNReal) := by
  have hSetEq10 : admissibleInterval p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure (p := p)
  have hHiPos : 0 < hi := lt_of_lt_of_le hlo hlh
  obtain ⟨B, hB⟩ := ha.2.1
  set k : ℝ := (N.card : ℝ) with hKEqCard
  have hCardNe2 : 0 ≤ k := by positivity
  set d : ℝ → ℝ := fun μ => (a m μ : ℝ) - c m μ with hdDef2
  have hdm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have hDNonneg : ∀ μ, 0 ≤ d μ := fun μ => sub_nonneg.2 (by exact_mod_cast hca μ)
  have hDLeB : ∀ μ, d μ ≤ B := fun μ => by
    have h1 : (a m μ : ℝ) ≤ B := by exact_mod_cast hB m μ
    have h2 : (0 : ℝ) ≤ c m μ := (c m μ).2
    simp only [hdDef2]; linarith
  set f : ℝ → ℝ := fun μ => (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
    (ZeroEstimates.cut2 p (fun μ => min hi.toNNReal μ.toNNReal) μ : ℝ) with hF4
  set g1 : ℝ → ℝ := (Set.Ioo 1 (p : ℝ)).indicator (fun μ => k * d μ * μ) with hDef15
  set g2 : ℝ → ℝ := (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)).indicator (fun μ => 2 * hi * μ) with hG2Def
  have hCutOutWeightEq : weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m)) (ZeroEstimates.cut2 p fun μ => min hi.toNNReal μ.toNNReal) =
      ∫ μ, f μ ∂logMeasure p := by
    simp only [weightInner, hF4]
  have hEval13 : ∀ μ, 0 < μ → (positiveWeightExcess N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := fun μ _ => by
    rw [excess_apply_eq, NNReal.coe_sub (hca μ)]
  have hfr : ∀ μ, f μ = (Set.Ioo 1 (p : ℝ)).indicator
      (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ admissibleInterval p := hSetEq10 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [hF4, ZeroEstimates.cut2, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hHiPos.le, Real.coe_toNNReal _ hμ0.le]
      rw [hEval13 μ hμ0]
    · have hμ' : μ ∉ admissibleInterval p := hSetEq10 ▸ hμ
      simp only [hF4, ZeroEstimates.cut2, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hMaxLeKMulD : ∀ μ, 0 < μ → max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 ≤ k * d μ := by
    intro μ hμ0
    have := (excess_bounds_pointwise N a c m hμ0 (hca μ) hk (hd μ)).1
    rw [hEval13 μ hμ0] at this; exact this
  have hfg : ∀ μ, g1 μ - g2 μ ≤ f μ := by
    intro μ
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      have h2 := (excess_bounds_pointwise N a c m hμ0 (hca μ) hk (hd μ)).2
      rw [hEval13 μ hμ0] at h2
      have hg2 : g2 μ = (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ := by
        simp only [hG2Def]
        by_cases hI : μ ∈ Set.Icc lo hi
        · rw [Set.indicator_of_mem hI, Set.indicator_of_mem (show μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ) from ⟨hI, hμ⟩)]
        · rw [Set.indicator_of_notMem hI,
            Set.indicator_of_notMem (fun (h : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) => hI h.1)]
      rw [hg2, Set.indicator_of_mem hμ]
      simp only [hDef15, Set.indicator_of_mem hμ]
      exact h2
    · simp only [hDef15, hG2Def, Set.indicator_of_notMem hμ,
        Set.indicator_of_notMem (fun (h : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) => hμ h.2)]
      simp
  have hIntegrableGOne : Integrable g1 (logMeasure p) := by
    refine Integrable.of_bound (((measurable_const.mul hdm).mul measurable_id).indicator
      measurableSet_Ioo).aestronglyMeasurable (k * B * p) (Filter.Eventually.of_forall fun μ => ?_)
    simp only [hDef15]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by
        have := hDNonneg μ; have : (0 : ℝ) ≤ μ := le_of_lt (lt_trans zero_lt_one hμ.1); positivity)]
      have hB0 : (0 : ℝ) ≤ B := B.2
      have := hDLeB μ
      have h1 : k * d μ ≤ k * B := mul_le_mul_of_nonneg_left this hCardNe2
      have h2 : 0 ≤ k * d μ := mul_nonneg hCardNe2 (hDNonneg μ)
      nlinarith [hμ.1, hμ.2]
    · rw [Set.indicator_of_notMem hμ, norm_zero]
      have hB0 : (0 : ℝ) ≤ B := B.2
      positivity
  have hIntegrableGTwo : Integrable g2 (logMeasure p) := by
    refine Integrable.of_bound ((measurable_const.mul measurable_id).indicator
      (measurableSet_Icc.inter measurableSet_Ioo)).aestronglyMeasurable (2 * hi * hi)
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [hG2Def]
    by_cases hμ : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hμ.1.1])]
      nlinarith [hμ.1.2, hμ.1.1]
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hfi : Integrable f (logMeasure p) := by
    have hmeas : Measurable fun μ => (Set.Ioo 1 (p : ℝ)).indicator
        (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ) μ := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Measurable.mul ?_ (measurable_const.min measurable_id)
      exact ((measurable_const.mul ((measurable_const.mul (hdm.min measurable_id)).sub hdm)).sub
        (measurable_const.mul measurable_id)).max measurable_const
    refine Integrable.of_bound (hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun μ => (hfr μ).symm))
      (k * B * hi) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs]
      have h0 : 0 ≤ max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := le_max_right _ _
      have hm0 : 0 ≤ min hi μ := le_min hHiPos.le hμ0.le
      rw [abs_of_nonneg (mul_nonneg h0 hm0)]
      have h1 := hMaxLeKMulD μ hμ0
      have h2 : k * d μ ≤ k * B := mul_le_mul_of_nonneg_left (hDLeB μ) hCardNe2
      have h3 : min hi μ ≤ hi := min_le_left _ _
      calc max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ ≤ (k * B) * hi :=
            mul_le_mul (h1.trans h2) h3 hm0 (by have : (0 : ℝ) ≤ B := B.2; positivity)
        _ = k * B * hi := rfl
    · rw [Set.indicator_of_notMem hμ, norm_zero]
      have : (0 : ℝ) ≤ B := B.2
      positivity
  have hGOneSupport : ∀ μ, g1 μ ≠ 0 → 1 < μ ∧ μ < p := fun μ h => by
    by_contra hc'
    exact h (by simp only [hDef15]; exact Set.indicator_of_notMem (show μ ∉ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm) _)
  have h1 : ∫ μ, g1 μ ∂logMeasure p = k * ∫ μ in admissibleInterval p, d μ := by
    rw [integral_logMeasure_eq hGOneSupport]
    have : ∫ μ in Set.Ioi (0 : ℝ), g1 μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioo 1 (p : ℝ)).indicator (fun μ => k * d μ) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [hDef15]
      by_cases hm : μ ∈ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 (show Set.Ioo 1 (p : ℝ) ⊆ Set.Ioi 0 from fun x hx => lt_trans zero_lt_one hx.1), hSetEq10,
      integral_const_mul]
  have h2 : ∫ μ, g2 μ ∂logMeasure p ≤ 2 * hi ^ 2 := by
    have hGTwoSupport : ∀ μ, g2 μ ≠ 0 → 1 < μ ∧ μ < p := fun μ h => by
      by_contra hc'
      exact h (by
        simp only [hG2Def]
        exact Set.indicator_of_notMem (show μ ∉ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm.2) _)
    rw [integral_logMeasure_eq hGTwoSupport]
    have : ∫ μ in Set.Ioi (0 : ℝ), g2 μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)).indicator (fun _ => 2 * hi) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [hG2Def]
      by_cases hm : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Ioo), setIntegral_const, smul_eq_mul]
    have hsub : Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) ⊆ Set.Icc lo hi := fun x hx => hx.2.1
    have hmono : volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ))) ≤ hi - lo := by
      calc _ ≤ volume.real (Set.Icc lo hi) := measureReal_mono hsub measure_Icc_lt_top.ne
        _ = hi - lo := Real.volume_real_Icc_of_le hlh
    have hnn : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ))) := measureReal_nonneg
    nlinarith
  calc k * (∫ μ in admissibleInterval p, d μ) - 2 * hi ^ 2 ≤ ∫ μ, g1 μ ∂logMeasure p - ∫ μ, g2 μ ∂logMeasure p := by
        rw [h1]; exact sub_le_sub_left h2 _
    _ = ∫ μ, (g1 μ - g2 μ) ∂logMeasure p := (integral_sub hIntegrableGOne hIntegrableGTwo).symm
    _ ≤ ∫ μ, f μ ∂logMeasure p := integral_mono (hIntegrableGOne.sub hIntegrableGTwo) hfi fun μ => hfg μ
    _ = _ := hCutOutWeightEq.symm

open ZeroEstimates.Cone AuxiliaryTheory.CoordinateModels MeasureTheory in
theorem excess_weight_le (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi scale12 : ℝ}
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) (hLowerBound17 : ∀ μ, (a m μ : ℝ) ≤ scale12) :
    weightMass p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m)) ≤ N.card * scale12 * Real.log p := by
  have hSetEq10 : admissibleInterval p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure (p := p)
  have hBoundNonneg4 : 0 ≤ scale12 := le_trans (a m 0).2 (hLowerBound17 0)
  have hCutOutWeightLe : ∀ μ, (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m) μ : ℝ) ≤ N.card * scale12 := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ admissibleInterval p := hSetEq10 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [ZeroEstimates.cut2, Set.indicator_of_mem hμ']
      have h1 := (excess_bounds_pointwise N a c m hμ0 (hca μ) hk (hd μ)).1
      have h2 : (a m μ : ℝ) - c m μ ≤ scale12 := by
        have := hLowerBound17 μ; have : (0 : ℝ) ≤ c m μ := (c m μ).2; linarith
      have h3 : (N.card : ℝ) * ((a m μ : ℝ) - c m μ) ≤ N.card * scale12 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · have hμ' : μ ∉ admissibleInterval p := hSetEq10 ▸ hμ
      rw [ZeroEstimates.cut2, Set.indicator_of_notMem hμ', NNReal.coe_zero]
      positivity
  calc weightMass p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m))
      ≤ ∫ _, (N.card * scale12 : ℝ) ∂logMeasure p :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hCutOutWeightLe)
    _ = N.card * scale12 * Real.log p := by
        rw [integral_const, smul_eq_mul, ZeroEstimates.WeightSum.logMeasure_real_univ]; ring

open ZeroEstimates.Cone AuxiliaryTheory.CoordinateModels MeasureTheory in
theorem mass_lower_profile_ge (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ admissibleInterval p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    (N.card : ℝ) * mass2 p n c ≤ mass2 p n (lowerProjectiveProfile N (fun _ => a) fun _ => c) := by
  obtain ⟨-, hC⟩ := constant_mix_formula (N := N) hW ha hc hac hk hd
  have hCombinedProperty : IsDecreasingProfile n (lowerProjectiveProfile N (fun _ => a) fun _ => c) :=
    isDecreasingProfile_lowerMix hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  simp only [Cone.mass2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [weightMass]
  rw [← integral_const_mul]
  refine integral_mono ((integrable_admissibleWeight (isWindowWeight_cut hc i).1).const_mul _) (integrable_admissibleWeight (isWindowWeight_cut hCombinedProperty i).1) fun μ => ?_
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    rw [(hC i μ hμ).2]
    push_cast
    have : (0 : ℝ) ≤ transferAmount N.card a c i μ := NNReal.coe_nonneg _
    have : (0 : ℝ) ≤ N.card := by positivity
    nlinarith
  · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]

open Classical ZeroEstimates.Cone AuxiliaryTheory.CoordinateModels in
theorem combined_mass_estimate (hW : StandardWindowConventions) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hb : ∀ α, IsDecreasingProfile n (b α)) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hk : 3 ≤ N.card)
    (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12) :
    2 * N.card * (hi * coneMassSum p n (fun b' : σ₁ => b (some (.inr b'))) + windowedProfileGap p n (b none) (b (some (.inr j)))) -
        100 * scale12 ^ 2 * T ^ 2 ≤
      2 * (hi.toNNReal * mass2 p n (lowerProjectiveProfile N (fun _ => b none) fun _ => b (some (.inr j))) +
          ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => b none) - fun _ => b (some (.inr j))) m))
            (ZeroEstimates.cut2 p fun μ => min hi.toNNReal μ.toNNReal) +
          N.card * hi.toNNReal * ∑ b' ∈ Finset.univ.filter (· ≠ j), mass2 p n (b (some (.inr b'))) -
          3 * hi.toNNReal * totalDefectLogIntegral p n N (fun _ => b none) (fun _ => b (some (.inr j))) / (N.card - 2)) := by
  set a := b none with hAEq7
  set c := b (some (.inr j)) with hcEq
  have ha := hb none
  have hc := hb (some (.inr j))
  have hHiPos : 0 < hi := lt_of_lt_of_le hlo hlh
  have hBoundNonneg4 : 0 ≤ scale12 := le_trans hHiPos.le hhi
  have ht : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hHiPos.le
  rw [ht]
  have hThreeLeCardN : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  set k : ℝ := (N.card : ℝ) with hKEqCard
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := hEval13
  have hC : k * mass2 p n c ≤ mass2 p n (lowerProjectiveProfile N (fun _ => a) fun _ => c) := by
    refine mass_lower_profile_ge N hW ha hc (fun i μ _ => hint i μ) hk fun m μ _ => ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · left; exact_mod_cast (sub_eq_zero.1 h0)
    · right; exact (hEval13 m μ h0).2
  have hP : k * windowedProfileGap p n a c - 2 * n * hi ^ 2 ≤
      ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m))
        (ZeroEstimates.cut2 p fun μ => min hi.toNNReal μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n, k * (∫ μ in admissibleInterval p, ((a m μ : ℝ) - c m μ)) - 2 * hi ^ 2 ≤
        weightInner p (ZeroEstimates.cut2 p (positiveWeightExcess N ((fun _ => a) - fun _ => c) m)) (ZeroEstimates.cut2 p fun μ => min hi.toNNReal μ.toNNReal) :=
      fun m _ => log_inner_excess_lower N hW ha hc m (hca m) hk hlo hlh (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    simp only [windowedProfileGap]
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
      fun m _ => excess_weight_le N hW m (hca m) hk (hd m) (fun μ => hLowerBound17 none m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * scale12 * Real.log p) ≤ k * scale12 * T := by
      have : 0 ≤ k * scale12 := by positivity
      nlinarith
    simp only [totalDefectLogIntegral]
    linarith
  have hG' : 3 * hi * totalDefectLogIntegral p n N (fun _ => a) (fun _ => c) / (k - 2) ≤ 9 * scale12 ^ 2 * T := by
    have hKSubTwoPos : 0 < k - 2 := by linarith
    rw [div_le_iff₀ hKSubTwoPos]
    have h1 : 3 * hi * totalDefectLogIntegral p n N (fun _ => a) (fun _ => c) ≤ 3 * hi * (k * scale12 * T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : hi * scale12 ≤ scale12 ^ 2 := by nlinarith
    have hTNonneg : 0 ≤ T := by linarith
    have h3 : 3 * hi * (k * scale12 * T) ≤ 9 * scale12 ^ 2 * T * (k - 2) := by
      have : 3 * hi * (k * scale12 * T) = 3 * k * T * (hi * scale12) := by ring
      rw [this]
      have h4 : 3 * k * T * (hi * scale12) ≤ 3 * k * T * scale12 ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 3 * k * T * scale12 ^ 2 ≤ 9 * scale12 ^ 2 * T * (k - 2) := by
        have : 0 ≤ scale12 ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hsplit : coneMassSum p n (fun b' : σ₁ => b (some (.inr b'))) =
      mass2 p n c + ∑ b' ∈ Finset.univ.filter (· ≠ j), mass2 p n (b (some (.inr b'))) := by
    rw [Finset.filter_ne', coneMassSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hsplit]
  have hSumLeScaleSqTSq : 4 * n * hi ^ 2 + 18 * scale12 ^ 2 * T ≤ 100 * scale12 ^ 2 * T ^ 2 := by
    have h1 : hi ^ 2 ≤ scale12 ^ 2 := by nlinarith
    have h2 : (n : ℝ) * hi ^ 2 ≤ 2 * T * scale12 ^ 2 := by nlinarith
    have h3 : T ≤ T ^ 2 := by nlinarith
    have h4 : scale12 ^ 2 * T ≤ scale12 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have hScaledComparison : hi * (k * mass2 p n c) ≤ hi * mass2 p n (lowerProjectiveProfile N (fun _ => a) fun _ => c) :=
    mul_le_mul_of_nonneg_left hC hHiPos.le
  nlinarith

end ZeroEstimates.CoordinateMasking
