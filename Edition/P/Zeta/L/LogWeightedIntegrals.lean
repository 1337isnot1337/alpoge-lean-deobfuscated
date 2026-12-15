/- Reading edition
Shows integrability of u·v/μ on (0,∞) for bounded profiles supported in (β1, β2], and
bounds the weighted squared difference of two such profiles by δ²·log(β2/β1).
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace ZetaTheory.RealizationSystem.LogWeightedIntegrals

private theorem integrableOn_prod_div2 {u v : ℝ → ℝ≥0} (hu : Measurable u) (hWitness : Measurable v)
    (hu1 : ∀ μ, u μ ≤ 1) (hv1 : ∀ μ, v μ ≤ 1) {β₁ β₂ : ℝ} (hβ : 0 < β₁) (hβ' : β₁ ≤ β₂)
    (hus : ∀ μ, u μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂) :
    IntegrableOn (fun μ : ℝ => (u μ : ℝ) * v μ / μ) (Set.Ioi 0) := by
  have hw : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc β₁ β₂) :=
    ((continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.2 (ne_of_gt (lt_of_lt_of_le hβ hx.1)) :
        ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc β₁ β₂)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hW : IntegrableOn ((Set.Ioc β₁ β₂).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hw).integrableOn
  refine hW.mono' ((hu.coe_nnreal_real.mul hWitness.coe_nnreal_real).div measurable_id).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_))
  have hμ0 : 0 < μ := hμ
  have hUVNonneg : 0 ≤ (u μ : ℝ) * v μ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hUVNonneg hμ0.le)]
  by_cases hm : μ ∈ Set.Ioc β₁ β₂
  · rw [Set.indicator_of_mem hm, ← one_div]
    exact div_le_div_of_nonneg_right (mul_le_one₀ (by exact_mod_cast hu1 μ) (v μ).2
      (by exact_mod_cast hv1 μ)) hμ0.le
  · have h0 : u μ = 0 := by
      by_contra h; exact hm (hus μ h)
    rw [Set.indicator_of_notMem hm, h0]
    simp

theorem weighted_sq_diff_le_log {f h : ℝ → ℝ≥0} (hf : Measurable f) (hh : Measurable h) (hf1 : ∀ μ, f μ ≤ 1)
    (hHLeOne : ∀ μ, h μ ≤ 1) {β₁ β₂ δ : ℝ} (hβ : 0 < β₁) (hβ' : β₁ ≤ β₂)
    (hSizeS2 : ∀ μ, f μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂) (hSupportH : ∀ μ, h μ ≠ 0 → μ ∈ Set.Ioc β₁ β₂)
    (hd : ∀ μ, |(f μ : ℝ) - h μ| ≤ δ) :
    (∫ μ in Set.Ioi (0 : ℝ), (f μ : ℝ) * f μ / μ) + (∫ μ in Set.Ioi (0 : ℝ), (h μ : ℝ) * h μ / μ) -
      2 * ∫ μ in Set.Ioi (0 : ℝ), (f μ : ℝ) * h μ / μ ≤ δ ^ 2 * Real.log (β₂ / β₁) := by
  have hBetaPos : 0 < β₂ := lt_of_lt_of_le hβ hβ'
  have hFInt := integrableOn_prod_div2 hf hf hf1 hf1 hβ hβ' hSizeS2
  have hHInt := integrableOn_prod_div2 hh hh hHLeOne hHLeOne hβ hβ' hSupportH
  have hFHInt := integrableOn_prod_div2 hf hh hf1 hHLeOne hβ hβ' hSizeS2
  have hw : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc β₁ β₂) :=
    ((continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.2 (ne_of_gt (lt_of_lt_of_le hβ hx.1)) :
        ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc β₁ β₂)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hW : IntegrableOn ((Set.Ioc β₁ β₂).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hw).integrableOn
  have hSumInt : IntegrableOn (fun μ : ℝ => (f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ) (Set.Ioi 0) := hFInt.add hHInt
  have hIntegrable9 : IntegrableOn (fun μ : ℝ => 2 * ((f μ : ℝ) * h μ / μ)) (Set.Ioi 0) := hFHInt.const_mul 2
  rw [← integral_const_mul, ← integral_add hFInt hHInt, ← integral_sub hSumInt hIntegrable9]
  calc ∫ μ in Set.Ioi (0 : ℝ), ((f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ - 2 * ((f μ : ℝ) * h μ / μ))
      ≤ ∫ μ in Set.Ioi (0 : ℝ), δ ^ 2 * (Set.Ioc β₁ β₂).indicator (fun μ : ℝ => μ⁻¹) μ := by
        refine setIntegral_mono_on (hSumInt.sub hIntegrable9) (hW.const_mul _) measurableSet_Ioi
          fun μ hμ => ?_
        have hμ0 : (0 : ℝ) < μ := hμ
        have he : (f μ : ℝ) * f μ / μ + (h μ : ℝ) * h μ / μ - 2 * ((f μ : ℝ) * h μ / μ) =
            ((f μ : ℝ) - h μ) ^ 2 / μ := by ring
        rw [he]
        by_cases hm : μ ∈ Set.Ioc β₁ β₂
        · rw [Set.indicator_of_mem hm, ← div_eq_mul_inv]
          refine div_le_div_of_nonneg_right ?_ hμ0.le
          have := hd μ
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        · have h0 : f μ = 0 := by by_contra h'; exact hm (hSizeS2 μ h')
          have hMuZero : h μ = 0 := by by_contra h'; exact hm (hSupportH μ h')
          rw [Set.indicator_of_notMem hm, h0, hMuZero]
          simp
    _ = δ ^ 2 * Real.log (β₂ / β₁) := by
        rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.2 (show Set.Ioc β₁ β₂ ⊆ Set.Ioi 0 from fun x hx => lt_trans hβ hx.1), ← intervalIntegral.integral_of_le hβ',
          integral_inv_of_pos hβ hBetaPos]

end ZetaTheory.RealizationSystem.LogWeightedIntegrals
