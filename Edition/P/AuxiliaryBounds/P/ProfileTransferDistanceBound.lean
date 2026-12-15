/- Reading edition
Bounds k times the square root of the summed subspace distances caused by transferring
mass between two decreasing profiles by twice the matrix scale bound times T, under gap
and ordering hypotheses.
-/

module

public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.S.ShearedConeFibreInterpolation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {p : ℕ} [Fact p.Prime]

theorem transfer_subspaceDistSq_sqrt_le (hW : StandardWindowConventions) {n : ℕ} {T scale12 lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, IsDecreasingProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ scale12)
    (hac : ∀ i, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (hEval13 : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, Cone.logDistanceSq2 p n ((Function.update (Function.update A α (A α - Cone.transferAmount k (A α) (A γ))) γ
        (A γ + Cone.transferAmount k (A α) (A γ))) β) (A β)) ≤ 2 * scale12 * T := by
  set s := Cone.transferAmount k (A α) (A γ) with hsDef2
  set A' := Function.update (Function.update A α (A α - s)) γ (A γ + s) with hADef4
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hHiPos : 0 < hi := lt_of_lt_of_le hlo hlh
  have hMulSpecPos : 0 < scale12 := lt_of_lt_of_le hHiPos hhi
  set cc : ℝ := hi / (k : ℝ) ^ 2 with hRatioEq3
  have hCcNonneg : 0 ≤ cc := div_nonneg hHiPos.le (sq_nonneg _)
  have hSupportAndValue : ∀ i μ, (s i μ : ℝ) ≠ 0 → lo ≤ μ ∧ μ ≤ hi ∧ (s i μ : ℝ) = μ / k := by
    intro i μ h
    have hAlphaGammaNe : A α i μ ≠ A γ i μ := by
      intro he; apply h; simp [hsDef2, Cone.transferAmount, he]
    have hg : (A α i μ : ℝ) - A γ i μ ≠ 0 := sub_ne_zero.mpr (NNReal.coe_injective.ne hAlphaGammaNe)
    obtain ⟨⟨h1, h2⟩, -, -⟩ := hEval13 i μ hg
    refine ⟨h1, h2, ?_⟩
    simp only [hsDef2, Cone.transferAmount, if_neg hAlphaGammaNe, NNReal.coe_div,
      Real.coe_toNNReal _ (hlo.le.trans h1), NNReal.coe_natCast]
  have hw : ∀ i μ (x : ℝ), 0 ≤ x → x ≤ s i μ → μ⁻¹ * x ^ 2 ≤ (Set.Icc lo hi).indicator (fun _ => cc) μ := by
    intro i μ x hx0 hxs
    by_cases h : (s i μ : ℝ) = 0
    · have hx : x = 0 := le_antisymm (h ▸ hxs) hx0
      rw [hx]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact Set.indicator_nonneg (fun _ _ => hCcNonneg) μ
    · obtain ⟨h1, h2, h3⟩ := hSupportAndValue i μ h
      have hμ : 0 < μ := hlo.trans_le h1
      rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨h1, h2⟩)]
      have hxk : x ≤ μ / k := h3 ▸ hxs
      calc μ⁻¹ * x ^ 2 ≤ μ⁻¹ * (μ / k) ^ 2 := by gcongr
        _ = μ / (k : ℝ) ^ 2 := by field_simp
        _ ≤ cc := by rw [hRatioEq3]; gcongr
  have hconv : ∀ g : ℝ → ℝ, ∫ μ, g μ ∂logMeasure p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
    intro g
    have hm : logMeasure p = (MeasureTheory.volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
        (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
    rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
      (measurable_real_toNNReal.comp measurable_inv)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.mpr (zero_le_one.trans hμ.1))]
  set J : ℝ := ∫ μ in Set.Ico (1 : ℝ) p, (Set.Icc lo hi).indicator (fun _ => cc) μ with hJDef3
  have hD : ∀ (f g : ℝ → ℝ≥0) (i : ℕ), (∀ μ, |(f μ : ℝ) - g μ| ≤ s i μ) → AuxiliaryTheory.CoordinateModels.weightDistSq p f g ≤ J := by
    intro f g i hfg
    show ∫ μ, ((f μ : ℝ) - g μ) ^ 2 ∂logMeasure p ≤ J
    rw [hconv, hJDef3]
    refine MeasureTheory.integral_mono_of_nonneg ?_
      ((MeasureTheory.integrable_const cc).indicator measurableSet_Icc) ?_
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ico] with μ hμ
      exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hμ.1)) (sq_nonneg _)
    · filter_upwards with μ
      rw [← sq_abs]
      exact hw i μ _ (abs_nonneg _) (hfg μ)
  have hJLeHiSqDivKSq : J ≤ hi ^ 2 / (k : ℝ) ^ 2 := by
    rw [hJDef3, MeasureTheory.integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
      MeasureTheory.measureReal_restrict_apply measurableSet_Icc]
    calc MeasureTheory.volume.real (Set.Icc lo hi ∩ Set.Ico 1 (p : ℝ)) * cc ≤ (hi - lo) * cc := by
          gcongr
          calc _ ≤ MeasureTheory.volume.real (Set.Icc lo hi) := MeasureTheory.measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne
            _ = hi - lo := Real.volume_real_Icc_of_le hlh
      _ ≤ hi * cc := by gcongr; linarith
      _ = hi ^ 2 / (k : ℝ) ^ 2 := by rw [hRatioEq3]; ring
  have hAPrimeGamma : A' γ = A γ + s := by rw [hADef4, Function.update_self]
  have hAPrimeAlpha : A' α = A α - s := by rw [hADef4, Function.update_of_ne hαγ, Function.update_self]
  have hAPrimeElsewhere : ∀ β, β ≠ α → β ≠ γ → A' β = A β := by
    intro β hβα hBetaNeGamma; rw [hADef4, Function.update_of_ne hBetaNeGamma, Function.update_of_ne hβα]
  have hCutOutSubBound : ∀ i μ, |(ZeroEstimates.cut2 p ((A α - s) i) μ : ℝ) - ZeroEstimates.cut2 p (A α i) μ| ≤ s i μ := by
    intro i μ
    by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.sub_apply]
      have h1 : ((A α i μ - s i μ : ℝ≥0) : ℝ) ≤ A α i μ := NNReal.coe_le_coe.mpr tsub_le_self
      have h2 : (A α i μ : ℝ) ≤ ((A α i μ - s i μ : ℝ≥0) : ℝ) + s i μ := by exact_mod_cast le_tsub_add
      exact abs_le.mpr ⟨by linarith, by linarith [NNReal.coe_nonneg (s i μ)]⟩
    · simp [ZeroEstimates.cut2, hμ]
  have hCutOutAddBound : ∀ i μ, |(ZeroEstimates.cut2 p ((A γ + s) i) μ : ℝ) - ZeroEstimates.cut2 p (A γ i) μ| ≤ s i μ := by
    intro i μ
    by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.add_apply]
      rw [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg _)]
    · simp [ZeroEstimates.cut2, hμ]
  have hsum : ∑ β, Cone.logDistanceSq2 p n (A' β) (A β) ≤ 2 * (n * J) := by
    calc ∑ β, Cone.logDistanceSq2 p n (A' β) (A β)
        ≤ ∑ β, ((if β = α then (n : ℝ) * J else 0) + (if β = γ then (n : ℝ) * J else 0)) := by
          refine Finset.sum_le_sum fun β _ => ?_
          by_cases hBetaNeGamma : β = γ
          · rw [hBetaNeGamma, if_neg (Ne.symm hαγ), if_pos rfl, zero_add, hAPrimeGamma]
            calc Cone.logDistanceSq2 p n (A γ + s) (A γ) ≤ ∑ _i ∈ Finset.range n, J :=
                  Finset.sum_le_sum fun i _ => hD _ _ i (hCutOutAddBound i)
              _ = n * J := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          by_cases hβα : β = α
          · rw [hβα, if_pos rfl, if_neg hαγ, add_zero, hAPrimeAlpha]
            calc Cone.logDistanceSq2 p n (A α - s) (A α) ≤ ∑ _i ∈ Finset.range n, J :=
                  Finset.sum_le_sum fun i _ => hD _ _ i (hCutOutSubBound i)
              _ = n * J := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          · rw [if_neg hβα, if_neg hBetaNeGamma, add_zero, hAPrimeElsewhere β hβα hBetaNeGamma]
            exact le_of_eq (by simp [Cone.logDistanceSq2, AuxiliaryTheory.CoordinateModels.weightDistSq])
      _ = 2 * (n * J) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hHalfLeLogP : 1 / 2 ≤ Real.log p :=
    (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2).trans (Real.log_le_log (by norm_num) hp2)
  have hNNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn2 : (n : ℝ) ≤ 2 * T ^ 2 := by nlinarith
  have hX : 0 ≤ 2 * scale12 * T / k := div_nonneg (by nlinarith) hKPos.le
  have hfin : ∑ β, Cone.logDistanceSq2 p n (A' β) (A β) ≤ (2 * scale12 * T / k) ^ 2 := by
    have hHiSqLeMulSpecSq : hi ^ 2 ≤ scale12 ^ 2 := pow_le_pow_left₀ hHiPos.le hhi 2
    have hnB : 2 * (n : ℝ) * scale12 ^ 2 ≤ 2 ^ 2 * scale12 ^ 2 * T ^ 2 := by
      have := mul_le_mul_of_nonneg_left hn2 (sq_nonneg scale12); nlinarith
    calc ∑ β, Cone.logDistanceSq2 p n (A' β) (A β) ≤ 2 * (n * J) := hsum
      _ ≤ 2 * (n * (hi ^ 2 / (k : ℝ) ^ 2)) := by gcongr
      _ ≤ 2 * (n * (scale12 ^ 2 / (k : ℝ) ^ 2)) := by gcongr
      _ = (2 * (n : ℝ) * scale12 ^ 2) / (k : ℝ) ^ 2 := by ring
      _ ≤ (2 ^ 2 * scale12 ^ 2 * T ^ 2) / (k : ℝ) ^ 2 := by gcongr
      _ = (2 * scale12 * T / k) ^ 2 := by rw [div_pow]; ring
  calc (k : ℝ) * √(∑ β, Cone.logDistanceSq2 p n (A' β) (A β)) ≤ k * √((2 * scale12 * T / k) ^ 2) := by gcongr
    _ = k * (2 * scale12 * T / k) := by rw [Real.sqrt_sq hX]
    _ = 2 * scale12 * T := by field_simp

end ZeroEstimates
