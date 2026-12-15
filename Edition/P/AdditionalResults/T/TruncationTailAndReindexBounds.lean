/- Reading edition
Bounds evaluation of a power series minus its low-degree truncation by the weighted norm
times ratio terms, splits weighted norms over slices, and controls norms under injective
exponent reindexing.
-/

import Mathlib
import P.AdditionalResults.W.WeightedConvergentPowerSeriesToolkit

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.B.TruncationAndReindexing

open scoped NNReal ENNReal
open ModularFiniteness.B

theorem monomial_bound {σ : Type} [Fintype σ] (S : Finset σ) (ρ r₁ r₂ : ℝ≥0) (n : ℕ) (x : σ → ℂ)
    (α : σ →₀ ℕ) (hρ : 0 < ρ) (h₁ : r₁ ≤ ρ) (h₂ : r₂ ≤ ρ) (hxS : ∀ i ∈ S, ‖x i‖ ≤ (r₁ : ℝ))
    (hOutsideLe : ∀ i, i ∉ S → ‖x i‖ ≤ (r₂ : ℝ))
    (hP : ¬ ((∑ i ∈ S, α i) < n ∧ ∀ i, i ∉ S → α i = 0)) :
    ‖monomialValue5 x α‖ ≤ (∏ i, (ρ : ℝ) ^ α i) * (((r₁ : ℝ) / ρ) ^ n + (r₂ : ℝ) / ρ) := by
  classical
  have hRhoPos9 : (0 : ℝ) < ρ := hρ
  have hRhoNeZero : (ρ : ℝ) ≠ 0 := hRhoPos9.ne'
  obtain ⟨y, hy⟩ : ∃ y : σ → ℝ, y = fun i => ‖x i‖ / ρ := ⟨_, rfl⟩
  have hy0 : ∀ i, 0 ≤ y i := fun i => by rw [hy]; exact div_nonneg (norm_nonneg _) hRhoPos9.le
  have hNormLeRho : ∀ i, ‖x i‖ ≤ (ρ : ℝ) := fun i => by
    by_cases hi : i ∈ S
    · exact (hxS i hi).trans (by exact_mod_cast h₁)
    · exact (hOutsideLe i hi).trans (by exact_mod_cast h₂)
  have hy1 : ∀ i, y i ≤ 1 := fun i => by rw [hy]; exact (div_le_one hRhoPos9).2 (hNormLeRho i)
  have hxy : ∀ i, ‖x i‖ = (ρ : ℝ) * y i := fun i => by
    rw [hy]; field_simp
  have hnorm : ‖monomialValue5 x α‖ = (∏ i, (ρ : ℝ) ^ α i) * ∏ i, y i ^ α i := by
    rw [monomialValue5, norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_pow, hxy, mul_pow]
  rw [hnorm]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => pow_nonneg hRhoPos9.le _)
  have hr1 : (0 : ℝ) ≤ (r₁ : ℝ) / ρ := div_nonneg r₁.2 hRhoPos9.le
  have hROneDivRhoLeOne : (r₁ : ℝ) / ρ ≤ 1 := (div_le_one hRhoPos9).2 (by exact_mod_cast h₁)
  have hRTwoDivRhoNonneg : (0 : ℝ) ≤ (r₂ : ℝ) / ρ := div_nonneg r₂.2 hRhoPos9.le
  by_cases hoff : ∀ i, i ∉ S → α i = 0
  · have hn : n ≤ ∑ i ∈ S, α i := by
      by_contra h
      exact hP ⟨by omega, hoff⟩
    have h1 : ∏ i, y i ^ α i = ∏ i ∈ S, y i ^ α i := by
      refine (Finset.prod_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
      rw [hoff i hi, pow_zero]
    have h2 : ∏ i ∈ S, y i ^ α i ≤ ∏ i ∈ S, ((r₁ : ℝ) / ρ) ^ α i :=
      Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hy0 i) _) fun i hi =>
        pow_le_pow_left₀ (hy0 i)
          (by rw [hy]; exact div_le_div_of_nonneg_right (hxS i hi) hRhoPos9.le) _
    rw [Finset.prod_pow_eq_pow_sum] at h2
    have h3 : ((r₁ : ℝ) / ρ) ^ (∑ i ∈ S, α i) ≤ ((r₁ : ℝ) / ρ) ^ n :=
      pow_le_pow_of_le_one hr1 hROneDivRhoLeOne hn
    rw [h1]
    linarith
  · push Not at hoff
    obtain ⟨j, hJOff, hj⟩ := hoff
    have h0 : ∏ i ∈ Finset.univ.erase j, y i ^ α i ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => pow_nonneg (hy0 i) _) fun i _ => pow_le_one₀ (hy0 i) (hy1 i)
    have h1 : ∏ i, y i ^ α i ≤ y j ^ α j := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => y i ^ α i) (Finset.mem_univ j)]
      calc y j ^ α j * ∏ i ∈ Finset.univ.erase j, y i ^ α i ≤ y j ^ α j * 1 :=
            mul_le_mul_of_nonneg_left h0 (pow_nonneg (hy0 j) _)
        _ = y j ^ α j := mul_one _
    have h2 : y j ^ α j ≤ y j := pow_le_of_le_one (hy0 j) (hy1 j) hj
    have h3 : y j ≤ (r₂ : ℝ) / ρ := by
      rw [hy]; exact div_le_div_of_nonneg_right (hOutsideLe j hJOff) hRhoPos9.le
    have h4 : 0 ≤ ((r₁ : ℝ) / ρ) ^ n := pow_nonneg hr1 _
    linarith

theorem truncation_tail_bound : ModularFiniteness.B.truncationTailBound := by
  intro σ _ S ρ r₁ r₂ n f x hρ h₁ h₂ hf hxS hOutsideLe
  classical
  obtain ⟨u, hu⟩ : ∃ u : (σ →₀ ℕ) → ℝ≥0,
      u = fun α => ‖MvPowerSeries.coeff α f‖₊ * ∏ i, ρ ^ α i := ⟨_, rfl⟩
  have hw : weightedNorm2 (fun _ => ρ) f = ∑' α, (u α : ℝ≥0∞) := by
    unfold weightedNorm2 wt
    refine tsum_congr fun α => ?_
    simp only [hu, ENNReal.coe_mul, ENNReal.ofNNReal_finsetProd, ENNReal.coe_pow]
  have hTsumNeTop : ∑' α, (u α : ℝ≥0∞) ≠ ⊤ := by rw [← hw]; exact hf.ne
  have hsum : Summable u := ENNReal.tsum_coe_ne_top_iff_summable.1 hTsumNeTop
  have hToRealEqTsum : (weightedNorm2 (fun _ => ρ) f).toReal = ∑' α, (u α : ℝ) := by
    rw [hw, ← ENNReal.coe_tsum hsum, ENNReal.coe_toReal, NNReal.coe_tsum]
  have hSummableReal : Summable (fun α => (u α : ℝ)) := NNReal.summable_coe.2 hsum
  rw [hToRealEqTsum]
  unfold ev evalPowerSeries
  refine tsum_of_norm_bounded (hSummableReal.hasSum.mul_right _) ?_
  intro α
  have hRhoPos9 : (0 : ℝ) < ρ := hρ
  have hua : ((u α : ℝ≥0) : ℝ) = ‖MvPowerSeries.coeff α f‖ * ∏ i, (ρ : ℝ) ^ α i := by
    simp [hu]
  by_cases hP : (∑ i ∈ S, α i) < n ∧ ∀ i, i ∉ S → α i = 0
  · have hc : MvPowerSeries.coeff α (f - truncateOn S n f) = 0 := by
      rw [map_sub]
      simp only [truncateOn, MvPowerSeries.coeff_apply]
      rw [if_pos hP, sub_self]
    rw [hc, zero_smul, norm_zero]
    positivity
  · have hc : MvPowerSeries.coeff α (f - truncateOn S n f) = MvPowerSeries.coeff α f := by
      rw [map_sub]
      simp only [truncateOn, MvPowerSeries.coeff_apply]
      rw [if_neg hP, sub_zero]
    rw [hc, norm_smul, hua, mul_assoc]
    exact mul_le_mul_of_nonneg_left (monomial_bound S ρ r₁ r₂ n x α hρ h₁ h₂ hxS hOutsideLe hP)
      (norm_nonneg _)

theorem evaluation_rank_bound_proof : ModularFiniteness.B.normSliceDecomposition := by
  intro Λ X _ _ hLambdaCondition hXCondition f
  classical
  have hwt : ∀ (γ : Λ →₀ ℕ) (β : X →₀ ℕ),
      wt (Sum.elim hLambdaCondition hXCondition) (sumMultiIndex γ β) = wt hLambdaCondition γ * wt hXCondition β := by
    intro γ β
    simp only [wt, sumMultiIndex, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
  calc weightedNorm2 (Sum.elim hLambdaCondition hXCondition) f
      = ∑' p : (Λ →₀ ℕ) × (X →₀ ℕ), (‖MvPowerSeries.coeff (sumMultiIndex p.1 p.2) f‖₊ : ℝ≥0∞) *
          wt (Sum.elim hLambdaCondition hXCondition) (sumMultiIndex p.1 p.2) :=
        ((Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).symm.tsum_eq
          (fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt (Sum.elim hLambdaCondition hXCondition) α)).symm
    _ = ∑' (γ : Λ →₀ ℕ) (β : X →₀ ℕ), (‖MvPowerSeries.coeff (sumMultiIndex γ β) f‖₊ : ℝ≥0∞) *
          wt (Sum.elim hLambdaCondition hXCondition) (sumMultiIndex γ β) :=
        ENNReal.tsum_prod (f := fun γ β => (‖MvPowerSeries.coeff (sumMultiIndex γ β) f‖₊ : ℝ≥0∞) *
          wt (Sum.elim hLambdaCondition hXCondition) (sumMultiIndex γ β))
    _ = ∑' (β : X →₀ ℕ) (γ : Λ →₀ ℕ), (‖MvPowerSeries.coeff (sumMultiIndex γ β) f‖₊ : ℝ≥0∞) *
          wt (Sum.elim hLambdaCondition hXCondition) (sumMultiIndex γ β) :=
        ENNReal.tsum_comm (f := fun γ β => (‖MvPowerSeries.coeff (sumMultiIndex γ β) f‖₊ : ℝ≥0∞) *
          wt (Sum.elim hLambdaCondition hXCondition) (sumMultiIndex γ β))
    _ = ∑' β : X →₀ ℕ, weightedNorm2 hLambdaCondition (slice f β) * wt hXCondition β := by
        refine tsum_congr fun β => ?_
        rw [weightedNorm2, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun γ => ?_
        rw [hwt, mul_assoc]
        rfl

theorem norm_reindex_le2 : ModularFiniteness.B.normReindexLe := by
  intro σ τ _ _ ρ ρ' e he hwt f g hFCondition hGCondition
  have hsupp : Function.support
      (fun β => (‖MvPowerSeries.coeff β g‖₊ : ℝ≥0∞) * wt ρ' β) ⊆ Set.range e := by
    intro β hβ
    by_contra hn
    apply hβ
    simp [hGCondition β hn]
  calc weightedNorm2 ρ' g = ∑' α, (‖MvPowerSeries.coeff (e α) g‖₊ : ℝ≥0∞) * wt ρ' (e α) :=
        (he.tsum_eq hsupp).symm
    _ ≤ ∑' α, (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α :=
        ENNReal.tsum_le_tsum fun α => by
          rw [hFCondition α]
          exact mul_le_mul' le_rfl (hwt α)

end ModularFiniteness.B.TruncationAndReindexing
