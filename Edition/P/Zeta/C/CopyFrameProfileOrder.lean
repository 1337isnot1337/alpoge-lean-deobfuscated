/- Reading edition
Proves that y and the exception profile are pointwise bounded by s and decomposes the
combined profile as the exception profile plus c.
-/

module
public import P.Zeta.W.WeightedBoxSumCombinations
public import P.Zeta.F.FixedSiteProfileQuadraticIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameEstimates.ProfileOrder
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : ZeroDensityData2 L}

theorem representative_idempotent2 (x : (L ≃ₐ[ℚ] L) × ℕ) : E.frobeniusNormalize (E.frobeniusNormalize x) = E.frobeniusNormalize x := by
  have hm : 0 < E.m₁ := E.hFiberBound2
  have hq : (E.index7 - 1 - (E.frobeniusNormalize x).2) / E.m₁ = 0 := by
    show (E.index7 - 1 - (x.2 + (E.index7 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.index7 - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.frobeniusNormalize (E.frobeniusNormalize x) = (E.Frame2⁻¹ ^ ((E.index7 - 1 - (E.frobeniusNormalize x).2) / E.m₁) * (E.frobeniusNormalize x).1,
    (E.frobeniusNormalize x).2 + (E.index7 - 1 - (E.frobeniusNormalize x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem single_site_profile_le_one (F : E.CopyFrame) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.singleSiteProfile F.σ F.r F.V τ j k ≤ 1 := by
  unfold ZeroDensityData2.singleSiteProfile
  split_ifs
  · have h1 : F.σ k / (E.A : ℝ) ≤ 1 := div_le_one_of_le₀ (F.sigma_le k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem profile_y_le_s (F : E.CopyFrame) : ∀ τ k μ, F.y τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [CopyFrame.y, CopyFrame.s, ZeroDensityData2.weightLevelSet, Pi.add_apply]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    omega
  · exact zero_le
  · exact le_rfl

theorem base_profile_le_s (F : E.CopyFrame) : ∀ τ k μ, F.exceptionRateNNReal τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [CopyFrame.exceptionRateNNReal, CopyFrame.s, ZeroDensityData2.weight3, ZeroDensityData2.weightLevelSet]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hc : (τ, j) = F.V ∧ k < F.r
  · have hCRight := hc.2
    have hV : singleDepth F.V.1 F.V.2 F.r τ j = F.r := by
      unfold singleDepth
      rw [if_pos ⟨congrArg Prod.fst hc.1, congrArg Prod.snd hc.1⟩]
    have h1 := single_site_profile_le_one F τ j k
    split_ifs with hk
    · calc E.singleSiteProfile F.σ F.r F.V τ j k * (E.bandSet j).indicator 1 μ
          ≤ 1 * (E.bandSet j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 (zero_le)
        _ = _ := one_mul _
    · exfalso
      apply hk
      simp only [Pi.add_apply, hV]
      omega
  · have h0 : E.singleSiteProfile F.σ F.r F.V τ j k = 0 := by
      unfold ZeroDensityData2.singleSiteProfile
      rw [if_neg hc]
    rw [h0, zero_mul]
    exact zero_le

theorem profile_eq_base_add_c (F : E.CopyFrame) : F.fixedSiteWeight = F.exceptionRateNNReal + F.c := by
  funext τ k μ
  simp only [CopyFrame.fixedSiteWeight, CopyFrame.exceptionRateNNReal, CopyFrame.c, ZeroDensityData2.weight3, Pi.add_apply,
    ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  by_cases h : (τ, j) = F.V
  · have hj' := Finset.mem_range.mp hj
    have hV : E.frobeniusNormalize (τ, j) = (τ, j) := by
      rw [h]
      exact representative_idempotent2 (F.τ, F.i)
    rw [if_pos h, add_zero, FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_apply]
    simp only [ZeroDensityData2.singleSiteProfile]
    by_cases hk : k < F.r
    · rw [if_pos ⟨hj', hV, hk⟩, if_pos ⟨h, hk⟩]
    · rw [if_neg (fun hc => hk hc.2.2), if_neg (fun hc => hk hc.2)]
  · have h0 : E.singleSiteProfile F.σ F.r F.V τ j k = 0 := by
      simp only [ZeroDensityData2.singleSiteProfile]
      rw [if_neg (fun hc => h hc.1)]
    rw [if_neg h, h0, zero_add]

theorem order (F : E.CopyFrame) :
    (∀ τ j μ, F.y τ j μ ≤ F.s τ j μ) ∧ (∀ τ j μ, F.exceptionRateNNReal τ j μ ≤ F.s τ j μ) ∧ F.fixedSiteWeight = F.exceptionRateNNReal + F.c :=
  ⟨profile_y_le_s F, base_profile_le_s F, profile_eq_base_add_c F⟩

end ZetaTheory.ZeroDensityData2.CopyFrameEstimates.ProfileOrder

end
