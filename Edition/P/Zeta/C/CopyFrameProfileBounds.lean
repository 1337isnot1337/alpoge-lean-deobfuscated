/- Reading edition
Establishes idempotence of the index representative map, strict index monotonicity,
additive decomposition of the combined frame profile, and profile boundedness for the
frame's component profiles.
-/

module

public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.Zeta.F.FixedSiteProfileQuadraticIdentity
public import P.Zeta.S.SliceRestrictionAndDigitInvariance

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift.CopyFramePrelims
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : ZeroDensityData2 L}

theorem site_projection_idempotent (x : (L ≃ₐ[ℚ] L) × ℕ) : E.frobeniusNormalize (E.frobeniusNormalize x) = E.frobeniusNormalize x := by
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

theorem index_lt_site_snd (F : E.CopyFrame) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.hFiberBound2
  have hq : 0 < (E.index7 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.hIndexLt4; omega) hm
  show F.i < F.i + (E.index7 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.index7 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem fixed_weight_eq_exception_rate_add_c (F : E.CopyFrame) : F.fixedSiteWeight = F.exceptionRateNNReal + F.c := by
  funext τ k μ
  simp only [CopyFrame.fixedSiteWeight, CopyFrame.exceptionRateNNReal, CopyFrame.c, ZeroDensityData2.weight3, Pi.add_apply,
    ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  by_cases h : (τ, j) = F.V
  · have hj' := Finset.mem_range.mp hj
    have hV : E.frobeniusNormalize (τ, j) = (τ, j) := by
      rw [h]
      exact site_projection_idempotent (F.τ, F.i)
    rw [if_pos h, add_zero, FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_apply]
    simp only [ZeroDensityData2.singleSiteProfile]
    by_cases hk : k < F.r
    · rw [if_pos ⟨hj', hV, hk⟩, if_pos ⟨h, hk⟩]
    · rw [if_neg (fun hc => hk hc.2.2), if_neg (fun hc => hk hc.2)]
  · have h0 : E.singleSiteProfile F.σ F.r F.V τ j k = 0 := by
      simp only [ZeroDensityData2.singleSiteProfile]
      rw [if_neg (fun hc => h hc.1)]
    rw [if_neg h, h0, zero_add]

theorem bounded_profile_on_exception_rate (F : E.CopyFrame) : GaloisWeightFamily.On2 E.g F.m F.exceptionRateNNReal := by
  unfold CopyFrame.exceptionRateNNReal
  refine FixedSiteApproximation.ProfileQuadraticForm.bounded_profile_on_weight2 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · simp only [ZeroDensityData2.singleSiteProfile]
    split_ifs
    · exact (Real.toNNReal_le_toNNReal (div_le_one_of_le₀ (F.sigma_le k) E.A.coe_nonneg)).trans_eq
        Real.toNNReal_one
    · exact zero_le_one
  · simp only [ZeroDensityData2.singleSiteProfile]
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, by have := hc.2; omega⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.hAnti2 (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · simp only [ZeroDensityData2.singleSiteProfile]
    rw [if_neg]
    rintro ⟨_, h⟩
    have := F.r_le
    omega

theorem bounded_profile_on_c (F : E.CopyFrame) : GaloisWeightFamily.On2 E.g F.m F.c := by
  unfold CopyFrame.c
  refine FixedSiteApproximation.ProfileQuadraticForm.bounded_profile_on_weight2 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_le_one E F.r (fun _ _ k => F.sigma_le k) τ j k
  · split_ifs
    · exact le_rfl
    · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_succ_le E F.r (fun _ _ => F.hAnti2) τ j k
  · split_ifs
    · rfl
    · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_eq_zero_of_le E _ (F.r_le.trans hk) τ j

theorem bounded_profile_on_y (F : E.CopyFrame) : GaloisWeightFamily.On2 E.g F.m F.y := by
  refine SliceDecomposition.hMapLevels E (fun τ j => ?_)
  simp only [singleDepth]
  split_ifs
  · exact F.stage_identity.trans F.r_le
  · exact Nat.zero_le _

theorem bounded_profile_on_s (F : E.CopyFrame) : GaloisWeightFamily.On2 E.g F.m F.s := by
  refine SliceDecomposition.hMapLevels E (fun τ j => ?_)
  have hV := index_lt_site_snd F
  have hf := F.stage_identity
  have hr := F.r_le
  simp only [Pi.add_apply, singleDepth]
  split_ifs with h1 h2 <;> omega

end ZetaTheory.ZeroDensityData2.CopyFrameShift.CopyFramePrelims

end
