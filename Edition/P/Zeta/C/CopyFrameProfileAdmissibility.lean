/- Reading edition
Checks profile bounds and modulus admissibility for five copy frame parameter combinations
and shows that the exception profile is pointwise bounded by s.
-/

module
public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.F.FixedSiteProfileQuadraticIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameGathering
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2.CopyFrameShift

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section AnalyticBounds2

private theorem one_le_y2 (sc : InfiniteDepthScaling) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.weightSum3
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.primeGe P hP
  linarith [(sc.bounded2 P hP).2]

private theorem shifted_index_ne_self {E : ZeroDensityData2 L} {τ : L ≃ₐ[ℚ] L} {i : ℕ} (hi : i + E.m₁ < E.index7) :
    (E.frobeniusNormalize (τ, i)).2 ≠ i := by
  have h1 := E.hFiberBound2
  have hk : 1 ≤ (E.index7 - 1 - i) / E.m₁ := by
    rw [Nat.one_le_div_iff (by omega)]
    omega
  have h2 : 1 * E.m₁ ≤ (E.index7 - 1 - i) / E.m₁ * E.m₁ := Nat.mul_le_mul_right _ hk
  simp only [ZeroDensityData2.frobeniusNormalize]
  omega

private theorem two_site_scheme_le_m {E : ZeroDensityData2 L} (F : E.CopyFrame) (τ' : L ≃ₐ[ℚ] L) (j : ℕ) :
    (singleDepth F.τ F.i F.f + singleDepth F.V.1 F.V.2 F.r) τ' j ≤ F.m := by
  have hVNeI : F.V.2 ≠ F.i := shifted_index_ne_self (E := E) (τ := F.τ) F.hIndexLt4
  have hf := F.stage_identity
  have hr := F.r_le
  simp only [Pi.add_apply, singleDepth]
  by_cases h1 : τ' = F.τ ∧ j = F.i
  · have h2 : ¬ (τ' = F.V.1 ∧ j = F.V.2) := fun h2 => hVNeI (h2.2.symm.trans h1.2)
    rw [if_pos h1, if_neg h2]
    omega
  · rw [if_neg h1]
    split_ifs <;> omega

private theorem hYFixed {E : ZeroDensityData2 L} (F : E.CopyFrame) : GaloisWeightFamily.On2 E.g F.m F.y := by
  have hf := F.stage_identity
  have hr := F.r_le
  refine SliceDecomposition.hMapLevels E fun τ' j => ?_
  simp only [singleDepth]
  split_ifs <;> omega

private theorem profile_s_on {E : ZeroDensityData2 L} (F : E.CopyFrame) : GaloisWeightFamily.On2 E.g F.m F.s :=
  SliceDecomposition.hMapLevels E fun τ' j => two_site_scheme_le_m F τ' j

private theorem exception_weight_le_one {E : ZeroDensityData2 L} (F : E.CopyFrame) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.singleSiteProfile F.σ F.r F.V τ j k ≤ 1 := by
  unfold ZeroDensityData2.singleSiteProfile
  split_ifs
  · have h1 : F.σ k / (E.A : ℝ) ≤ 1 := div_le_one_of_le₀ (F.sigma_le k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

private theorem exception_profile_on {E : ZeroDensityData2 L} (F : E.CopyFrame) : GaloisWeightFamily.On2 E.g F.m F.exceptionRateNNReal := by
  unfold CopyFrame.exceptionRateNNReal
  apply FixedSiteApproximation.ProfileQuadraticForm.bounded_profile_on_weight2 E
  · exact exception_weight_le_one F
  · intro τ j k
    unfold ZeroDensityData2.singleSiteProfile
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, Nat.lt_of_succ_lt hc.2⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.hAnti2 (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · intro τ j k hk
    have hr := F.r_le
    unfold ZeroDensityData2.singleSiteProfile
    rw [if_neg]
    rintro ⟨-, h⟩
    omega

private theorem profile_c_on2 {E : ZeroDensityData2 L} (F : E.CopyFrame) : GaloisWeightFamily.On2 E.g F.m F.c := by
  unfold CopyFrame.c
  apply FixedSiteApproximation.ProfileQuadraticForm.bounded_profile_on_weight2 E
  · intro τ j k
    split_ifs
    · exact zero_le_one
    · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_le_one E F.r (fun _ _ k => F.sigma_le k) τ j k
  · intro τ j k
    split_ifs
    · exact le_rfl
    · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_succ_le E F.r (fun _ _ => F.hAnti2) τ j k
  · intro τ j k hk
    split_ifs
    · rfl
    · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_eq_zero_of_le E _ (le_trans F.r_le hk) τ j

private theorem admissible_reduced_modulus {E : ZeroDensityData2 L} (F : E.CopyFrame) : IsAdmissibleExtension E.w E.sc F.m F.q₁ := by
  obtain ⟨h1, h2⟩ := F.adm
  obtain ⟨hs, -, -⟩ := F.side
  have hY : (1 : ℝ) ≤ E.sc.Y ^ F.m := one_le_pow₀ (one_le_y2 E.sc)
  have hQOnePos : 0 < F.q₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hQOneLeQ : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have hUpsilonPos : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hlo : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hLoLower
    unfold ZeroDensityData2.Υ
    push_cast
    exact this
  refine ⟨?_, ?_⟩
  · rcases Nat.lt_or_ge E.Υ 2 with hUpsilonCase | hUpsilonCase
    · have hUpsilonEqOne : E.Υ = 1 := by omega
      have hq : F.q₁ = F.q := by    rw [F.q₁_eq, hUpsilonEqOne, Nat.div_one]
      rw [hq]
      exact h1
    · have hu : (2 : ℝ) ≤ E.Υ := by exact_mod_cast hUpsilonCase
      have hlt : F.q < (F.q₁ + 1) * E.Υ := by
        rw [F.q₁_eq]
        exact Nat.lt_div_mul_add hUpsilonPos |>.trans_eq (by ring)
      have hlt' : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by exact_mod_cast hlt
      have hLoLeUpsilon2 : E.sc.lo ≤ (E.Υ : ℝ) := by
        rcases le_or_gt E.sc.lo 1 with h | h
        · linarith
        · nlinarith
      have e1 : E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3 < (F.q₁ : ℝ) + 1 := by
        have h4 : (E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3) * (E.Υ : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by
          calc (E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3) * (E.Υ : ℝ) = E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 4 := by ring
            _ ≤ (F.q : ℝ) := hs
            _ < _ := hlt'
        exact lt_of_mul_lt_mul_right h4 (by positivity)
      have e2 : (E.Υ : ℝ) + 1 ≤ (E.Υ : ℝ) ^ 3 := by
        have hu0 : (0 : ℝ) ≤ E.Υ := by positivity
        have hsq : (4 : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
        have h3 : (E.Υ : ℝ) * 4 ≤ (E.Υ : ℝ) * (E.Υ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq hu0
        nlinarith
      have hLoMulLe : E.sc.Y ^ F.m * E.sc.lo ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) :=
        mul_le_mul_of_nonneg_left hLoLeUpsilon2 (by positivity)
      have hUpsilonCubeLe : E.sc.Y ^ F.m * ((E.Υ : ℝ) + 1) ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
      nlinarith
  · have hLogQOneLe : Real.log F.q₁ ≤ Real.log F.q :=
      Real.log_le_log (by exact_mod_cast hQOnePos) (by exact_mod_cast hQOneLeQ)
    calc (Fintype.card E.w.D : ℝ) * Real.log F.q₁ ≤ (Fintype.card E.w.D : ℝ) * Real.log F.q :=
          mul_le_mul_of_nonneg_left hLogQOneLe (by positivity)
      _ ≤ E.sc.T := h2

end AnalyticBounds2

theorem copy_frame_size_params : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    E.SizeParams F.m F.y F.q ∧ E.SizeParams F.m F.y F.q₁ ∧ E.SizeParams F.m F.exceptionRateNNReal F.q ∧ E.SizeParams F.m F.s F.q₁ ∧ E.SizeParams F.m F.c F.q := by
  refine ⟨0, fun E _ F => ?_⟩
  have base : 1 ≤ F.m ∧ F.m ≤ E.sc.n ∧ (F.m : ℝ) ≤ E.Z := ⟨F.hOneLeM6, F.m_le_n, F.m_le_Z⟩
  exact ⟨⟨base.1, base.2.1, base.2.2, hYFixed F, F.adm⟩, ⟨base.1, base.2.1, base.2.2, hYFixed F, admissible_reduced_modulus F⟩,
    ⟨base.1, base.2.1, base.2.2, exception_profile_on F, F.adm⟩, ⟨base.1, base.2.1, base.2.2, profile_s_on F, admissible_reduced_modulus F⟩,
    ⟨base.1, base.2.1, base.2.2, profile_c_on2 F, F.adm⟩⟩

theorem exception_profile_le_s {E : ZeroDensityData2 L} (F : E.CopyFrame) : ∀ τ k μ, F.exceptionRateNNReal τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [CopyFrame.exceptionRateNNReal, CopyFrame.s, ZeroDensityData2.weight3, ZeroDensityData2.weightLevelSet]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hc : (τ, j) = F.V ∧ k < F.r
  · have hCRight := hc.2
    have hV : singleDepth F.V.1 F.V.2 F.r τ j = F.r := by
      unfold singleDepth
      rw [if_pos ⟨congrArg Prod.fst hc.1, congrArg Prod.snd hc.1⟩]
    have h1 := exception_weight_le_one F τ j k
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

end ZetaTheory.ZeroDensityData2.CopyFrameGathering

end
