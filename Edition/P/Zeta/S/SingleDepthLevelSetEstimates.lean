/- Reading edition
Computes level sets and their weighted square integrals for single-depth profiles, bounds
their pairing, and proves a squared gather-norm bound of f·N1η plus T⁻².
-/

module

public import P.Zeta.I.IndexedProfilePairingBound
import P.Zeta.G.GatherConcentrationEstimates
import P.Zeta.M.ModulusAdmissibilityAndProfiles
import P.Zeta.G.GatheredProfileGeometry
import P.Zeta.L.LogarithmicBlockProfileApproximation

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory.LocalCoverAssembly.SingleDepthEstimates

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ScaledLevelEstimates

open Classical

theorem levelSet_singleDepth_eq (E : ZeroDensityData2 L) (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (τ' : L ≃ₐ[ℚ] L) (d : ℕ) (μ : ℝ) :
    (E.weightLevelSet (ZeroDensityData2.singleDepth τ j f) τ' d μ : ℝ) =
      if τ' = τ ∧ d < f ∧ j < E.index7 then (E.bandSet j).indicator (1 : ℝ → ℝ) μ else 0 := by
  have h : ∀ j' : ℕ, (if d < ZeroDensityData2.singleDepth τ j f τ' j' then (E.bandSet j').indicator (1 : ℝ → ℝ≥0) μ
      else 0) = if j' = j then (if τ' = τ ∧ d < f then (E.bandSet j).indicator (1 : ℝ → ℝ≥0) μ else 0)
      else 0 := by
    intro j'
    by_cases hj : j' = j
    · subst hj
      by_cases hτ : τ' = τ <;> simp [ZeroDensityData2.singleDepth, hτ]
    · simp [ZeroDensityData2.singleDepth, hj]
  simp only [ZeroDensityData2.weightLevelSet]
  rw [Finset.sum_congr rfl fun j' _ => h j']
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  by_cases hμ : μ ∈ E.bandSet j <;> by_cases hτ : τ' = τ <;> by_cases hd : d < f <;>
    by_cases hj : j < E.index7 <;> simp [hμ, hτ, hd, hj]

theorem depthWidth_nonneg (E : ZeroDensityData2 L) : 0 ≤ E.bandWidth := by
  have h2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hFiberCondition
  show 0 ≤ ((E.N₁ : ℝ) - 1) * E.g.η
  exact mul_nonneg (by linarith) E.g.etaPos.le

theorem integral_levelSet_sq_div_eq (E : ZeroDensityData2 L) (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (τ' : L ≃ₐ[ℚ] L) (d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (E.weightLevelSet (ZeroDensityData2.singleDepth τ j f) τ' d μ : ℝ) *
        E.weightLevelSet (ZeroDensityData2.singleDepth τ j f) τ' d μ / μ =
      if τ' = τ ∧ d < f ∧ j < E.index7 then E.bandWidth else 0 := by
  simp_rw [levelSet_singleDepth_eq]
  by_cases h : τ' = τ ∧ d < f ∧ j < E.index7
  · simp only [if_pos h]
    have hlo : 0 < E.bandScale j := mul_pos E.g.betaPos (Real.exp_pos _)
    have e : (fun μ : ℝ => (E.bandSet j).indicator (1 : ℝ → ℝ) μ * (E.bandSet j).indicator 1 μ / μ) =
        fun μ => (Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth)).indicator (1 : ℝ → ℝ) μ * 1 / μ := by
      funext μ
      rw [LogBlockApproximation.block_index_unique E j]
      by_cases hμ : μ ∈ Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth) <;> simp [hμ]
    rw [e, LogBlockApproximation.integral_indicator_div_eq_log_ratio hlo
      (le_mul_of_one_le_right hlo.le (Real.one_le_exp (depthWidth_nonneg E))),
      mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
  · simp only [if_neg h, mul_zero, zero_div, integral_zero]

theorem pairing_singleDepth_le (E : ZeroDensityData2 L) (τ : L ≃ₐ[ℚ] L) (j f m : ℕ) :
    totalCrossEnergy m (E.weightLevelSet (ZeroDensityData2.singleDepth τ j f)) (E.weightLevelSet (ZeroDensityData2.singleDepth τ j f)) ≤
      f * ((E.N₁ : ℝ) * E.g.η) := by
  have hlen := depthWidth_nonneg E
  unfold totalCrossEnergy crossEnergy
  simp_rw [integral_levelSet_sq_div_eq]
  have hConditionalWeightLe : ∀ (τ' : L ≃ₐ[ℚ] L) (d : ℕ), (if τ' = τ ∧ d < f ∧ j < E.index7 then E.bandWidth else 0) ≤
      if τ' = τ then E.bandWidth * (if (d : ℝ) < f then 1 else 0) else 0 := by
    intro τ' d
    by_cases hτ : τ' = τ <;> by_cases hd : d < f <;> by_cases hj : j < E.index7 <;> simp [hτ, hd, hj, hlen]
  have hWeightLeNOneMulEta : E.bandWidth ≤ E.N₁ * E.g.η := by
    show ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η
    exact mul_le_mul_of_nonneg_right (by linarith) E.g.etaPos.le
  calc ∑ τ', ∑ d ∈ Finset.range m, (if τ' = τ ∧ d < f ∧ j < E.index7 then E.bandWidth else 0)
      ≤ ∑ τ', ∑ d ∈ Finset.range m, (if τ' = τ then E.bandWidth * (if (d : ℝ) < f then 1 else 0) else 0) :=
        Finset.sum_le_sum fun τ' _ => Finset.sum_le_sum fun d _ => hConditionalWeightLe τ' d
    _ = E.bandWidth * ∑ d ∈ Finset.range m, (if (d : ℝ) < f then (1 : ℝ) else 0) := by
        rw [Finset.sum_eq_single τ (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ τ) h)]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => if_pos rfl
    _ ≤ E.bandWidth * f := mul_le_mul_of_nonneg_left (LogBlockApproximation.sum_range_ite_lt_le m f) hlen
    _ ≤ f * ((E.N₁ : ℝ) * E.g.η) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hWeightLeNOneMulEta (Nat.cast_nonneg _)

end ScaledLevelEstimates

theorem exists_gather_norm_sq_bound : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m q : ℕ) [NeZero q] (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (X : SampleDomain → ResidueVector E.w.D q),
      E.SizeParams m (E.weightLevelSet (ZeroDensityData2.singleDepth τ j f)) q → Uniform2 X →
      norm2 (E.ℛ.evalOrZero (E.weightLevelSet (ZeroDensityData2.singleDepth τ j f)) q X) ^ 2 ≤
        f * ((E.N₁ : ℝ) * E.g.η) + (E.sc.T ^ 2)⁻¹ := by
  refine ⟨4, ?_⟩
  intro E hE m q _ τ j f X hF hX
  have hFourLeParam : 4 ≤ E.depth6 := hE.1
  have hTwoLeParam : 2 ≤ E.depth6 := by omega
  have hShiftChain : ShiftChainCondition E.w E.sc E.depth6 E.B m (E.weightLevelSet (ZeroDensityData2.singleDepth τ j f)) :=
    ⟨hF.1, hF.2.1, E.g, E.width_params_exist, E.hAdmit, hF.2.2.2.1⟩
  have h1 := ZetaTheory.RealizationSystem.abs_gram_gather_sub_profile_gram_le E.ℛ (by omega) hTwoLeParam hShiftChain hShiftChain hF.2.2.2.2 hX
  rw [MetricCone.inner_self] at h1
  have hAbsUpper := (abs_le.mp h1).2
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTSqPos : 0 < E.sc.T ^ 2 := pow_pos (by linarith) 2
  have hEMulTSqLeInvTSq : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 2)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
    have hp : E.sc.T ^ 4 ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT hFourLeParam
    have h4 : E.sc.e ≤ (E.sc.T ^ 4)⁻¹ := he.trans (inv_anti₀ (pow_pos (by linarith) 4) hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 4)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right h4 hTSqPos.le
      _ = (E.sc.T ^ 2)⁻¹ := by
          rw [show E.sc.T ^ 4 = E.sc.T ^ 2 * E.sc.T ^ 2 by ring, mul_inv, mul_assoc, inv_mul_cancel₀ hTSqPos.ne',
            mul_one]
  have hg := ScaledLevelEstimates.pairing_singleDepth_le E τ j f m
  linarith

end ZetaTheory.LocalCoverAssembly.SingleDepthEstimates

end
