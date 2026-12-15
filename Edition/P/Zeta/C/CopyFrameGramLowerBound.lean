/- Reading edition
Uses band approximants to bound the Gram pairing of a selected copy with a weighted frame
expression below by −Z⁻ᵏ when its weight vanishes.
-/

module

public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.Zeta.G.GatheredSumGramLowerBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameEstimates2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_lower_of_zero_weight (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ (w : Fin F.M → ℝ≥0) (j : Fin F.M), w ≤ 1 → w j = 0 →
      -(E.Z ^ k)⁻¹ ≤ pairing2 (F.gatheredCopy j) (F.weightedCopySum w) := by
  intro κ k
  obtain ⟨c₁, hConstantSpec⟩ := exists_const_size_conditions (L := L)
  refine ⟨max c₁ (k + 2 * κ + 2), ?_⟩
  intro E hE F hM w j hw1 _
  have hEWithinConstant : E.withinBounds c₁ := withinBounds.mono (le_max_left _ _) hE
  have hEWithinExponent : E.withinBounds (k + 2 * κ + 2) := withinBounds.mono (le_max_right _ _) hE
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hEWithinExponent.1
  have hMCQSpec : E.SizeParams F.m F.c F.q := (hConstantSpec E hEWithinConstant F).1 F.c (by simp) F.q (by simp)
  have hMCSpec : ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m F.c :=
    ⟨hMCQSpec.1, hMCQSpec.2.1, E.g, E.width_params_exist, E.hAdmit, hMCQSpec.2.2.2.1⟩
  have hU := (nondegenerate_digit_families F).2.2.1
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.tPowInvPos; positivity
  have hg : ∀ i, -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 (w i • F.gatheredCopy i) (F.gatheredCopy j) := by
    intro i
    have h0 := ZetaTheory.RealizationSystem.gram_gather_gather_lower_bound E.ℛ hc1 hMCSpec hMCSpec hMCQSpec.2.2.2.2 hMCQSpec.2.2.2.2 (hU i) (hU j)
    have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw1 i
    have hw0 : (0 : ℝ) ≤ w i := (w i).2
    rw [inner_smul_left2]
    have h1 : (w i : ℝ) * -(E.sc.e * E.sc.T ^ 2) ≤ w i * pairing2 (F.gatheredCopy i) (F.gatheredCopy j) :=
      mul_le_mul_of_nonneg_left h0 hw0
    nlinarith
  have hsum : -((F.M : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ pairing2 (F.gatheredCopy j) (F.weightedCopySum w) := by
    have h := GatheredGramBounds.sum_gram_le_gram_box_sum Finset.univ (fun i => w i • F.gatheredCopy i) (F.gatheredCopy j)
    have hs : ∑ _i : Fin F.M, -(E.sc.e * E.sc.T ^ 2) ≤ ∑ i : Fin F.M, pairing2 (w i • F.gatheredCopy i) (F.gatheredCopy j) :=
      Finset.sum_le_sum fun i _ => hg i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [inner_comm]
    show _ ≤ pairing2 (coneSum Finset.univ fun i => w i • F.gatheredCopy i) _
    linarith
  have hExponentAux := GatheredGramBounds.error_mul_sq_mul_pow_le_one E k κ hEWithinExponent
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPowPos : 0 < E.Z ^ k := by positivity
  have hOneLeZPow : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hScaledMLeInvZPow : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ k)⁻¹ := by
    have h1 : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ hε0
      calc (F.M : ℝ) ≤ E.Z ^ κ := hM
        _ = E.Z ^ κ * 1 := (mul_one _).symm
        _ ≤ E.Z ^ κ * E.Z ^ κ := mul_le_mul_of_nonneg_left hOneLeZPow (by positivity)
    have h2 : E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) =
        (E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ)) / E.Z ^ k := by
      field_simp; ring
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 1 / E.Z ^ k := div_le_div_of_nonneg_right hExponentAux hZPowPos.le
      _ = (E.Z ^ k)⁻¹ := one_div _
  linarith

end ZetaTheory.ZeroDensityData2.CopyFrameEstimates2

end
