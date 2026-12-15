/- Reading edition
Uses band approximation to bound each component center’s Busemann value below by a
reference value plus a scaled squared norm minus an inverse power error.
-/

module

public import P.Zeta.C.CopyFrameShiftedVariableNondegeneracy
public import P.Zeta.R.ReindexedCopyFramePairingBound
public import P.Zeta.C.CopyFrameShiftedPairingLowerBound
public import P.Zeta.C.CopyFramePairingProfileSplit
public import P.Zeta.C.CopyFramePairingSuperadditivity
public import P.Zeta.C.CopiesGatherLowerBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem component_center_busemann_lower_bound (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, E.S.b F.baseGather (E.embedScaled (E.ℛ.evalOrZero F.fixedSiteWeight F.q F.X)) + (E.A : ℝ) * norm2 F.cutAtSix ^ 2 -
          E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (F.embeddedCopyPoint j) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := CopyFrameShift.pairing_reindexed_le_frame_target hH κ (k + 1)
  obtain ⟨c₂, h₂⟩ := CopyFrameShift.le_b_copy_shifted_gather hH κ (k + 1)
  obtain ⟨c₃, h₃⟩ := CopyFrameShift.pairing_le_split_profile_embedding hH κ (k + 1)
  obtain ⟨c₄, h₄⟩ := CopyFrameShift.pairing_superadditive_with_copies hH κ (k + 1)
  obtain ⟨lastConst, h₅⟩ := CopyFrameShift.copies_gather_pairing_ge_sq_norm hH κ (k + 1)
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ lastConst))), ?_⟩
  intro E hE F hM j
  have hU := CopyFrameShift.nondegenerate_shifted_with_copies F j
  have e₁ := h₁ E (hE.mono (by omega)) F hM j
  have e₂ := h₂ E (hE.mono (by omega)) F hM j
  have e₃ := h₃ E (hE.mono (by omega)) F hM _ hU
  have e₄ := h₄ E (hE.mono (by omega)) F hM _ hU
  have e₅ := h₅ E (hE.mono (by omega)) F hM
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hFiveInvPowLe : 5 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZPowPos : (0 : ℝ) < E.Z ^ k := pow_pos hZPos k
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 5, mul_assoc]
    have h5 : 5 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hZPos]
      linarith [E.hundred_le]
    calc (E.Z ^ k)⁻¹ * (5 * E.Z⁻¹) ≤ (E.Z ^ k)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr hZPowPos.le)
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have hβ : E.g.β * (5 * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_left hFiveInvPowLe E.g.betaPos.le
  linarith

end ZetaTheory.ZeroDensityData2

end
