/- Reading edition
Combines band approximation and weight stability to compare Busemann values at two centers.
The comparison is one-sided, with an inverse power error term.
-/

module

public import P.Zeta.D.DifferencePartitionTranslationBound
public import P.Zeta.D.DiscretizationTranslationError
public import P.Zeta.W.WeightedUPartitionInsertionBound
public import P.Zeta.P.PartitionSumTranslationIdentity
public import P.Zeta.A.AuxiliaryPartitionSumRemoval
public import P.Zeta.G.GatheredURemovalBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem DiscretizationSteps.mono_error {E : ZeroDensityData2 L} {m r : ℕ} {δ δ' : ℝ} {a : GaloisWeightFamily L} (h : E.liftStable m r δ a)
    (hδ : δ ≤ δ') : E.liftStable m r δ' a := by
  intro q q' _ _ X X' hq hq' hX hX' hpr
  exact le_trans (h q q' X X' hq hq' hX hX' hpr) hδ

theorem busemann_center_change_of_stability (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b F.B (E.S.nu2 F.u) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu2 F.profileTower) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := DiscretizationSteps.busemann_add_difference_sum_le_error hH (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := DiscretizationSteps.pairing_sub_error_le_discretized_pairing hH (k + 1)
  obtain ⟨k₃, c₃, h₃⟩ := DiscretizationSteps.b_lower_bound_add_u_partitions hH (k + 1)
  obtain ⟨k₄, c₄, h₄⟩ := DiscretizationSteps.gram_iterated_coord_bound hH (k + 1)
  obtain ⟨kRemoveAux, cRemoveAux, h₅⟩ := DiscretizationSteps.busemann_remove_aux_sum_le hH (k + 1)
  obtain ⟨kRemoveGathered, c₆, h₆⟩ := DiscretizationSteps.b_lower_bound_remove_gathered_u hH (k + 1)
  refine ⟨k₁ + k₂ + k₃ + k₄ + kRemoveAux + kRemoveGathered, c₁ + c₂ + c₃ + c₄ + cRemoveAux + c₆, ?_⟩
  intro E hE F hR
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hStableOfLe : ∀ k₀ : ℕ, k₀ ≤ k₁ + k₂ + k₃ + k₄ + kRemoveAux + kRemoveGathered → E.liftStable F.m F.r (E.Z ^ k₀)⁻¹ (E.weight3 F.v) := by
    intro k₀ hk₀
    refine DiscretizationSteps.mono_error hR ?_
    exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ (by linarith) hk₀)
  have s₁ := h₁ E (hE.mono (by omega)) F (hStableOfLe k₁ (by omega))
  have s₂ := h₂ E (hE.mono (by omega)) F (hStableOfLe k₂ (by omega))
  have s₃ := h₃ E (hE.mono (by omega)) F (hStableOfLe k₃ (by omega))
  have s₄ := h₄ E (hE.mono (by omega)) F (hStableOfLe k₄ (by omega))
  have s₅ := h₅ E (hE.mono (by omega)) F (hStableOfLe kRemoveAux (by omega))
  have s₆ := h₆ E (hE.mono (by omega)) F (hStableOfLe kRemoveGathered (by omega))
  have hb : 0 < E.g.β := E.g.betaPos
  have hi : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos (by linarith) k)
  have hInvZMulSixLeOne : E.Z⁻¹ * 6 ≤ 1 := by
    calc E.Z⁻¹ * 6 = 6 / E.Z := by ring
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hBetaInvPowStep : E.g.β * (E.Z ^ (k + 1))⁻¹ * 6 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc E.g.β * (E.Z ^ (k + 1))⁻¹ * 6 = (E.g.β * (E.Z ^ k)⁻¹) * (E.Z⁻¹ * 6) := by
          rw [pow_succ, mul_inv]; ring
      _ ≤ (E.g.β * (E.Z ^ k)⁻¹) * 1 := mul_le_mul_of_nonneg_left hInvZMulSixLeOne (mul_pos hb hi).le
      _ = E.g.β * (E.Z ^ k)⁻¹ := mul_one _
  linarith

end ZetaTheory.ZeroDensityData2

end
