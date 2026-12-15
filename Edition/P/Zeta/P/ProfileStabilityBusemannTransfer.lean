/- Reading edition
Uses band approximation and sufficiently strong weight stability to transfer a Busemann
lower bound between two specified vectors and evaluation points.
-/

module

public import P.Zeta.D.DescentStepPartitionSuperadditivity
public import P.Zeta.D.DescentStepPartitionEntropyBound
public import P.Zeta.D.DescentStepBaseToTargetComparison
public import P.Zeta.D.DescentStepPartitionSubtraction
public import P.Zeta.D.DescentStepDropPartitionFromNu

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem profile_stability_mono_error {E : ZeroDensityData2 L} {m r : ℕ} {δ δ' : ℝ} {a : GaloisWeightFamily L} (h : E.liftStable m r δ a) (hδ : δ ≤ δ') :
    E.liftStable m r δ' a := by
  intro q q' _ _ X X' h1 h2 h3 h4 h5
  exact (h q q' X X' h1 h2 h3 h4 h5).trans hδ

theorem busemann_transfer_of_weight_stability (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b F.B (E.S.nu2 F.digitPartitionSum) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.gatheredWeight (E.S.nu2 (E.piSuffixProd F.σ F.r F.X.baseCoord7)) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := DescentStep2.pairing_base_partition_superadditive hH (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := DescentStep2.partition_pairing_ge_entropy hH (k + 1)
  obtain ⟨k₃, c₃, h₃⟩ := DescentStep2.pairing_base_le_target_with_partition hH (k + 1)
  obtain ⟨k₄, c₄, h₄⟩ := DescentStep2.pairing_add_partition_sub_entropy_le hH (k + 1)
  obtain ⟨auxExponent, hAuxExponent, h₅⟩ := DescentStep2.pairing_le_pairing_low_digits_sum hH (k + 1)
  refine ⟨max k₁ (max k₂ (max k₃ (max k₄ auxExponent))), max c₁ (max c₂ (max c₃ (max c₄ hAuxExponent))), ?_⟩
  intro E hE F hR
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hWeightForAllPowers : ∀ j, j ≤ max k₁ (max k₂ (max k₃ (max k₄ auxExponent))) → E.liftStable F.m F.r (E.Z ^ j)⁻¹ (E.weight3 F.v) :=
    fun j hj => profile_stability_mono_error hR (inv_anti₀ (pow_pos hZPos _) (pow_le_pow_right₀ hOneLeZ hj))
  have e₁ := h₁ E (hE.mono (by omega)) F (hWeightForAllPowers k₁ (by omega))
  have e₂ := h₂ E (hE.mono (by omega)) F (hWeightForAllPowers k₂ (by omega))
  have e₃ := h₃ E (hE.mono (by omega)) F (hWeightForAllPowers k₃ (by omega))
  have e₄ := h₄ E (hE.mono (by omega)) F (hWeightForAllPowers k₄ (by omega))
  have e₅ := h₅ E (hE.mono (by omega)) F (hWeightForAllPowers auxExponent (by omega))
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
