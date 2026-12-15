/- Reading edition
Proves approximate superadditivity of the descent-step pairing when combining the base
element with the partition element under low-digit stability and the band-approximant
hypothesis.
-/

module

public import P.Zeta.D.DescentStepConfigurationData
public import P.Zeta.B.BusemannAlmostAdditivityBounds
public import P.Zeta.D.DescentStepMomentAndNormBounds
public import P.Zeta.D.DescentStepGramUpperBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStep2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_base_partition_superadditive (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b F.B (E.S.nu2 F.digitPartitionSum) + E.S.b (partitionValue E.w.W F.X.V) (E.S.nu2 F.digitPartitionSum) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (F.B ⊞₂ partitionValue E.w.W F.X.V) (E.S.nu2 F.digitPartitionSum) := by
  intro k
  obtain ⟨scaleExponent, cs, hs⟩ := ZetaTheory.ZeroDensityData2.busemann_box_add_ge (L := L) 6 k
  obtain ⟨otherExponent, co, ho⟩ := StepOrthogonality.transferred_gram_le_inv_pow (L := L) (scaleExponent + 1)
  obtain ⟨cn, hn⟩ := StepOrthogonality.step_moment_norm_gram_bounds (L := L)
  refine ⟨otherExponent, max (max cs co) (max cn (scaleExponent + 4)), fun E hE F hR => ?_⟩
  have hWithinCs : E.withinBounds cs := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hWithinCo : E.withinBounds co := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hWithinCn : E.withinBounds cn := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc : scaleExponent + 4 ≤ max (max cs co) (max cn (scaleExponent + 4)) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hBLe, hNormBLe, hVAux, hVn, hd, hip⟩ := hn E hWithinCn F
  have hOtherEstimate := ho E hWithinCo F hR
  have hHundredLeZ := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hOneLeZ : 1 ≤ E.Z := by linarith
  have hcR : scaleExponent + 4 ≤ E.depth6 := hc.trans hE.1
  have hZT : E.Z ^ (scaleExponent + 4) ≤ E.sc.T := (pow_le_pow_right₀ hOneLeZ hc).trans hE.2.1
  have hOneLeT : 1 ≤ E.sc.T := (one_le_pow₀ hOneLeZ).trans hZT
  have hTPos : 0 < E.sc.T := by linarith
  have hTPowLeBeta : E.sc.T ^ E.depth6 ≤ E.g.β := E.width_params_exist.1.2.2.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
  have hBetaPos : 0 < E.g.β := lt_of_lt_of_le (pow_pos hTPos _) hTPowLeBeta
  have hETSqLeInvZPow : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (scaleExponent + 1))⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (pow_nonneg hTPos.le 2)
      _ ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hTPos 3) (pow_le_pow_right₀ hOneLeT (by omega)))
            (pow_nonneg hTPos.le 2)
      _ = E.sc.T⁻¹ := by field_simp; try ring
      _ ≤ (E.Z ^ (scaleExponent + 4))⁻¹ := inv_anti₀ (pow_pos hZPos _) hZT
      _ ≤ (E.Z ^ (scaleExponent + 1))⁻¹ := inv_anti₀ (pow_pos hZPos _) (pow_le_pow_right₀ hOneLeZ (by omega))
  have hε : pairing2 (E.S.reduce2 F.B) (E.S.reduce2 (partitionValue E.w.W F.X.V)) - pairing2 F.B (partitionValue E.w.W F.X.V) ≤ (E.Z ^ scaleExponent)⁻¹ := by
    have h2 : 2 * (E.Z ^ (scaleExponent + 1))⁻¹ ≤ (E.Z ^ scaleExponent)⁻¹ := by
      rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
      have : 2 * E.Z⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hZPos]; linarith
      calc (E.Z ^ scaleExponent)⁻¹ * (2 * E.Z⁻¹) ≤ (E.Z ^ scaleExponent)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.2 (pow_nonneg hZPos.le _))
        _ = (E.Z ^ scaleExponent)⁻¹ := mul_one _
    linarith
  have hvol : E.S.volume3 (E.S.nu2 F.digitPartitionSum) = 0 := (E.S.stageFactor.center_properties F.digitPartitionSum F.digitPartitionSum).2.1
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg hBetaPos.le hZPos.le)
  have hdist : dist (E.S.nu2 F.digitPartitionSum) ImportedChain.o ≤ E.A * E.Z ^ 6 := by
    rw [hA]
    calc dist (E.S.nu2 F.digitPartitionSum) ImportedChain.o ≤ E.g.β * E.Z ^ 6 := hd
      _ ≤ E.g.β * E.Z * E.Z ^ 6 := by
          have : E.g.β * E.Z ^ 6 ≤ E.g.β * E.Z ^ 6 * E.Z :=
            le_mul_of_one_le_right (mul_nonneg hBetaPos.le (pow_nonneg hZPos.le _)) hOneLeZ
          linarith [show E.g.β * E.Z ^ 6 * E.Z = E.g.β * E.Z * E.Z ^ 6 by ring]
  have hNormBLeZSix : norm2 F.B ≤ E.Z ^ 6 := hNormBLe.trans (le_self_pow₀ hOneLeZ (by norm_num))
  have hNormVLeZSix : norm2 (partitionValue E.w.W F.X.V) ≤ E.Z ^ 6 :=
    hVn.trans (pow_le_pow_right₀ hOneLeZ (by norm_num))
  exact hs E hWithinCs F.B (partitionValue E.w.W F.X.V) (E.S.nu2 F.digitPartitionSum) hBLe hVAux hNormBLeZSix hNormVLeZSix hε hvol hdist

end ZetaTheory.ZeroDensityData2.DescentStep2

end
