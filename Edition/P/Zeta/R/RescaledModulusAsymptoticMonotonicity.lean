/- Reading edition
Establishes asymptotic monotonicity for the rescaled modulus change with constant 10C +
300 and error ten times the original monotonicity error.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.R.RescaledModulusChangeStage
public import P.Zeta.R.RescaledExcessProfileIdentities
public import P.Zeta.G.GradedFamilyModulusContinuity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.RescaledModulusStage

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem asympMonotone_of_stage (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ Condition const2 em →
    ∀ Y : ProfileComparisonData w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => profileExcess (weightedBandProfile r (g α.1) α.2) (1 / 2))
      (fun α => auxiliaryBandProfile r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2 em,
    AsympMonotone (rescaledModulusChange q₁ Y.y) Condition (10 * const2 + 300) (10 * em) := by
  refine ⟨0, fun ce _ => ⟨2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ Condition const2 em H Y
  have hThetaOne : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hThetaPowLeT : Θ ^ 2000 ≤ sc.T := le_trans (pow_le_pow_right₀ hThetaOne hc) H.step.pow_le
  have hTNonneg : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hThetaPowLeT
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hThetaOne) hThetaPowLeT
  have key : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hTNonneg (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hThetaPowLeT
  have hOneLeQ : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hQOnePos : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have hQOneLeQ : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right hQOnePos.le (one_le_pow₀ hOneLeT)) H.qBound2
  have hLogQOneLeLogQ : Real.log q₁ ≤ Real.log q := Real.log_le_log hQOnePos hQOneLeQ
  have hsum : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Condition := by
    rw [H.hBlockEq3]
    calc (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Θ * Θ :=
          mul_le_mul H.step.names H.qCondition hLogQNonneg (by linarith)
      _ = Θ ^ 2 := by ring
      _ ≤ _ := key
  have hCardMulLogQOneLe : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q₁ ≤ Condition :=
    le_trans (mul_le_mul_of_nonneg_left hLogQOneLeLogQ (Nat.cast_nonneg _)) hsum
  have hConstQOneEstimate := asymp_monotone_change_modulus (q' := fun _ : σ₀ × Fin (r + 1) => q₁) (θ := 1 / 10)
    (by rw [div_le_one (by norm_num)]; norm_num) Y.mod
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hCardMulLogQOneLe)
  have hTenAux := asympMonotone_smul3 10 hConstQOneEstimate
  refine asympMonotone_mono hTenAux ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact le_rfl

end ZetaTheory.DefectVanishesOn.RescaledModulusStage
