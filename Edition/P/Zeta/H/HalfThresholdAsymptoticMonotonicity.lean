/- Reading edition
Establishes asymptotic monotonicity for the half-threshold lift with the original block
and error parameters and the constant increased by twenty.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.H.HalfThresholdLiftStage
public import P.Zeta.T.ThresholdModulusLift

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.HalfThresholdStage

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem asymp_monotone_of_band_approximant (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → WeightSystem)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ Condition const2 em →
    ∀ Y : ProfileComparisonData w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2 em,
    AsympMonotone (PrimePowerApproximation.thresholdLift (1 / 2) (fun _ : σ => q₂) Y.y) Condition (const2 + 20) em := by
  refine ⟨0, fun ce _ => ⟨2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ Condition const2 em H Y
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
  have hq2Pos : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have hQ2LeQ : (q₂ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right hq2Pos.le (one_le_pow₀ hOneLeT)) H.hQTwoScale
  have hLogQ2Le : Real.log q₂ ≤ Real.log q := Real.log_le_log hq2Pos hQ2LeQ
  have hsum : (Fintype.card σ : ℝ) * Real.log q ≤ Condition := by
    rw [H.hBlockEq5]
    calc (Fintype.card σ : ℝ) * Real.log q ≤ Θ * Θ :=
          mul_le_mul H.step.names H.qCondition hLogQNonneg (by linarith)
      _ = Θ ^ 2 := by ring
      _ ≤ _ := key
  have hCardLogLe : (Fintype.card σ : ℝ) * Real.log q₂ ≤ Condition :=
    le_trans (mul_le_mul_of_nonneg_left hLogQ2Le (Nat.cast_nonneg _)) hsum
  refine PrimePowerApproximation.asympMonotone_thresholdLift (q' := fun _ : σ => q₂) (by norm_num) Y.mod ?_ ?_
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hCardLogLe

end ZetaTheory.DefectVanishesOn.HalfThresholdStage
