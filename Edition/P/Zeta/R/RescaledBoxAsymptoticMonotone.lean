/- Reading edition
Under admissible data and comparison with modular approximations, proves the rescaled box
family is asymptotically monotone at scale T^{1/1000} with parameters 5Λ + 100 and 5e.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.B.BaseGridBandAndWeightIdentities
public import P.Zeta.B.BandBlockWeightBasicProperties
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.G.GradedFamilyModulusContinuity
public import P.Zeta.C.CappedProfileValuationTransfer
public import P.Zeta.V.ValuationDominationOperations
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.M.ModulusChangeForCappedStacks

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.RescaledBox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter ZetaTheory.Base

theorem rescaled_asymp_monotone (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N],
    WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : CoordIndex2 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      HasUniformPathApproximation y R' D o → AsympMonotone y S Λ e →
      UniformStackApproximation sc (fun α : CoordIndex2 κ m => (fifthBandBlockWeight η m α.2).toBoundedStep h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc W ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η), (∀ α, CellApproximationBounds (ζ α)) →
        Le liftAdd y (StructuralData.stack fun α => (ζ α).toStructuralData) e₁) →
      AsympMonotone (StructuralData.smul 5 (changeModulus (1 / 5) (fun _ : CoordIndex2 κ m => W) y)) (sc.T ^ (1 / 1000 : ℝ)) (5 * Λ + 100) (5 * e) := by
  refine ⟨0, fun ce _ => ⟨0, 4000, fun C c _ hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ H W _ hWBound _ y R' D o U δ e₁ S Λ e _ _ _ _ _ _ _ _ hLambdaNonneg _ hS _ _ _
    hMod _ _
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.theta_ge_hundred
  have hThetaGe100 : (100 : ℝ) ≤ Θ := H.theta_ge_hundred
  have hThetaPowLeT : Θ ^ 4000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta hc) H.hThetaPowBound
  have hTNonneg : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hThetaPowLeT
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hOneLeTheta) hThetaPowLeT
  have key : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hTNonneg (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hThetaPowLeT
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hWPos : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne W))
  have hLogNNonneg : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hWLeN : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right hWPos.le (one_le_pow₀ hOneLeT)) hWBound
  have hLogWLe : Real.log W ≤ Real.log N := Real.log_le_log hWPos hWLeN
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ Θ * (2 * Θ) := by
    simp only [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hm : (m : ℝ) ≤ Θ := H.hmLeTheta2
    have hκ : (κ : ℝ) ≤ Θ := H.hKappaLeTheta
    exact mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hCardLogN : (Fintype.card (CoordIndex2 κ m) : ℝ) * Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hLogNLeTheta : Real.log N ≤ Θ := H.hNLeTwoTheta
    calc (Fintype.card (CoordIndex2 κ m) : ℝ) * Real.log N ≤ (Θ * (2 * Θ)) * Θ :=
          mul_le_mul hcard hLogNLeTheta hLogNNonneg (by positivity)
      _ = Θ ^ 3 * 2 := by ring
      _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Θ ^ 4 := by ring
      _ ≤ _ := key
  have hCardLogW : (Fintype.card (CoordIndex2 κ m) : ℝ) * Real.log W ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hLogWLe (Nat.cast_nonneg _)) hCardLogN
  have hModAux := asymp_monotone_mono_scale hMod hLambdaNonneg hS
  have hInf := asymp_monotone_change_modulus (q' := fun _ : CoordIndex2 κ m => W) (θ := 1 / 5)
    (by rw [div_le_one (by norm_num)]; norm_num) hModAux
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hCardLogN)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hCardLogW)
  have hFinal := asympMonotone_smul3 5 hInf
  refine asympMonotone_mono hFinal ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact le_rfl

end ZetaTheory.Base.RescaledBox
