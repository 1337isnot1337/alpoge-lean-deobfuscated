/- Reading edition
Defines coordinatewise addition of right summand residues into modular vectors and proves
existence of a transfer state for shifted sums with an explicit accumulated error bound.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.P.PointwiseWeightOrdering
public import P.Zeta.T.ThresholdSplitStateConstruction
public import P.Zeta.R.ResidualStackRightShiftBound
public import P.Zeta.T.ThresholdSplitErrorBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

variable {σ : Type}

def addRightCoordinates {Q : σ → ℕ} {P : σ ⊕ σ → ℕ} (B : ∀ i, ZMod (Q i)) (X : ∀ s, ZMod (P s)) : ∀ i, ZMod (Q i) :=
  fun i => B i + ((X (Sum.inr i)).val : ZMod (Q i))

def shiftRightCoordinates {P : σ ⊕ σ → ℕ} {Q : σ → ℕ} (a : ∀ s, ZMod (P s)) (d : ∀ i, ZMod (Q i)) : ∀ s, ZMod (P s)
  | Sum.inl i => a (Sum.inl i)
  | Sum.inr i => a (Sum.inr i) + ((d i).val : ZMod _)

theorem exists_shifted_sum_transfer : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → WeightSystem} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ auxScale S₁ deltaR s : ℝ} (θ : ℝ≥0) (u : StructuralData w (∀ α, ZMod (q α))),
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).withinBounds m k₀ k₁) → (∀ α, (P' α).withinBounds m k₀ k₁) → (∀ α, (P α).withinBounds m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.VanishingWeights sc (q α) (boundedStepFamily h η K α),
      ControlledApprox u (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (ε * Real.sqrt (Fintype.card σ))) →
    (∀ α, lo ≤ Real.log (q α)) →
    HasUniformPathApproximation u R D o → PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η K) u lo U δ →
    (∀ ζ : ∀ α, CellStableFamily w sc (q₁ α) (boundedStepFamily h η P' α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le liftAdd u (StructuralData.stack fun α => (ζ α).toStructuralData) (δ₁ * Real.sqrt (Fintype.card σ))) →
    AsympMonotone u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    ApproxRegime auxScale S₁ deltaR → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → R + 200 * (θ + 2) * s * (1 + Real.log (s / deltaR)) + 20 ≤ S₁ → D ≤ auxScale / 10 ^ 9 →
    ∃ st : HasLocalProductExpansion w sc h η (Sum.elim (cappedWeights θ K) P) (Sum.elim q qx) (D + 20 * S₁ ^ 6 * Real.log auxScale)
        (R + 200 * (θ + 2) * s * (1 + Real.log (s / deltaR)) + 20) (o + (20 + 4 * θ) * deltaR) (ε + PrimePowerApproximation.thirdOrderTolerance sc),
      st.y = PrimePowerApproximation.reweightedSumFamily θ qx u ∧
      (∀ (moduli4 : σ → ℕ) [∀ i, NeZero (moduli4 i)], (∀ i, (qx i : ℝ) * sc.T ^ 10 ≤ moduli4 i) →
        (∀ i, lo ≤ Real.log (moduli4 i) ∧ Real.log (moduli4 i) ≤ U - 10 * Real.log sc.T) → ∀ J : ∀ i, w.VanishingWeights sc (moduli4 i) (boundedStepFamily h η P i),
          Le addRightCoordinates (StructuralData.stack fun i => (J i).toRationalApproximantFamily.toStructuralData) st.y
            ((δ + PrimePowerApproximation.lowDigitSum sc 4) * Real.sqrt (Fintype.card (σ ⊕ σ)))) ∧
      (∀ baseParam2 : ∀ i, CellStableFamily w sc (q₃ i) (boundedStepFamily h η P i), (∀ i, PrimePowerApproximation.CellApproximationBounds (baseParam2 i)) →
        Le shiftRightCoordinates st.y (StructuralData.stack fun i => (baseParam2 i).toStructuralData)
          (2 * (δ₁ * Real.sqrt (Fintype.card σ) + e₀ + Λ * hKBound6 ((sc.T ^ 9)⁻¹) S +
              PrimePowerApproximation.lowDigitSum sc 3 * (1 + 2 * Real.sqrt (Fintype.card σ))) +
            2 * PrimePowerApproximation.lowDigitSum sc 2 * Real.sqrt (Fintype.card σ) + e₀ +
            (Λ + 20) * hKBound6 (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) := by
  obtain ⟨c₁, h₁⟩ := WeightThresholdSplit.exists_threshold_split_state
  obtain ⟨c₂, h₂⟩ := WeightThresholdSplit.le_residual_stack_right_shift
  obtain ⟨c₃, h₃⟩ := WeightThresholdSplit.threshold_split_error_bound
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ auxScale S₁ deltaR s θ u
    hPair01_3 hSum02Le hSum03Le hThetaData hThetaAux8 hUData hUAux7 hStepData2 hStepAux13 hStepBound21 hIterData hIter2 hSizeOneLeThree hNegRpowNonneg hIterAux hLogTwoPowBound hLogSumBound5 hLogYBound2 hLeA19 hIterA20 hStepAux18 hIterEstimate hPair23_4 hFirstTermLe hIterBase b1 hScaledN hCardMulPowBound hScaledData hScaledAuxData hScaleEstimate8 hScaleAux31 a32 hScaleComparison2 hScaleComparisonAux hFinalEstimate2 hFinalAux3 b2 hConclusion3
  obtain ⟨st, hst⟩ := h₁ (max c₁ (max c₂ c₃)) (le_max_left _ _) θ u hPair01_3 hSum02Le hSum03Le hThetaData hThetaAux8 hUData hUAux7 hStepData2 hStepAux13 hStepBound21 hIterData hIter2 hSizeOneLeThree hNegRpowNonneg hIterAux hLogTwoPowBound hLogSumBound5 hLogYBound2 hLeA19 hIterA20 hStepAux18 hIterEstimate hPair23_4 hFirstTermLe hIterBase b1 hScaledN hCardMulPowBound hScaledData hScaledAuxData hScaleEstimate8 hScaleAux31 a32 hScaleComparison2 hScaleComparisonAux hFinalEstimate2 hFinalAux3 b2 hConclusion3
  refine ⟨st, hst, ?_, ?_⟩
  · rw [hst]
    exact h₂ (max c₁ (max c₂ c₃)) ((le_max_left _ _).trans (le_max_right _ _)) θ u hPair01_3 hSum02Le hSum03Le hThetaData hThetaAux8 hUData hUAux7 hStepData2 hStepAux13 hStepBound21 hIterData hIter2 hSizeOneLeThree hNegRpowNonneg hIterAux hLogTwoPowBound hLogSumBound5 hLogYBound2 hLeA19 hIterA20 hStepAux18 hIterEstimate hPair23_4 hFirstTermLe hIterBase hScaledN hCardMulPowBound hScaledData hScaledAuxData hScaleEstimate8 hScaleAux31 a32 hScaleComparison2 hScaleComparisonAux hFinalEstimate2 hFinalAux3 hConclusion3
  · rw [hst]
    exact h₃ (max c₁ (max c₂ c₃)) ((le_max_right _ _).trans (le_max_right _ _)) θ u hPair01_3 hSum02Le hSum03Le hThetaData hThetaAux8 hUData hUAux7 hStepData2 hStepAux13 hStepBound21 hIterData hIter2 hSizeOneLeThree hNegRpowNonneg hIterAux hLogTwoPowBound hLogSumBound5 hLogYBound2 hLeA19 hIterA20 hStepAux18 hIterEstimate hPair23_4 hFirstTermLe hIterBase hScaledN hCardMulPowBound hScaledData hScaledAuxData hScaleEstimate8 hScaleAux31 a32 hScaleComparison2 hScaleComparisonAux hFinalEstimate2 hFinalAux3 hConclusion3

end ZetaTheory.SieveParams
