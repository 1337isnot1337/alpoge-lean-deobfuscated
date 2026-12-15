/- Reading edition
Defines a fivefold rescaled modulus-change operator on graded families and proves a
comparison bound against stacked local approximants with error 5e1 + 5e plus a scaling
tail.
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
public import P.Zeta.R.RescaledBoxQualityBounds
public import P.Zeta.R.RescaledBoxAsymptoticMonotone
public import P.Zeta.F.FifthBandWeights
public import P.Zeta.R.RescaledBoxComparison

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter

def rescaledChangeModulus {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (W : ℕ) [NeZero W] (y : StructuralData w (∀ α, ZMod (q α))) : StructuralData w (∀ α, ZMod (q α)) :=
  StructuralData.smul 5 (changeModulus (1 / 5) (fun _ => W) y)

theorem meet2 (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∃ C c : ℕ,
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
      HasUniformPathApproximation (rescaledChangeModulus W y) (5 * R' + Θ ^ C) (5 * D + sc.T ^ c) (5 * o + sc.T ^ (-(49 / 50 : ℝ))) ∧
      AsympMonotone (rescaledChangeModulus W y) (sc.T ^ (1 / 1000 : ℝ)) (5 * Λ + 100) (5 * e) ∧
      UniformStackApproximation sc (fun α : CoordIndex2 κ m => (bandBlockWeight η m α.2).toBoundedStep h η) (rescaledChangeModulus W y) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
        (5 * δ + lowDigitSum sc 9) ∧
      ∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc W ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η), (∀ α, CellApproximationBounds (ζ α)) →
        Le liftAdd (rescaledChangeModulus W y) (StructuralData.stack fun α => (ζ α).toStructuralData) (5 * e₁ + 5 * e + lowDigitSum sc 9) := by
  obtain ⟨a1, hFirstThreshold⟩ := RescaledBox.rescaled_quality_bounds hH
  obtain ⟨a2, hSecondThreshold⟩ := RescaledBox.rescaled_asymp_monotone hH
  obtain ⟨a3, hThirdThreshold⟩ := RescaledBox.rescaled_dominates_valuation hH
  obtain ⟨partitionThreshold, hPartitionThreshold⟩ := RescaledBox.projected_shift_le_scaled_partition hH
  refine ⟨max (max a1 a2) (max a3 partitionThreshold), fun ce hce => ?_⟩
  obtain ⟨C1, c1, t1⟩ := hFirstThreshold ce (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hce)
  obtain ⟨secondWitness, c2, t2⟩ := hSecondThreshold ce (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hce)
  obtain ⟨thirdWitness, thirdConstant, hThirdEstimate⟩ := hThirdThreshold ce (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce)
  obtain ⟨partitionWitness, partitionConstant, hPartitionEstimate⟩ := hPartitionThreshold ce (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce)
  refine ⟨max (max C1 secondWitness) (max thirdWitness partitionWitness), max (max c1 c2) (max thirdConstant partitionConstant), ?_⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ H W _ hHSpec hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
    hDiffAt6 hMod hApproximation2 hBoxDistLeDelta
  exact ⟨t1 _ _ ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)) B x w sc h η ε Θ m κ kl logTwoSteps N R H W hHSpec hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ hDiffAt6 hMod hApproximation2 hBoxDistLeDelta,
    t2 _ _ ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) B x w sc h η ε Θ m κ kl logTwoSteps N R H W hHSpec hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ hDiffAt6 hMod hApproximation2 hBoxDistLeDelta,
    hThirdEstimate _ _ ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)) B x w sc h η ε Θ m κ kl logTwoSteps N R H W hHSpec hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ hDiffAt6 hMod hApproximation2 hBoxDistLeDelta,
    hPartitionEstimate _ _ ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) B x w sc h η ε Θ m κ kl logTwoSteps N R H W hHSpec hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ hDiffAt6 hMod hApproximation2 hBoxDistLeDelta⟩

end ZetaTheory.Base
