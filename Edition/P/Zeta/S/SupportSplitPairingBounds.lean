/- Reading edition
For large x and admissible scale data, gives pairing lower bounds at large primes and at
the special prime, the latter bounded by the entropy budget minus a tiny error.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.Z.ZeroDensityPairingLowerBound
public import P.Zeta.M.MainPairingLowerBound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem RefinedSetup.eventually_step_bound (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ v : R.supp → Fin Support2.I → ZeroDensityData2.WeightProfile L, (∀ p b, (R.L' p).admissibleWeight Support2.exponentBound (Support2.scaledWeightPerPrime p.1) (v p b)) →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      (∀ p ∈ R.attachedLargePrimeSupport,
        (R.chain2 p.1).b (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) ≤
            ∑ b, ((R.L' p).A : ℝ) * totalWeightSum Support2.exponentBound ((R.L' p).weight3 (v p b)) + Support2.scaledWeightPerPrime p.1 * R.entropyBudget2 +
              (Support2.I + 1) * Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) ∧
          Support2.scaledWeightPerPrime p.1 * R.entropyBudget2 - (Support2.I + 1) * Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) ≤
            (R.chain2 p.1).b (R.coordinatePartition X blockPoints) ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints))) ∧
      ∀ p ∈ R.attachedSuppAtQ, Support2.twiceSquareScale * R.entropyBudget2 - Support2.twiceSquareScale * Support2.x ^ (-8 : ℝ) ≤
        (R.chain2 p.1).b (R.coordinatePartition X blockPoints) ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := ZeroDensityPairing.pairing_lower_bound_of_band hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := ZeroDensityPairing.pairing_lower_bound_main hH β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ bound5 (le_trans (le_max_left _ _) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, hx₂⟩ := h₂ bound5 (le_trans (le_max_right _ _) hc) windowProfileFamily2 upperExponent c B
  refine ⟨max x₁ x₂, fun Support2 R hx v hV X blockPoints hU => ⟨?_, ?_⟩⟩
  · exact hx₁ Support2 R (le_trans (le_max_left _ _) hx) v hV X blockPoints hU
  · exact hx₂ Support2 R (le_trans (le_max_right _ _) hx) v hV X blockPoints hU

end ZetaTheory
