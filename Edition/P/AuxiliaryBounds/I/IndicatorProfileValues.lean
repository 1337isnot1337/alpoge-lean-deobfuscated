/- Reading edition
Shows that the indicator profile built from scale data takes only the values zero or one
at every level and point.
-/

module
public import P.AuxiliaryBounds.G.GaloisRectangleDecrementChains
public import P.AuxiliaryBounds.B.BandIndicatorProfileIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SwapMoments

theorem profile_eq_zero_or_one (g : ExtendedGridPoint) (iA : ℕ) (Q : ℝ) (m : ℕ) (μ : ℝ) :
    interiorBandProfile g iA Q m μ = 0 ∨ interiorBandProfile g iA Q m μ = 1 := by
  unfold interiorBandProfile ExtendedGridPoint.bandIndicatorProfile
  split_ifs with hm
  · by_cases h : iA + 1 ≤ upperBandIndex g iA Q
    · have key := ZeroEstimates.BandIndicatorLemmas.sum_indicator_layers_eq_Ioc g h μ
      have hc : ((∑ i ∈ Finset.Ico (iA + 1) (upperBandIndex g iA Q), (g.windowBand i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((upperBandIndex g iA Q : ℝ) * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
        rw [NNReal.coe_sum, ← key]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : μ ∈ g.windowBand i <;> simp [Set.indicator, hi]
      rcases Set.indicator_eq_zero_or_self (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((upperBandIndex g iA Q : ℝ) * g.η))) (fun _ => (1 : ℝ)) μ with h0 | h1
      · exact Or.inl (NNReal.coe_eq_zero.mp (hc.trans h0))
      · exact Or.inr (NNReal.coe_eq_one.mp (hc.trans h1))
    · left
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  · exact Or.inl rfl

end SwapMoments

end ZeroEstimates.Field.Quantitative2.LowerBound
