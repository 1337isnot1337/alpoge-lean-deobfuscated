/- Reading edition
Proves that the band indicator profile associated with a grid index and scale takes only
the values zero and one.
-/

module
public import P.ZeroEstimates.S.StagedRectangleDepletion
public import P.ZeroEstimates.B.BandIndicatorAndLogWindowMeasurability

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Smallness

theorem profile_eq_zero_or_one (g : ExtendedGridPoint) (iA : ℕ) (Q : ℝ) (m : ℕ) (μ : ℝ) :
    interiorBandProfile g iA Q m μ = 0 ∨ interiorBandProfile g iA Q m μ = 1 := by
  unfold interiorBandProfile ExtendedGridPoint.bandIndicatorProfile
  split_ifs with hm
  · by_cases h : iA + 1 ≤ upperBandIndex g iA Q
    · have key := ZeroEstimates.BandIndicatorLemmas.sum_indicator_layers_eq_Ioc g h μ
      have hc : ((∑ i ∈ Finset.Ico (iA + 1) (upperBandIndex g iA Q), (g.schemeTensor i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((upperBandIndex g iA Q : ℝ) * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
        rw [NNReal.coe_sum, ← key]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : μ ∈ g.schemeTensor i <;> simp [Set.indicator, hi]
      rcases Set.indicator_eq_zero_or_self (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((upperBandIndex g iA Q : ℝ) * g.η))) (fun _ => (1 : ℝ)) μ with h0 | h1
      · exact Or.inl (NNReal.coe_eq_zero.mp (hc.trans h0))
      · exact Or.inr (NNReal.coe_eq_one.mp (hc.trans h1))
    · left
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  · exact Or.inl rfl

end Smallness

end ZeroEstimates.Field.Quantitative2.LowerBound
