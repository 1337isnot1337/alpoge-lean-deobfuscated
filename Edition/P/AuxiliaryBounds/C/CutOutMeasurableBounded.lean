/- Reading edition
Shows that if the admissible window is measurable, then each cut-out of a decreasing
profile layer is measurable and uniformly bounded in μ by some constant.
-/

module
public import P.AuxiliaryBounds.L.LogMeasureInnerProduct

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.WindowPartition.GeneralPosition2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {J : Type}

theorem measurable_and_bounded_cutOut (hSetEq10 : MeasurableSet (admissibleInterval p)) {x : ℕ → ℝ → ℝ≥0} (hx : IsDecreasingProfile n x) (j : ℕ) :
    Measurable (ZeroEstimates.cut2 p (x j)) ∧ ∃ B : ℝ≥0, ∀ μ, ZeroEstimates.cut2 p (x j) μ ≤ B := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hx
  refine ⟨(hm j).indicator hSetEq10, B, fun μ => ?_⟩
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    exact hB j μ
  · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
    exact zero_le

variable {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

end ZeroEstimates.Cone.WindowPartition.GeneralPosition2
