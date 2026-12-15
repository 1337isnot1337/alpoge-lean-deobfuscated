/- Reading edition
Proves that cutting out any level of a decreasing profile onto a measurable admissible
window produces a measurable function with a uniform nonnegative upper bound.
-/

module
public import P.ZeroEstimates.L.LogMeasureLinearityAndCauchySchwarz

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.ProjectiveApproximation.GeneralPosition2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {J : Type}

theorem measurable_and_bounded_cutOut (hWindowMeas2 : MeasurableSet (admissibleWindow p)) {x : ℕ → ℝ → ℝ≥0} (hx : IsDecreasingProfile n x) (j : ℕ) :
    Measurable (ZeroEstimates.cut2 p (x j)) ∧ ∃ B : ℝ≥0, ∀ μ, ZeroEstimates.cut2 p (x j) μ ≤ B := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hx
  refine ⟨(hm j).indicator hWindowMeas2, B, fun μ => ?_⟩
  by_cases hμ : μ ∈ admissibleWindow p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    exact hB j μ
  · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
    exact zero_le

variable {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

end ZeroEstimates.Cone.ProjectiveApproximation.GeneralPosition2
