import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import RationalAbc.LocalEstimate.Parameters

/-!
# Gaussian pairs indexed by Witt coordinates

Reading edition of Alpöge–Anonymous–Claude, project 11.

At level j the two coordinates are independent centered Gaussians
of variance max ((j + 1) κ) 0. For the box estimates κ = σ². The strip
restricts their sum and truncation restricts the second coordinate.
The signed offset y is the upper endpoint A + Δ minus the first coordinate.
This file states the slab and box bounds used in the reduction.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.LocalEstimate

section Pairs
variable {B : Type} [Fintype B]

-- Project 11 · P.M31764 · lines 18–20
abbrev PairSample (B : Type) : Type := B → ℝ × ℝ
def gaussianPairs (j : B → ℕ) (κ : ℝ) : Measure (PairSample B) := Measure.pi fun β =>
  (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod (gaussianReal 0 ((j β + 1) * κ).toNNReal)

-- Project 11 · P.M31764 · lines 22–22
def pairSum (ω : PairSample B) (β : B) : ℝ := (ω β).1 + (ω β).2

namespace BoxParameters
variable (P : BoxParameters)

-- Project 11 · P.M31764 · lines 38–40
def strip : Set (PairSample B) := {ω | ∀ β, P.A ≤ pairSum ω β ∧ pairSum ω β < P.A + P.Δ}
def truncatedStrip : Set (PairSample B) := P.strip ∩ {ω | ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < P.R}
def y (ω : PairSample B) (β : B) : ℝ := P.A + P.Δ - (ω β).1

end BoxParameters
end Pairs

-- Project 11 · P.M29448 · lines 15–17
variable {ι : Type} (dep : ι → ℕ) in
abbrev level : WittCoordIdx dep → ℕ := fun β => β.1.2

-- Project 11 · P.M57609 · lines 42–43
def SlabBound : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (σ c w : ℝ) (T : Finset B), 0 < σ → 0 ≤ w → T.Nonempty →
  (gaussianPairs j (σ ^ 2)).real {ω | c ≤ ∑ β ∈ T, (ω β).1 ∧ ∑ β ∈ T, (ω β).1 ≤ c + w} ≤ 2 / 5 * w / σ

-- Project 11 · P.M57609 · lines 44–50
def BoxMeasureBounds : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ) (P : BoxParameters),
  (∀ l, dep l ≤ n) → ScaleConditions (Fintype.card (WittCoordIdx dep)) n a e σ → P = boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ →
  ∃ v : ℝ, 2 * massLowerBound dep n a e ≤ v ∧
    v ≤ (gaussianPairs (level dep) (σ ^ 2)).real (P.truncatedStrip ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}) ∧
    (∀ I : Finset (WittCoordIdx dep), (gaussianPairs (level dep) (σ ^ 2)).real (P.truncatedStrip ∩ {ω | ∀ β,
      P.y ω β - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) ≤ 3 * v) ∧
    (gaussianPairs (level dep) (σ ^ 2)).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ 1 / σ

-- Project 11 · P.M57609 · lines 104–104
def BoxReduction : Prop := ScaleInequalities → BoxMeasureBounds

end RationalAbcReading.LocalEstimate
