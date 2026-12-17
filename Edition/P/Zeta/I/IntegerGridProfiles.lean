/- Reading edition
Defines `WeightSystem` profiles indexed by depth and integer height, their conversion
to step functions on positive reals, `withinBounds` conditions (antitone in depth,
values at most 1, and bounded depth and height support), the exponential weight `wt`,
an indicator profile from a height-dependent cutoff, `countAboveThreshold`, and
`HasPositiveStepGap`, a lower bound on successive-depth drops where the next value is
positive. The last name overstates the definition. It assumes no `0 < ν`, so a positive
gap is not guaranteed. Note `toBoundedStep` converts an arbitrary profile with no
boundedness hypothesis, and `exists_weights_halve_of_truncate` is the indicator
profile itself, with no existence claim, halving, or truncation.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.NNReal.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

abbrev WeightSystem : Type := ℕ → ℤ → ℝ≥0

namespace WeightSystem

def toBoundedStep (P : WeightSystem) (h η : ℝ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if 0 < μ then P j (⌈Real.log (μ / h) / η⌉ - 1) else 0

def withinBounds (P : WeightSystem) (m : ℕ) (k₀ k₁ : ℤ) : Prop :=
  (∀ k, Antitone fun j => P j k) ∧ (∀ j k, P j k ≤ 1) ∧ (∀ j k, m ≤ j → P j k = 0) ∧
    ∀ j k, P j k ≠ 0 → k₀ ≤ k ∧ k < k₁

def wt (P : WeightSystem) (η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) : ℝ :=
  ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico k₀ k₁,
    (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))

def exists_weights_halve_of_truncate (f : ℤ → ℕ) : WeightSystem := fun j k => if j < f k then 1 else 0

open Classical in
def countAboveThreshold (P : WeightSystem) (m : ℕ) (θ : ℝ≥0) (k : ℤ) : ℕ :=
  ((Finset.range m).filter fun j => θ < P j k).card

def HasPositiveStepGap (P : WeightSystem) (ν : ℝ) : Prop :=
  ∀ j k, 0 < P (j + 1) k → 1 / ν ≤ (P j k : ℝ) - P (j + 1) k

end WeightSystem

end ZetaTheory
