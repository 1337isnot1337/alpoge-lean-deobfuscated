/- Reading edition
Defines counts of indices whose monomial support exceeds a dyadic threshold, the finite
type of small level and dyadic index pairs, tagged versions, a ceiling K·log2 n budget and
a reflected index map.
-/

module
public import P.Zeta.P.PeakWindowRampProfileDefinitions
public import P.Zeta.S.ShiftedProfileStageDefinitions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound

open ZeroEstimates ZetaTheory.MatrixExpBound

open Classical

def thresholdCount (η β : ℝ) (r h₀ : ℕ) (x : Fin (segmentDegree β r + 1) × Fin (2 ^ h₀)) (k : ℤ) : ℕ :=
  ((Finset.range r).filter fun ν =>
    ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * shiftedSegmentWeights 1 η β r (x.1 : ℕ) ν k).card

def SmallIndexPair (β : ℝ) (r h₀ : ℕ) : Type :=
  {x : Fin (segmentDegree β r + 1) × Fin (2 ^ h₀) //
    ((x.1 : ℕ) : ℝ) ≤ β * segmentDegree β r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70}

instance (β : ℝ) (r h₀ : ℕ) : Fintype (SmallIndexPair β r h₀) := by
  unfold SmallIndexPair; infer_instance

instance (β : ℝ) (r h₀ : ℕ) : DecidableEq (SmallIndexPair β r h₀) := by
  unfold SmallIndexPair; infer_instance

abbrev TaggedSmallIndex (Φ : Type) (β : ℝ) (r h₀ : ℕ) : Type := Φ × SmallIndexPair β r h₀

def taggedThresholdCount (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : TaggedSmallIndex Φ β r h₀) : ℤ → ℕ :=
  thresholdCount η β r h₀ α.2.1

def logCeilBudget (K : ℝ) (n : ℕ) : ℕ := ⌈K * Real.logb 2 n⌉₊

def reflectedIndex {Φ : Type} {β : ℝ} {r h₀ : ℕ} (φ : Φ) (i : Fin (r + 1)) (x : SmallIndexPair β r h₀) :
    TaggedSmallIndex Φ β r h₀ × Fin (r + 1) :=
  ((φ, x), ⟨r - i, by omega⟩)

end ZetaTheory.SieveParams.towerOutputBound
