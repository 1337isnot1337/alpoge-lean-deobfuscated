/- Reading edition
Defines statements about zeros of an integer linear recurrence. It proves none of them. reverseStateRecurrenceStep shifts a state forward and sets its last component to a sum pairing coefficients with reversed state indices. paddedSkolemSequence takes the order from the coefficient list length, pads missing initial values with 0, and ignores extra initial values. FirstZeroWithinBound, ComputableRecurrenceZeroBound, SkolemZeroExistenceDecidable and ComputableSkolemZeroDescription are defined propositions, not proved results. Warning: the decidability and computability names state propositions. Nothing here establishes them.
-/

module
public import Mathlib

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

def reverseStateRecurrenceStep (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

def reverseStateRecurrenceTerm (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (reverseStateRecurrenceStep N c)^[k] u0 ⟨0, h⟩ else 0

def FirstZeroWithinBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, reverseStateRecurrenceTerm N c u0 k = 0) → ∃ k ≤ B N M, reverseStateRecurrenceTerm N c u0 k = 0

def ComputableRecurrenceZeroBound : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ FirstZeroWithinBound B

def paddedSkolemSequence (c u0 : List ℤ) (k : ℕ) : ℤ :=
  reverseStateRecurrenceTerm c.length (fun i => c.get i) (fun i => u0.getD i 0) k

def SkolemZeroExistenceDecidable : Prop := ComputablePred fun p : List ℤ × List ℤ => ∃ k, paddedSkolemSequence p.1 p.2 k = 0

def ComputableSkolemZeroDescription : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧ ∀ (p : List ℤ × List ℤ) (k : ℕ),
    paddedSkolemSequence p.1 p.2 k = 0 ↔ k ∈ (Z p).1 ∨ ∃ entry ∈ (Z p).2, entry.1 ≤ k ∧ k % entry.2 = entry.1 % entry.2

end ArithmeticCore.Roth2.Subspace2
