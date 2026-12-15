/- Reading edition
Defines integer linear recurrence sequences and formulates computability requirements for
bounding the first zero, deciding zero existence, and describing all zeros by arithmetic
progressions and exceptional indices.
-/

module
public import Mathlib

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

def recStep2 (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

def recSeq2 (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (recStep2 N c)^[k] u0 ⟨0, h⟩ else 0

def SkolemBound2 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, recSeq2 N c u0 k = 0) → ∃ k ≤ B N M, recSeq2 N c u0 k = 0

def ComputableRecurrenceZeroBound : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ SkolemBound2 B

def recSeqList2 (c u0 : List ℤ) (k : ℕ) : ℤ :=
  recSeq2 c.length (fun i => c.get i) (fun i => u0.getD i 0) k

def SkolemDecidable2 : Prop := ComputablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList2 p.1 p.2 k = 0

def SkolemZeroSet2 : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧ ∀ (p : List ℤ × List ℤ) (k : ℕ),
    recSeqList2 p.1 p.2 k = 0 ↔ k ∈ (Z p).1 ∨ ∃ progression2 ∈ (Z p).2, progression2.1 ≤ k ∧ k % progression2.2 = progression2.1 % progression2.2

end ArithmeticCore.Roth2.Subspace2
