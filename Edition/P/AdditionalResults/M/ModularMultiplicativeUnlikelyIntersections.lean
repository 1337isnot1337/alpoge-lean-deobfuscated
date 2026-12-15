/- Reading edition
Defines curves in a mixed modular and multiplicative ambient space, their algebraic
points, special constraints and multiplicative relations, and states finiteness targets
for points satisfying two independent special conditions.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.M.ModularCurveUnlikelyIntersections
import P.AdditionalResults.M.ModularDefectAndFinitenessStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness

noncomputable section

open MvPolynomial

abbrev AlgPolyRing (n k : ℕ) : Type := MvPolynomial (Fin n ⊕ Fin k) ModularUnlikelyIntersections.AlgNumbers

def complexZeroLocus2 {n k : ℕ} (p : Ideal (AlgPolyRing n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∀ F ∈ p, MvPolynomial.aeval P F = 0}

def torusZeroLocus {n k : ℕ} (p : Ideal (AlgPolyRing n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ complexZeroLocus2 p ∧ ∀ j : Fin k, P (Sum.inr j) ≠ 0}

def algebraicPoints {n k : ℕ} (p : Ideal (AlgPolyRing n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∃ Q : Fin n ⊕ Fin k → ModularUnlikelyIntersections.AlgNumbers, (∀ F ∈ p, MvPolynomial.eval Q F = 0) ∧
    (∀ j : Fin k, Q (Sum.inr j) ≠ 0) ∧ P = fun v => algebraMap ModularUnlikelyIntersections.AlgNumbers ℂ (Q v)}

def modularCoords {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) : Fin n → ℂ := fun i => P (Sum.inl i)

def torusCharacter {n k : ℕ} (a : Fin k → ℤ) (P : Fin n ⊕ Fin k → ℂ) : ℂ :=
  ∏ j : Fin k, P (Sum.inr j) ^ (a j)

def isTorusCurveIdeal {n k : ℕ} (p : Ideal (AlgPolyRing n k)) : Prop :=
  p.IsPrime ∧ ringKrullDim (AlgPolyRing n k ⧸ p) = 1 ∧ ∀ j : Fin k, MvPolynomial.X (Sum.inr j) ∉ p

def isNonSpecialCurve {n k : ℕ} (p : Ideal (AlgPolyRing n k)) : Prop :=
  (∀ (i : Fin n) (c : ℂ), ModularUnlikelyIntersections.IsCM2 c → ∃ P ∈ algebraicPoints p, P (Sum.inl i) ≠ c) ∧
  (∀ (i i' : Fin n) (N : ℕ), i ≠ i' → ∃ P ∈ algebraicPoints p, ¬ ModularUnlikelyIntersections.IsModularRelated N (P (Sum.inl i)) (P (Sum.inl i'))) ∧
  ∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ algebraicPoints p, torusCharacter a P ≠ 1

def characterIsConstant {n k : ℕ} (p : Ideal (AlgPolyRing n k)) (a : Fin k → ℤ) : Prop :=
  ∃ c : ℂ, ∀ P ∈ algebraicPoints p, torusCharacter a P = c

def doubleModularPoints {n k : ℕ} (p : Ideal (AlgPolyRing n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ complexZeroLocus2 p ∧ ∃ i i' i₂ i₂' : Fin n, s(i, i') ≠ s(i₂, i₂') ∧
    ModularUnlikelyIntersections.IsSpecialCoordinatePair (modularCoords P) i i' ∧ ModularUnlikelyIntersections.IsSpecialCoordinatePair (modularCoords P) i₂ i₂'}

def mixedSpecialPoints {n k : ℕ} (p : Ideal (AlgPolyRing n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ torusZeroLocus p ∧ (∃ i i' : Fin n, ModularUnlikelyIntersections.IsSpecialCoordinatePair (modularCoords P) i i') ∧
    ∃ a : Fin k → ℤ, a ≠ 0 ∧ torusCharacter a P = 1}

def doubleMultiplicativePoints {n k : ℕ} (p : Ideal (AlgPolyRing n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ torusZeroLocus p ∧ ∃ a a' : Fin k → ℤ, LinearIndependent ℤ ![a, a'] ∧
    torusCharacter a P = 1 ∧ torusCharacter a' P = 1}

def ConditionalExceptionalSetFiniteness : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ (n k : ℕ) (p : Ideal (AlgPolyRing n k)), isTorusCurveIdeal p → isNonSpecialCurve p → (doubleModularPoints p).Finite

def ConditionalFinitenessPrinciple : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ (n k : ℕ) (p : Ideal (AlgPolyRing n k)), isTorusCurveIdeal p → isNonSpecialCurve p → (mixedSpecialPoints p).Finite

def FinitenessOfIndependentCharacters : Prop :=
  ∀ (n k : ℕ) (p : Ideal (AlgPolyRing n k)), isTorusCurveIdeal p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ algebraicPoints p, torusCharacter a P ≠ 1) →
    (∃ j₀ : Fin k, ∀ a : Fin k → ℤ, a ≠ 0 → a j₀ = 0 → ¬ characterIsConstant p a) → (doubleMultiplicativePoints p).Finite

def torusIntersectionFinite : Prop :=
  ∀ (n k : ℕ) (p : Ideal (AlgPolyRing n k)), isTorusCurveIdeal p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ algebraicPoints p, torusCharacter a P ≠ 1) → (doubleMultiplicativePoints p).Finite

def unlikelyIntersectionsFinite : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B →
    ∀ (n k : ℕ) (p : Ideal (AlgPolyRing n k)), isTorusCurveIdeal p → isNonSpecialCurve p → (doubleMultiplicativePoints p).Finite →
      (doubleModularPoints p ∪ mixedSpecialPoints p ∪ doubleMultiplicativePoints p).Finite

end

end ModularFiniteness
