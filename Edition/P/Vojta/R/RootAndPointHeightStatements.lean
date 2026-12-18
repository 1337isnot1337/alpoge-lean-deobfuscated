/- Reading edition
Defines propositions asserting that a root has height at most its polynomial coefficient
height plus the field degree times log 2, and that a normalized point has height at most the sum of
coordinate heights.
-/

import P.AdditionalResults.L.LogarithmicPairCoordinates

section

namespace ArithmeticCore.V.Bounded2

open StatementData NumberField Height MvPolynomial Module

def RootHeightStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (α : F), p ≠ 0 → p.eval α = 0 →
    logHeight₁ α ≤ logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) + finrank ℚ F * Real.log 2

def NormalizedPointStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    logHeight y ≤ ∑ i, logHeight₁ (y i)

end ArithmeticCore.V.Bounded2
