/- Reading edition
P.M29362 · Which quadratic forms are compared, and with which constants?

The definitions are used by P.M88458, P.M97943, P.M18693 and P.M12575. Those modules prove that
two such forms can be compared after one of them is changed by a unit integer matrix.

For a real square matrix P write P[x] = xᵀ P x (quadForm2). A family of integer matrices A a, a
map adj on its indices and a natural number t are given. P is admissible (source lines 13–17) if
it is positive definite and
  P[m] ≥ 1                    for every nonzero integer vector m,
  (A a)ᵀ P = P A (adj a)      for every a, so A (adj a) is the adjoint of A a for P,
  P[A a x] ≤ t² P[x]          for every a and every real x.

HasShortBasis ρ P (line 19) asks for an integer matrix of nonzero determinant whose rows have
values P[x i] ≤ ρ. The rows are linearly independent. They need not span all integer vectors.

FormLeMul c P Q (line 11) says P[x] ≤ c Q[x] for every real x. It is an inequality in one
direction only.

shortVectorValueBound t = (t + 2)^(2t) is the value of the short vectors found in P.M88458, and
formComparisonBound t ρ is the constant c in P.M97943 for two forms with common short rows.
-/

import Mathlib

namespace IntegralMatrixReduction

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def quadForm2 (P : Matrix κ κ ℝ) (x : κ → ℝ) : ℝ := x ⬝ᵥ P *ᵥ x

def FormLeMul (c : ℝ) (P Q : Matrix κ κ ℝ) : Prop := ∀ x, quadForm2 P x ≤ c * quadForm2 Q x

structure AdmissibleForm (A : σ → Matrix κ κ ℤ) (adj : σ → σ) (t : ℕ) (P : Matrix κ κ ℝ) : Prop where
  posDef : P.PosDef
  separated : ∀ m : κ → ℤ, m ≠ 0 → 1 ≤ quadForm2 P ((↑) ∘ m)
  adjoint : ∀ a, ((A a).map (↑))ᵀ * P = P * (A (adj a)).map (↑)
  bounded : ∀ a x, quadForm2 P ((A a).map (↑) *ᵥ x) ≤ t ^ 2 * quadForm2 P x

def HasShortBasis (ρ : ℕ) (P : Matrix κ κ ℝ) : Prop := ∃ x : Matrix κ κ ℤ, x.det ≠ 0 ∧ ∀ i, quadForm2 P ((↑) ∘ x i) ≤ ρ

def shortVectorValueBound (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def formComparisonBound (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end IntegralMatrixReduction
