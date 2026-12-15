/- Reading edition
Defines finitely supported rational combinations of matrices selected by determinant and
three residue classes, together with exponential weights and an initial singular matrix
sum.
-/

module
public import P.Consequences.M.MatrixFourierTransformsAndFrickeSums

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def diagonalWithDet (t : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![t, 0; 0, 1]

def optDegree (i : ℕ) : ℕ := i / 3 + 1

def SlotMatrixCondition (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  X.det = (optDegree i : ZMod p) ∧
    (i % 3 = 0 ∧ X ≠ 0 ∧ traceAdjugatePairing X ψ = 0 ∨ i % 3 = 1 ∧ X ≠ 0 ∧ (∃ k : ZMod p, X = k • ψ) ∨
      i % 3 = 2 ∧ X = 0)

open Classical in
noncomputable def optMatrixSum (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (SlotMatrixCondition ψ i), Finsupp.single (optDegree i, X) 1

noncomputable def optExponentialWeight (p : ℕ) (i : ℕ) : ℝ :=
  (if i % 3 = 1 then 0 else exp (-2 * π * optDegree i / √p)) +
    (if i % 3 = 0 then 0 else exp (-2 * π * optDegree i / (p * √p)))

open Classical in
noncomputable def optInitialSum (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.det = 0 ∧ traceAdjugatePairing X ψ = 0),
      Finsupp.single (0, X) 1 + Finsupp.single (0, 0) 1

noncomputable def primePowerPart (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w' : ℕ → ℚ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  optInitialSum ψ + ∑ i ∈ Finset.range n, w' i • optMatrixSum ψ i

end ArithmeticResults
