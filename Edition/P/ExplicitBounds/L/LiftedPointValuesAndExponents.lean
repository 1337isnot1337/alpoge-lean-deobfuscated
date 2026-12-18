/- Reading edition
Defines liftedPointValues (ℤ) and liftedPointExponents (ℕ) from y, w, e, pl, ρ, with
j ≤ i copies on the middle branch and evaluationTuple at 0 for values on the third.
-/

import P.Arithmetic.S.ScaledCongruenceVanishingCriteria
import P.ExplicitBounds.P.PrimeDefectBoundStatements

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.PointLifting
open AuxiliaryTheory ArithmeticCore ArithmeticCore.E MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}

open Classical in
def liftedPointValues (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (pl : ℕ → φ → ι) : PrimeDefectBounds.EvaluationPointIndex ι s (PrimeDefectBounds.tupleGridBound ι n s k) →
        PrimeDefectBounds.DefectCoordSlot ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l =>
    PrimeDefectBounds.evaluationTuple (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

open Classical in
def liftedPointExponents (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) :
    PrimeDefectBounds.EvaluationPointIndex ι s (PrimeDefectBounds.tupleGridBound ι n s k) → PrimeDefectBounds.DefectCoordSlot ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0

end

end ArithBounds.PointLifting
