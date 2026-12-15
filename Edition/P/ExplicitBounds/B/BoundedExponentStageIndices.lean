/- Reading edition
Defines stage indices with bounded integer exponents, a shift determined by the stage
type, a capped weight, and the corresponding family of data.
-/

import P.ExplicitBounds.N.NormalizedValuationStatements
import P.ExplicitBounds.W.WittVectorAuxiliaryPolynomialSetup

noncomputable section

namespace ArithBounds.ExponentStages

abbrev StageIndex (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def StageIndex.exponent4 (f : StageIndex B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def StageIndex.shift (f : StageIndex B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def StageIndex.stageWeight4 (l c W : ℕ) (f : StageIndex B s A) : ℕ :=
  if f.2.1 = 0 then (if f.exponent4 = 0 then 0 else min (l + c + ∑ i, (f.exponent4 i).natAbs) W)
  else W

abbrev StageData (γ Φ B : Type) (s A : ℕ) :=
  Construction6.AlgebraicTower γ (Fin s ⊕ StageIndex B s A × Bool) (Φ ⊕ Unit ⊕ Fin s)
    (Option (Fin s)) (StageIndex B s A)

end ArithBounds.ExponentStages

end
