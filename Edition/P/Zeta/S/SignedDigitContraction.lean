/- Reading edition
Defines contraction of a point by a signed digit expansion, adding the scaled top and
negated components in succession.
-/

module

public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.GridApproximation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {K : Type} [Field K] (W : EquivariantModel K)

def addScaledSignedDigits (B : SignedDigitExpansion) (ϱ : ℝ≥0) (y : W.M.F) : W.M.F := (y ⊞₂ ϱ • B.top W) ⊞₂ ϱ • B.neg2 W

end ZetaTheory.GridApproximation
