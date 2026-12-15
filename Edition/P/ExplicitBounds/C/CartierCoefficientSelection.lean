/- Reading edition
Defines the coefficients of a unique expansion in parameter powers with pth-power
coefficients and selects the final coefficient for the Cartier operator.
-/

import P.ExplicitBounds.S.SeparatingElementsAndDerivations

section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace ArithBounds.FunctionFields2

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
open Classical in
def pBasisCoeffs (x h : F) : Fin p → F :=
  if hu : ∃! c : Fin p → F, h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ) then hu.exists.choose else 0

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
def cartier (x h : F) : F := pBasisCoeffs p x h ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩

end ArithBounds.FunctionFields2
