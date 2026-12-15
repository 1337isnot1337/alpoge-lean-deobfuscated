/- Reading edition
Defines Boolean indicators for when a sheared upper coordinate leaves its range and when a
lower coordinate addition carries past Q, together with the correction box comparing
shears of sums and lifts.
-/

module
public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.C.CellStableGradedFamily

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearCarry

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

variable {Pl Rest σ : Type} (e : PairDecomposition Pl Rest σ) {N Q : σ → ℕ}

def shearWraps (u : ℤ) (z : Box N) (π : Pl) : Bool :=
  decide (((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) < 0 ∨
    (N (e.up π) : ℤ) ≤ ((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ))

def lowerCarries (b : Box Q) (z : Box N) (π : Pl) : Bool :=
  decide (Q (e.lo π) ≤ (b (e.lo π)).val + (z (e.lo π)).val)

def shearOffset (u : ℤ) (b : Box Q) (z : Box N) : Box Q :=
  fun α => e.shearMatrix u (liftAdd b z) α - (((e.shearMatrix u z α).val : ℕ) : ZMod (Q α))

end ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearCarry
