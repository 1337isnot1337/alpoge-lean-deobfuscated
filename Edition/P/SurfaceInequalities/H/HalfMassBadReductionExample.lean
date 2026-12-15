/- Reading edition
States the existence of a rational curve of genus at least three with singular mass one
half at a prime, no smooth model there, and bad reduction.
-/

import P.SurfaceInequalities.L.LocalSpreadWeightVolumeBounds

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open NumberField IsDedekindDomain

def ExistsHalfMassBadReductionCurve : Prop := ∃ (C : SmoothCurveData ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus2 ∧
  HasModelWithSingularMass C (l.valuation ℚ).valuationSubring (1 / 2) ∧ ¬HasBoundedNodalModel C (l.valuation ℚ).valuationSubring 0 ∧
    ¬C.HasGoodReduction2 (l.valuation ℚ).valuationSubring

end ArithmeticCore.BogomolovMiyaokaYauTheory
