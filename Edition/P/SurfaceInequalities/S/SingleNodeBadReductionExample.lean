/- Reading edition
States the existence of a rational curve of genus at least three admitting a model with
one nonsmooth point at a prime but no smooth model and bad reduction.
-/

import P.SurfaceInequalities.N.NodalModelsAndVolumeInequality

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open NumberField IsDedekindDomain

def ExistsOneNodeBadReductionCurve : Prop := ∃ (C : SmoothCurveData ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus2 ∧
  HasBoundedNodalModel C (l.valuation ℚ).valuationSubring 1 ∧ ¬HasBoundedNodalModel C (l.valuation ℚ).valuationSubring 0 ∧
    ¬C.HasGoodReduction2 (l.valuation ℚ).valuationSubring

end ArithmeticCore.BogomolovMiyaokaYauTheory
