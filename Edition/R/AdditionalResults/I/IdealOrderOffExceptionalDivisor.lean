/- Reading edition
Shows that pulling back an ideal along a blowup preserves its order at every point outside
the exceptional divisor.
-/

import Mathlib
import R.AdditionalResults.B.BlowupIsomorphismOffCenter
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.B.BlowupHypothesisResultsAssembly
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.B.BlowupOrderLocusContainment
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

theorem orderAt_comap_off_exceptional
    (T : ResolutionProblem.{u}) (_hT : T.Valid3) (Z : T.scheme.IdealSheafData)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : isBlowup π Z)
    (x' : X') (hx' : x' ∉ (exceptionalIdeal π Z).support)
    (A : T.scheme.IdealSheafData) :
    orderAt (A.comap π) x' = orderAt A (π.base x') := by
  have hx : π.base x' ∉ Z.support := by
    intro hc
    apply hx'
    rw [exceptional_ideal_eq_comap]
    exact Scheme.IdealSheafData.mem_support_comap_iff.mpr hc
  have : IsIso (π.stalkMap x') := stalkMap_iso_off_center π Z hπ x' hx
  exact orderAt_comap_of_stalk_iso π A x'

end SchemeGeometry
