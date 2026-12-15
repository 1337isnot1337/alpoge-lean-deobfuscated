/- Reading edition
Proves that after extending the base field and replacing the boundary, each order locus is
the inverse image of the original order locus.
-/

import Mathlib
import R.AdditionalResults.D.DerivativeIdealsUnderFieldExtension
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryStepFieldBaseChange
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

theorem order_locus_base_change_with_boundary (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.baseChange2 K f).scheme.IdealSheafData) (m : ℕ) :
    orderLocus ((T.baseChange2 K f).withBoundary E').ideal m =
      (fieldBaseChangeProjection T K f) ⁻¹' orderLocus T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : CharZero K := (RingHom.charZero_iff f.injective).mp hV.charZero
  have : AlgebraicGeometry.Smooth T.structureMap2 := hV.smooth
  exact order_locus_field_base_change T.structureMap2 (CommRingCat.ofHom f) T.ideal m

end SchemeGeometry
