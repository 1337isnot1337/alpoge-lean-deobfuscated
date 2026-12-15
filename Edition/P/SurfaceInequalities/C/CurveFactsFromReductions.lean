/- Reading edition
Combines splitting, residue degree, spread place bound and further reductions with the
rational place facts to derive the bundled curve-level facts.
-/

import P.SurfaceInequalities.P.PointCoordinatePrerequisites

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

theorem curve_facts_of_reductions (h1 : SplitStatement) (h4 : ResidueDegreesOfPrerequisites) (h5 : CoordinateSelection) (h7 : PoleOrderBound) (hUnitCoord : UnitCoordinateReduction) (hSpreadBound : SpreadPlaceBound)
    (hCombine16 : CoordinateHeightReduction3) (p : PlaceProperties) : PointPrerequisites :=
  ⟨h1 p, h4, h5, h7, hUnitCoord p, hSpreadBound p (h1 p), hCombine16 p (hUnitCoord p) (hSpreadBound p (h1 p))⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
