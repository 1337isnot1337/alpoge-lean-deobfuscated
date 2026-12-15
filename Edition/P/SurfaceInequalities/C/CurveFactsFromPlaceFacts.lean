/- Reading edition
Combines splitting, nonsingular witness, substituted coordinate, spread place and lattice
bound lemmas to derive the bundled curve-level facts from the bundled facts about rational
places.
-/

import P.SurfaceInequalities.C.CurveFactsFromReductions
import P.SurfaceInequalities.F.FinitePlaceNormComparisons
import P.SurfaceInequalities.I.IndependentCoordinateCompletion
import P.SurfaceInequalities.L.LogMaxShiftBound
import P.SurfaceInequalities.N.NonarchimedeanMinorBounds
import P.SurfaceInequalities.G.GaloisStableSplitReduction
import P.SurfaceInequalities.I.IntegralLagrangeInterpolation
import P.SurfaceInequalities.N.NonsingularWitnessPolynomials

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

theorem curve_facts_of_place_facts : PlaceProperties → PointPrerequisites :=
  curve_facts_of_reductions split_reduction nonsingular_witness_finset coordinate_linear_independence_properties minor_bound_facts_holds unit_coordinate_bound_holds spread_place_bound_holds lattice_bound_holds

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
