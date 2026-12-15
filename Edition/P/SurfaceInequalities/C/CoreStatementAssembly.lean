/- Reading edition
Combines branch data, obstruction reduction, bad locus bounds, finite place sums and core
bounds to conclude the core statement.
-/

import P.SurfaceInequalities.C.CoreBoundStatements

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

theorem core_of_reductions (h1 : SmallDataReduction) (h2 : DeterminantBoundReduction) (h3 : EvaluationDetVolumeBoundReduction) (h4 : PlaceCombinedReduction) (h5 : LayoutSizeReduction) (hFinal48 : CoreReduction)
    (c : ValuedFunctionFields.FunctionFieldInputs) (p : PlaceProperties) (m : PointPrerequisites) (k : FrameFacts) : Core :=
  hFinal48 p m k (h1 p) (h3 p k (h2 c k.eq)) (h4 p m k.delta_threshold_characterization_holds) (h5 p)

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
