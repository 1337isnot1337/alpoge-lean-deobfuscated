/- Reading edition
States that rational places facts, standard inputs, weight normalization, core and chart
reduction together imply fixed field preperiodicity and the relative volume bound
implications.
-/

import P.SurfaceInequalities.M.MainImplicationsEncoding
import P.SurfaceInequalities.G.GeneratorPencilAndFieldFrames
import P.SurfaceInequalities.R.RectangleRepresentationTransfer
import P.SurfaceInequalities.R.RationalPlaceBoundAssembly
import P.SurfaceInequalities.S.SmallCoverPolynomialInduction
import P.SurfaceInequalities.R.RelativeVolumeBoundAssembly

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

theorem preperiodic_and_relative_volume_of_core : PlaceProperties → PointPrerequisites → MainInputs2 → Core → ChartDerivationReduction → (UniformAuxiliaryEstimates → UniformPlaneHeightEstimate) ∧ (RelativeAuxiliaryFrameExistence → RelativeVolumeBound) :=
  preperiodic_and_relative_volume_of_inputs tangent_frame_field_reduction_proof split_rectangle_bound_holds small_cover_polynomials_hold rational_place_bound_holds relative_volume_bound_holds

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
