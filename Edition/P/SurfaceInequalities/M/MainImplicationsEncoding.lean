/- Reading edition
Combines the frame reduction, rectangle, relative and rational place bound statements with
standard inputs to deduce both fixed field preperiodicity and the relative volume bound
from their hypotheses.
-/

import P.SurfaceInequalities.R.RelativeVolumeImplication

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

theorem preperiodic_and_relative_volume_of_inputs (h1 : TangentFrameFieldReduction) (h2 : SplitRectangleBound) (h3 : SmallCoverReduction) (h4 : FixedFieldPreperiodicBoundReduction) (h5 : RelativeVolumeImplication) (p : PlaceProperties)
    (m : PointPrerequisites) (f : MainInputs2) (c : Core) (d : ChartDerivationReduction) :
    (UniformAuxiliaryEstimates → UniformPlaneHeightEstimate) ∧ (RelativeAuxiliaryFrameExistence → RelativeVolumeBound) :=
  have hGrowth := h3 (h2 p m.split (h1 d)) m.vanishing_of_vanishing_on_generators m.coords
  ⟨h4 p hGrowth f c, h5 p hGrowth f c⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
