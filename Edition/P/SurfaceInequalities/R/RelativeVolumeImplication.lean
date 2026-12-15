/- Reading edition
Defines the statement that rational places facts, standard inputs, weight normalization
and the core together turn relative auxiliary frame existence into the relative volume
bound.
-/

import P.SurfaceInequalities.T.TangentCoordinateStatements
import P.SurfaceInequalities.E.EvaluationDeterminantsAndRelativeVolume

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

def RelativeVolumeImplication : Prop := PlaceProperties → SmallCoverPolynomials → MainInputs2 → Core → RelativeAuxiliaryFrameExistence → RelativeVolumeBound

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
