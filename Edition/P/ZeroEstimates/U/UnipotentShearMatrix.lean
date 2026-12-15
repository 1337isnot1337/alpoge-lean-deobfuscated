/- Reading edition
Defines the two by two rational unipotent matrix with off-diagonal entry the negative of
an integer parameter, representing the shear that shifts one coordinate by a multiple of
the other.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.Auxiliary.E.EvaluationDefectSumBound
import P.Auxiliary.O.OffsetEvaluationSlopeEstimates
import P.Auxiliary.S.SectionDegreeAndReductionEstimates
import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates

def shear6 (u : ℤ) : Matrix (Fin 2) (Fin 2) ℚ := !![1, -(u : ℚ); 0, 1]

end ZeroEstimates
