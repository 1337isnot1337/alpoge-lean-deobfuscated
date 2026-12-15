/- Reading edition
Assembles the auxiliary parameter estimates structure by supplying each component proof,
from the separability polynomial through the tower existence step.
-/

import P.GeometricBounds.U.UniversalOppositesStepProof
import P.GeometricBounds.F.FinitePointedQuotientProof
import P.GeometricBounds.E.ExceptionalFiberStepProof
import P.GeometricBounds.U.UniformFamilyStepProof
import P.GeometricBounds.S.SeparabilityViaUniversalResultant
import P.GeometricBounds.G.GenericPresentationStepProof
import P.GeometricBounds.I.IntegralShiftStepProof
import P.GeometricBounds.R.RescaledLimitStepProof
import P.GeometricBounds.S.ShiftedCoordinatesSeparatePoints
import P.GeometricBounds.S.SeparatingFiberStepViaTranscendence
import P.GeometricBounds.T.TowerStepProof
import P.GeometricBounds.C.CoordinateChangeTransportProof

namespace ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  certificate := separability_polynomial_exists
  modelData6 := quotient_rank_and_ramification
  coordinateData2 := uniform_family_step_holds
  relationData := separating_fiber_step_holds
  frameData6 := separating_parameters_of_field_inputs
  coordinateCompatibility := generic_presentation_step_holds
  relationTransport := exceptional_fiber_step_holds
  transport := scaling_compatibility_of_field_inputs
  central := universal_opposites_step_holds
  spanCompatibility := rescaled_limit_step_holds
  equationCompatibility := integral_shift_step_holds
  tower_existence := tower_step_holds

end ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
