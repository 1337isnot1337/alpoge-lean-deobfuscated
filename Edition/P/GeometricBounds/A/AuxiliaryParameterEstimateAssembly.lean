/- Reading edition
Collects the established point evaluation, lifting, basis change, equation and height
reduction results into a single structure of auxiliary estimates.
-/

import P.GeometricBounds.M.MarkedSectionScalingAndValuationDescent
import P.GeometricBounds.I.InjectivityConditionBounds
import P.GeometricBounds.I.IntegralMarkedSectionsAfterScaling
import P.GeometricBounds.M.MarkedPresentationEquationBounds
import P.GeometricBounds.S.SystemConditionFromGoodMarkedModels
import P.GeometricBounds.W.WeightedFormsFromAnalyticModelEstimates
import P.GeometricBounds.M.MarkedHeightFromLocalDiskBounds
import P.GeometricBounds.I.IntegralRootLiftingByPoleEvaluation
import P.GeometricBounds.U.UniformMarkedHeightGrowthBounds
import P.GeometricBounds.M.MarkedSystemBoxAndValuationEstimates
import P.GeometricBounds.P.PointRecurrenceAndBasisDetermination
import P.GeometricBounds.M.MarkedBasisChangesAndSectionTransport
import P.GeometricBounds.M.MarkedModelsFromAlgebraCharacters
import P.GeometricBounds.P.PointEvaluationAndAlgebraCharacters
import P.GeometricBounds.B.BoundedEquationsForMarkedForms
import P.GeometricBounds.M.MarkedSectionFinitenessAndDescent
import P.GeometricBounds.H.HeightTransferByLaurentNormalization
import P.GeometricBounds.B.BoundedMarkedSystemPresentation
import P.GeometricBounds.U.UnmarkedHeightFromEmptyMarking
import P.GeometricBounds.B.BoundedPointEquationsByRecursion

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2

theorem marked_height_reduction_steps : MarkedHeightReductionSteps where
  pointEval2 := point_evaluation_properties2
  hInitial13 := integral_root_lifting
  linear := uniform_bound_theorem
  hStructure4 := marked_basis_change_properties
  hStructureAux3 := integral_section_after_scaling
  derived := marked_section_and_scaling_properties
  hLinearAux7 := bounded_point_equations
  transfer := height_transfer_of_arithmetic_inputs
  hLinearConsequence := bounded_marked_form_equations
  hCellAux := injectivity_bound_holds
  hTransferAux3 := marked_presentation_bound_holds
  Lemmas2 := bounded_marked_system_presentation
  table := marked_presentation_properties
  hTableBound := marked_system_box_estimates
  hTableAux := system_condition_of_good_models
  hStructureBound := marked_model_from_algebra_characters
  hDerivedBound4 := marked_height_from_system_heights
  hTableEstimate := weighted_form_from_model_estimates
  hBaseResult := uniform_marked_height_assembly
  hIndependentResult := unmarked_height_from_marked_height

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
