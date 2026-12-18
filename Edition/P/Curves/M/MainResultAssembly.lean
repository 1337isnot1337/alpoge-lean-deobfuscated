/- Reading edition
Assembles the main consequences from collected ingredients, including the conclusion from
uniform bounds, the higher genus input, and a genus zero family covering rational
parameters avoiding 0 and 1.
-/

import P.Curves.W.WeightedCopyIngredientAssembly
import P.Curves.S.SplittingAndGenusHeightReductions
import P.Curves.U.UnitScalingCoverOfFamily
import P.Curves.T.TranscendenceBasisContainingElement
import P.Curves.F.FiniteFibresAtTranscendentalCoordinates
import P.Curves.C.CurveIsomorphismsFromFunctionFields
import P.Curves.R.RefinedAtlasExistence
import P.Curves.U.UniformBoundViaUltraproduct
import P.Curves.C.ChartConstantsOverCover
import P.Curves.P.PointedFamilyLocalEquationUnits
import P.Curves.L.LocalEquationsAndUnramifiedQuotients
import P.Curves.S.SurjectiveFieldMapEpimorphism
import P.Curves.V.ValuationRingsFromCommonResidues
import P.Curves.R.RealizingValuationsOnCurveFibres
import P.Curves.P.PointCentreInChart
import P.Curves.T.TrivialValuationFromTranscendentalResidue
import P.Curves.F.FiniteGeneratorPointSeparation
import P.Curves.P.PointLiftCompatibility
import P.Curves.U.UltraproductTransferAssembly
import P.Curves.P.PointValuesOnNoetherianFamilies
import P.Curves.P.PlaceLogQuotientEstimates
import P.Curves.P.PointValuesOfPositivePowers
import P.Curves.V.ValuationAndGeneratorBaseChange
import P.Curves.P.PointValueUniquenessAndRescaling
import P.Curves.M.MarkedModelsFromPlanePointHeights
import P.Curves.P.PointHeightFromSystemBounds
import P.Curves.U.UniformHeightBoundsForPointValues
import P.Curves.T.ThreePointLineFamilyConstruction
import P.Curves.M.MarkedPlaneModelBoundAssembly
import P.Curves.L.LogarithmicDifferentialHeightReduction
import P.Curves.C.ComplexDiskIntegralEstimates
import P.Curves.L.LocalUnitCoverAssembly
import P.Curves.W.WeightedBoundByContradiction
import P.Curves.E.ExtendingValuationsAndFieldGenerators
import P.Curves.D.DerivationsOnUnramifiedLocalQuotients
import P.Curves.C.ClearingDenominatorsOnAffineOpens

namespace ArithmeticCore.SmoothCurveData
namespace MainAssembly

theorem ultraproduct_height_inputs : UltraproductHeightInputs where
  baseInput2 := family_point_values_of_counting
  supportInput := points_separated_by_finite_generators
  frameInput2 := point_lift_compatibility
  reductions := surjective_field_map_epi
  valuationInput3 := point_centre_mem_chart
  periodInput := ultraproduct_transfer_assembly
  coordinateInput := base_change_valuation_and_generators
  localInput2 := trivial_valuation_of_transcendental_residue
  growthInput := valuation_ring_comparison
  boundInput2 := curve_iso_of_function_field_equiv
  degreeInput := curve_fibre_of_valuation_data
  restrictionInput2 := exists_transcendence_basis_containing
  uniformityInput := finite_fibre_embedding_reduction
  actionData := weighted_bound_contradiction
  actionMap := valuation_extension_reduction
  actionOrbit := uniform_bound_via_ultraproduct
  orbitDimension := chart_constants_over_cover
  infinitesimalAction := point_height_from_system_bounds
  infinitesimalActionMinor := derivation_nonvanishing
  minorData := pointed_family_equation_compatibility
  minorRank := unramified_local_equations
  rankCondition := local_unit_cover_holds
  tangentData := clear_denominators_by_power
  tangentMap := unit_scaling_cover
  tangentRank := complex_integral_bounds_of_counting
  orbitMap := almost_all_places_trivial
  orbitClosure := log_differential_height_reduction
  stabilizerData := point_value_rescaling_of_counting
  stabilizerRank := positive_power_value_reduction
  dimensionBound := refined_atlas_exists
  actionBound := assemble_uniform_point_height_bounds
  actionConclusion := combine_marked_model_height_bounds

end MainAssembly

theorem conclusion_of_uniform_bounds : LogHeightOfCanonicalAndModels := MainAssembly.ultraproduct_height_inputs.top (MainAssembly.copy_family_assembly WeightedCopyFamily.weighted_copy_steps weighted_copy_family_properties)

theorem higher_genus_input : MarkedModelsOfPlanePointHeight := MainAssembly.marked_models_of_plane_point_height weighted_copy_family_properties WeightedCopyFamily.weighted_copy_steps

theorem genus_zero_family_exists : ThreePointLineFamilyExists := MainAssembly.three_point_line_family_exists weighted_copy_family_properties WeightedCopyFamily.weighted_copy_steps

end ArithmeticCore.SmoothCurveData
