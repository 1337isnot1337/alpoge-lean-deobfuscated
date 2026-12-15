/- Reading edition
Applies an explicit prime selection result to establish the prescribed quantitative bound
for nonzero Witt vanishing.
-/

import P.Auxiliary.P.PlaceConstructionAndConeInput
import P.Arithmetic.G.GaussianModelAndFrameSpreadReductionPart2
import P.NumberFields.W.WittReductionKernelAndUniquenessPart3
import P.NumberFields.W.WittLiftOfUnramifiedResidueMapPart3
import P.NumberFields.W.WittHomomorphismCountsFromLiftingPart3
import P.NumberFields.C.CompatibleFrobeniusConeReductionsPart3
import P.NumberFields.B.BoxEstimateAssemblyPart4
import P.NumberFields.C.CoreAuxiliaryEstimatesAndCombinationsPart3
import P.NumberFields.F.FrobeniusEstimatesFromCombinationSystemsPart3
import P.NumberFields.I.IntegralBasisHouseBounds
import P.NumberFields.A.AllDegreesFinalAssemblyPart3
import P.NumberFields.W.WeightedPresentationFromExtendedInputs
import P.NumberFields.B.BoundedSlopeAndAuxiliaryEstimateAssemblyPart3
import P.NumberFields.E.ExplicitAbcFromCubicRadicalBoundsPart2
import P.Arithmetic.P.ProjectiveHeightEstimateAssemblyPart2

namespace ArithmeticCore.UniformExplicitBoundsForm
open AuxiliaryTheory ArithmeticCore.NumberFields

theorem explicit_prime_selection_bound_holds : explicitPrimeSelectionBound := fun _ _ hn hb => ExplicitAbc.projective_estimate_of_slope (fun F _ _ T s m J hyp one hAux =>
  SlopeEstimates.Bounded2.almost_superadditive_of_inputs (exists_compatible_cone_input (G.bounded_plane_model_exists2.elim cone_input_of_imported_model)) SlopeEstimates.Bounded2.bounded_slope_component
    BoxEstimates.combined_bound_of_box_estimate
    (witt_hom_counting_bounds witt_reduction_properties exists_witt_lift_of_unramified) number_field_house_bound bound_of_encoding_properties (combination_to_frobenius_reduction AuxiliaryEstimates.combination_system_existence)
    SlopeEstimates.Bounded2.reductionAxioms_holds SlopeEstimates.Bounded2.slope_one_ingredients F T s m J hyp one (by rwa [SlopeEstimates.Bounded2.numberFieldHeightThreshold, add_comm])) hn hb

end ArithmeticCore.UniformExplicitBoundsForm
