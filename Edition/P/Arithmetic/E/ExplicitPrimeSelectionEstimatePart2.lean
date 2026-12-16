/- Reading edition
Applies the explicit arithmetic reduction to establish the prime selection estimate for
positive n bounded by b with the prescribed factor and exponent.
-/

import P.Auxiliary.C.ContinuousPlaceAndConeConstruction
import P.NumberFields.C.CountingUnramifiedWittLifts
import P.NumberFields.B.BoxEstimateAssemblyPart3
import P.NumberFields.A.AuxiliaryEstimateAssembly
import P.NumberFields.U.UniformEstimateFromAuxiliaryInput
import P.NumberFields.B.BoundedSlopeComponentAssembly
import P.NumberFields.L.LocalIdealGeneratorsAndMonomialOrder
import P.NumberFields.B.BoundedSlopeProofIngredients
import P.NumberFields.E.ExplicitAbcTowerBounds
import P.Arithmetic.P.ProjectiveHeightEstimateReductions

namespace ArithmeticCore.UniformExplicitBoundsForm
open AuxiliaryTheory ArithmeticCore.NumberFields

theorem explicit_prime_selection_bound_holds : explicitPrimeSelectionBound :=
  fun _ _ hn hb => ExplicitAbc.projective_estimate_of_slope (fun F _ _ T s m J hyp one hInput =>
  SlopeEstimates.Bounded2.main_of_inputs3 (exists_compatible_cone_input (G.conclusion_of_existence_witness.elim nonempty_arithmeticModel_of_imported))
      SlopeEstimates.Bounded2.bounded_slope_component
    BoxEstimates.combined_bound_of_box_estimate
    (witt_hom_counting_bounds witt_reduction_properties exists_witt_lift_of_unramified) number_field_house_bound bound_of_encoding_properties
        (frobenius_data_of_prime_power_lifts AuxiliaryEstimates.auxiliary_input_of_combined_estimate)
    SlopeEstimates.Bounded2.bounded_slope_input SlopeEstimates.Bounded2.frame_slope_reduction_steps F T s m J hyp one
        (by rwa [SlopeEstimates.Bounded2.numberFieldHeightThreshold, add_comm])) hn hb

end ArithmeticCore.UniformExplicitBoundsForm
