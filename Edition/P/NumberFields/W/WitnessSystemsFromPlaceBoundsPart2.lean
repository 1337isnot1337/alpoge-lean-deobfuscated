/- Reading edition
Combines fractional ideal place bounds and bounded integral remainders with shear and
graph estimates to establish existence of witness systems.
-/

import P.NumberFields.W.WitnessSystemsFromIntegralGraphDataPart2
import P.NumberFields.N.NumberFieldApproximationConstantBoundsPart3
import P.NumberFields.N.NormalizedLogNormIdentitiesPart3
import P.NumberFields.S.ShearThresholdFromFieldConstantsPart2
import P.NumberFields.B.BalancedIntegralRepresentativesPart3
import P.NumberFields.P.PowerScalingFromPlaceBoundsPart2
import P.NumberFields.B.BoundedIntegralPowerDecompositionPart3
import P.NumberFields.B.BoundedProductFromIntegralRemainderPart2
import P.NumberFields.S.SmallLinearCombinationsFromIdealBoundsPart3
import P.NumberFields.B.BoundedShearedIntegralPairPart2
import P.NumberFields.I.IntegralGraphDataConstructionPart3
import P.NumberFields.I.IntegralGraphHeightBoundsPart2
import P.Arithmetic.P.ProjectiveHeightFromNormFormulaPart2
import P.Arithmetic.B.BoundedShearSelectionPart2
import P.Arithmetic.B.BinaryFormShearIdentitiesPart2
import P.Arithmetic.S.ShearedFormCoefficientHouseBoundPart2
import P.Arithmetic.H.HomogeneousEvaluationHouseBoundPart2
import P.Arithmetic.B.BinaryFormEvaluationRadicalBoundPart2
import P.Arithmetic.P.ProjectiveValuationLossInvariancePart2
import P.Arithmetic.S.ShearValuationLossInvariancePart2
import P.Arithmetic.H.HeightFromNormAndFinitePlacesPart2
import P.Arithmetic.I.IdealMultiplicityClassDecompositionPart2

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open ArithmeticCore.NumberFields

theorem graph_data_of_place_and_remainder (hPlaceBounds : fractionalIdealPlaceBounds) (hSR : boundedIntegralRemainder) : WitnessSystemExistence :=
  graph_data_of_integral_components (shear_threshold_of_constant_bounds number_field_constant_bounds)
    (integral_graph_data_of_components number_field_constant_bounds log_norm_properties
      (bounded_sheared_pair_of_components (balanced_pair_of_place_bounds hPlaceBounds (ArithmeticCore.Gadget.projective_height_of_quotient_formula ArithmeticCore.F.height_norm_formula) number_field_constant_bounds) number_field_constant_bounds
        ArithmeticCore.Gadget.exists_bounded_good_shear ArithmeticCore.Gadget.shear_identities ArithmeticCore.Gadget.shear_coeff_log_house_bound
        ArithmeticCore.Gadget.homogeneous_eval_log_house_bound ArithmeticCore.Gadget.eval_radical_le_loss_add_log_norm ArithmeticCore.Gadget.loss_eq_of_cross_mul_eq
        (ArithmeticCore.Gadget.loss_shear_of_shear_identities ArithmeticCore.Gadget.shear_identities))
      (power_scaling_of_place_bounds hPlaceBounds number_field_constant_bounds log_norm_properties) (bounded_power_decomposition_of_bounds hPlaceBounds ArithmeticCore.F.power_factorization_log_bound number_field_constant_bounds log_norm_properties)
      (product_relation_of_remainder hSR number_field_constant_bounds) (bounded_linear_combination_of_bounds hPlaceBounds hSR number_field_constant_bounds))
    (graph_bounds_of_integral_data number_field_constant_bounds log_norm_properties)

end ArithmeticCore.NumberFields.CoordDual.Data2
