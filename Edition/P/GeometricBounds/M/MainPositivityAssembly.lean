/- Reading edition
Combines box estimates with imported extension, counting and ordering inputs to derive the
independent differential extension, an L² extension estimate, ordered level families, and
finally the positivity statement.
-/

import P.GeometricBounds.C.CountingPrerequisitesAssembly
import P.GeometricBounds.A.AssemblyOfAuxiliaryParameterEstimates
import P.GeometricBounds.W.WeightedExtensionIngredientAssembly
import P.GeometricBounds.C.CountingIngredientsBundle
import P.GeometricBounds.O.OrderPackageAssembly
import P.GeometricBounds.A.AuxiliaryParameterIngredients

namespace ArithmeticCore.MilnorWood2

theorem additionLawsExistIff : BoxEstimates := ChartCover2.slope_one_ingredients.additionLawsExistIff hyperbolic_inputs_hold

theorem independent_differential_extension : L2ExtensionFromSlice := (TensorValuationExtension.slope_one_ingredients.independent_and_generic_extension additionLawsExistIff).1

theorem l2_extension_estimate : PointwiseL2Interpolation := (TensorValuationExtension.slope_one_ingredients.independent_and_generic_extension additionLawsExistIff).2

theorem closing_condition : GeometricInputs2 := Count2.slope_one_ingredients.top additionLawsExistIff independent_differential_extension l2_extension_estimate

theorem ordered_levels_exist : ExistsRecursiveGeneration := Order.lift_reduction_of_ingredients Order.slope_one_ingredients additionLawsExistIff

theorem positivity : EnergyCorrectionEffective := Normalization2.slope_one_ingredients.top additionLawsExistIff closing_condition independent_differential_extension l2_extension_estimate ordered_levels_exist

end ArithmeticCore.MilnorWood2
