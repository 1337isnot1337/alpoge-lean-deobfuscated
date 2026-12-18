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

theorem additionLawsExistIff : BoxEstimates := ChartCover2.analytic_chart_steps.additionLawsExistIff hyperbolic_inputs_hold

theorem independent_differential_extension : L2ExtensionFromSlice := (TensorValuationExtension.weighted_l2_extension_steps.independent_and_generic_extension additionLawsExistIff).1

theorem l2_extension_estimate : PointwiseL2Interpolation := (TensorValuationExtension.weighted_l2_extension_steps.independent_and_generic_extension additionLawsExistIff).2

theorem closing_condition : GeometricInputs2 := Count2.section_counting_steps.top additionLawsExistIff independent_differential_extension l2_extension_estimate

theorem ordered_levels_exist : ExistsRecursiveGeneration := Order.lift_reduction_of_ingredients Order.word_order_and_analytic_steps additionLawsExistIff

theorem positivity : EnergyCorrectionEffective := Normalization2.volume_estimate_steps.top additionLawsExistIff closing_condition independent_differential_extension l2_extension_estimate ordered_levels_exist

end ArithmeticCore.MilnorWood2
