/- Reading edition
Derives explicit section height bounds and their coefficient sharpness as the two
components of a combined chart closure result applied to effective height and pairing
inputs.
-/

import P.Curves.E.ExplicitCurveHeightCorollaries
import P.Curves.A.AssemblyOfCurveHeightProperties
import P.Curves.P.PluriformHeightBoundPredicate

namespace ArithmeticCore.SmoothCurveData

theorem importedMixedShimuraHeightsProof : EffectiveMixedShimuraModelForm := three_step_corollaries_of_uniform effective_height_results pair_dictionary

theorem explicit_section_height_bounds_holds : ExplicitSectionHeightBounds := (conclusion_of_auxiliary_bounds effective_height_results pair_dictionary curve_height_properties).1

theorem section_height_coefficient_sharp_holds : SectionHeightCoefficientSharpness := (conclusion_of_auxiliary_bounds effective_height_results pair_dictionary curve_height_properties).2

theorem first_component_holds : DifferenceHeightCoefficientsSharp := (sharp_bounds_and_prime_selection effective_height_results pair_dictionary).1

theorem curve_existence_of_inputs : PointedCurveExistence ∧ DegreeTwoPairsAndGoodOutside := pointed_curve_existence_and_bounds effective_height_results pair_dictionary

end ArithmeticCore.SmoothCurveData
