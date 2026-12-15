/- Reading edition
Combines two degree-difference estimates with discriminant and local bounds to derive
curve inequalities, finite covering families and examples over the rationals.
-/

import P.SurfaceInequalities.B.BmyMainTheoremAssembly
import P.SurfaceInequalities.B.BmyAuxiliaryAssembly
import P.SurfaceInequalities.A.ActiveKeysMainAssembly

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Inputs

theorem paired_degree_difference_bounds : VolumeUpperBound ∧ SlopeInequality :=
  slopeInequality_of_inputs scheme_inputs_hold change hLocalNames (EquivariantFiltrationPair.dualising_smoothness_reduction_holds final_consequence.2.2.1 final_consequence.2.2.2.1 final_consequence.2.2.2.2)

theorem model_integral_pos : VolumeUpperBound := paired_degree_difference_bounds.1

theorem degree_one_vs_difference_bound : SlopeInequality := paired_degree_difference_bounds.2

theorem szpiro_of_model_integral_bound : ExplicitDegreeBound := ActiveKeysBounded.szpiro_of_model_integral_bound model_integral_pos degree_difference_bound

theorem weighted_local_curve_bound : RefinedSzpiroBound := ActiveKeysBounded.weighted_local_curve_bound model_integral_pos degree_difference_discriminant_bound reduction_index_support_vanishing

theorem degree_one_global_bound : DegreeOneConductorBound := ActiveKeysBounded.degree_one_global_bound degree_one_vs_difference_bound degree_difference_bound

theorem degree_one_weighted_local_bound : RefinedDegreeOneBound := ActiveKeysBounded.degree_one_weighted_local_bound degree_one_vs_difference_bound degree_difference_discriminant_bound reduction_index_support_vanishing

theorem finite_family_of_local_margin : FinitenessOfLocallyBoundedCurves := ActiveKeysBounded.finite_family_of_local_margin weighted_local_curve_bound reduction_index_support_vanishing SmoothCurveData.shafarevich_companion_bound_holds

theorem finite_family_of_scaled_local_bounds : FinitenessOfScaledMultiplicityCurves := ActiveKeysBounded.finite_family_of_scaled_local_bounds finite_family_of_local_margin

theorem exists_rational_curve_local_two : ExistsGenusThreeMassTwo :=
  ActiveKeysBounded.exists_rational_curve_local_two TangentFrame.place_properties final_consequence.1 final_consequence.2.1 final_consequence.2.2.1 final_consequence.2.2.2.1 final_consequence.2.2.2.2

theorem exists_rational_curve_scaled_local : ExistsCurvesForEachMultiplicity :=
  ActiveKeysBounded.exists_rational_curve_scaled_local (second_effective_companion scheme_inputs_hold change) point_bound_inputs.compat11 final_consequence.1 final_consequence.2.1 final_consequence.2.2.1 final_consequence.2.2.2.1 final_consequence.2.2.2.2

end ArithmeticCore.BogomolovMiyaokaYauTheory
