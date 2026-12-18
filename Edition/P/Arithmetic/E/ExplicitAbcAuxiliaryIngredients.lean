/- Reading edition
Assemble the slope-two reduction from local arithmetic, the second Witt coordinate formulas, certificates
and power expansions. Use the local estimates for the height bound and then deduce the slope-two conclusion.
-/

import P.Arithmetic.E.ExplicitAbcAssembly
import P.NumberFields.C.ConstantTwoJetFromZeroDifferential
import P.NumberFields.I.IdealPowersAndVanishingDifferentials
import P.Arithmetic.S.SecondWittCoordinateFormulas
import P.Arithmetic.F.FiniteLogarithmHomogeneousPairs
import P.Arithmetic.H.HomogeneousSubstitutionsForCertificates
import P.Arithmetic.W.WeightedSpanPowerExpansion
import P.Arithmetic.W.WittSymbolWeightEstimates
import P.Arithmetic.W.WeightedBoundsForRelationAndLeadForms
import P.Arithmetic.D.DifferentRadicalProductNormBound
import P.Arithmetic.A.AdmissibleScaleCostConstruction
import P.Arithmetic.C.CongruencesAndInfinitePlaceApproximation
import P.Arithmetic.S.SixLocalOrdersAndTransferCost
import P.Arithmetic.I.InfinitePlaceFlatTupleConstruction
import P.Arithmetic.N.NumberFieldOrderAndHeightIdentities
import P.Arithmetic.E.ExplicitAbcHeightEstimateAssembly
import P.Arithmetic.E.ExplicitAbcSlopeTwoAssembly

namespace ArithmeticCore.Flat.ExplicitAbc
open ArithmeticCore.NumberFields

theorem slope_two_ingredients : SlopeTwoReductionSteps where
  two := constant_two_jet_of_zero_differential
  loc := local_power_criterion_of_different
  second := second_witt_coordinate_formulas
  cellsFromWires := homogeneous_pairs_of_witt_formulas
  step11 := invariant_forms_of_growth_and_divisibility
  mono := power_expansion_of_weighted_span
  step := symbol_bounds_implication
  forms2 := relation_lead_and_form_weight_bounds
  base := height_bound_of_squarefree_form
  choice := auxiliary_place_sum_bound
  hCongruences := bounded_congruences_of_approximation
  finite := finite_place_estimate_of_auxiliary_data
  infinite := infinite_place_estimate_of_auxiliary_data
  chart7 := number_field_order_height_formulas
  cover := height_estimate_of_local_bounds
  slope := slope_two_of_arithmetic_inputs

end ArithmeticCore.Flat.ExplicitAbc
