/- Reading edition
Combines the scheme inputs, the discrete valuation ring fact, the pullback model
description and chart reductions to establish the local multiplicity data statement.
-/

import P.SurfaceInequalities.I.IntegralModelAssembly
import P.SurfaceInequalities.C.ChartSystemsFromSingularModels
import P.SurfaceInequalities.W.WeightedDifferentialBasisConstruction
import P.SurfaceInequalities.A.AdaptedBasisMultiplicityInput
import P.SurfaceInequalities.L.LocalMultiplicityAssembly
import P.SurfaceInequalities.S.ScaledLevelEstimatesAssembly
import P.SurfaceInequalities.L.LocalMultiplicityDiscretization

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

theorem local_multiplicity_data_holds (k : SchemeInputs) (c : FunctionFieldInputs) : HodgeIndexProperty.LocalMultiplicityData :=
  local_multiplicity_data_of_inputs k dvr_finite_residue (transcendental_pluriform_reduction_proof k)
    (chart_system_from_singular_mass k dvr_finite_residue (model_conclusion_of_inputs k dvr_finite_residue (derivation_quotient_reduction_proof k) (smooth_prime_has_derivation_proof k) pullback_model_points (affine_chart_reduction_proof k)))
    (multiplicity_input_of_adapted_basis (weighted_basis_vanishing_proof (scaled_periods_of_completion_bounds dvr_finite_residue (extension_height_bound_proof k dvr_finite_residue)) adapted_basis_exists) (surjectivity_to_closed_reduction_proof dvr_finite_residue minimal_prime_valuation)
      (rounding_balance_identity k c).varietyBounds (adapted_integrality_reduction_proof dvr_finite_residue minimal_prime_valuation (frame_descent_reduction_proof k) valuation_extension_proof))

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
