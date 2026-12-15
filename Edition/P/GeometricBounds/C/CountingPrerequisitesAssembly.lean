/- Reading edition
Assembles the counting prerequisites record from previously established component results
such as the Green estimate, base consequence and its iterated version.
-/

import P.GeometricBounds.W.WeightedExtensionAndPositivityInputs
import P.Hyperbolicity.H.HermitianLeviFormCalculus
import P.Hyperbolicity.U.UnitDiscPolarIntegralFormulas
import P.Hyperbolicity.H.HolomorphicPointwiseAndCompactnessBounds
import P.Hyperbolicity.L.LeviConditionImplicationPart2
import P.Hyperbolicity.R.RotationInvariantMollifierConstruction
import P.Hyperbolicity.W.WeightedLeviIntegralEstimatePart2
import P.Hyperbolicity.W.WeakWeightedLeviEstimatesByMollification
import P.Hyperbolicity.W.WeakDbarSolutionsAreSmooth

namespace ArithmeticCore.MilnorWood2
open Hyperbolic2

theorem hyperbolic_inputs_hold : HyperbolicInputs where
  leviForm2 := levi_calculus_base
  green := disc_integral_formulas
  holomorphicDiscAlgebra := holomorphic_pointwise_input
  leviCondition := levi_condition_implication levi_calculus_base
  convolve := mollifier_existence_and_properties (levi_condition_implication levi_calculus_base)
  basic := weighted_levi_integral_estimate
  weak := weak_weighted_estimate_by_mollifying levi_calculus_base weighted_levi_integral_estimate
  main4 := weak_dbar_closed_regularity holomorphic_pointwise_input (mollifier_existence_and_properties (levi_condition_implication levi_calculus_base))

end ArithmeticCore.MilnorWood2
