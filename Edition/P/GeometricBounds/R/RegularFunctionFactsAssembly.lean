/- Reading edition
Combines finite cover sheet properties, algebraic closure facts for regular functions, and
the regular-tuple discriminant lower bound to assemble the full bundled package of regular
function facts.
-/

import P.GeometricBounds.R.RegularReciprocalsAndWeights
import P.GeometricBounds.L.LogarithmicGrowthOfBoundaryWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

open LogGrowth in
theorem regular_function_facts_assembly : RegularFactsFromFamilyLowerBound := by
  intro sh hStructure fl n X _ U hU
  obtain ⟨hQ, hMulEq, hEqCond, hchar⟩ := hStructure n X U hU
  exact ⟨hQ, hMulEq, hEqCond, hchar, fun f hf h => regular_inv_of_ne_zero fl hU hf h, regular_weight_zero, regular_weight_alpha,
    fun B B' => regular_weight_add, fun φ hφ => ⟨continuous_on_of_nonvanishing_near_cusp sh hU hφ, le_alpha_minus_log_discriminant fl hU hφ⟩⟩

end ArithmeticCore.MilnorWood2.ChartCover2
