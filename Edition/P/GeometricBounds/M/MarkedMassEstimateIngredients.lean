/- Reading edition
Collects the determinant, local growth, cusp budget, weighted effectivity and constancy
results into the auxiliary package for marked mass estimates.
-/

import P.GeometricBounds.L.LocalGrowthFromAnalyticVanishingOrder
import P.GeometricBounds.W.WeightedLogMassEffectivityFromCusps
import P.GeometricBounds.C.ConstancyFromWeightedCuspBounds
import P.GeometricBounds.C.CuspBudgetFromLocalGramEstimates
import P.GeometricBounds.D.DeterminantScaledMarkedPointBounds
import P.GeometricBounds.M.MarkedMassEffectivityAndRigidityAssembly

namespace ArithmeticCore.MilnorWood2.StepBounds.Size2

theorem marked_mass_reduction_steps : MarkedMassReductionSteps where
  base21 := det_scaled_point_bound_of_inputs
  transition4 := size_bound_of_equivariant_changes
  lowerBound9 := size_estimate_of_etale
  hundred_le_lam := weighted_effectivity_of_cusp_budgets
  constant := coefficient_constancy_of_cusp_budget
  genus_bound_theorem := assemble_marked_mass_and_rigidity

end ArithmeticCore.MilnorWood2.StepBounds.Size2
