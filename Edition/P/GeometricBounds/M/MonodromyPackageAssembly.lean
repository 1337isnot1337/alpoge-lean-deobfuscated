/- Reading edition
Collects the monodromy component theorems into an ingredient structure and combines it
with the order package to construct the main monodromy bundle.
-/

import P.GeometricBounds.O.OrderPackageAssembly
import P.GeometricBounds.A.ActionAndCocycleHomomorphisms
import P.GeometricBounds.A.AffineCompatibleAutomorphisms
import P.GeometricBounds.R.ReducedWordRetractionBasics
import P.GeometricBounds.A.AdjacentTwistWeightCoboundary
import P.GeometricBounds.P.PermutationLiftCompatibilityBySwaps
import P.GeometricBounds.S.SortedWalkCocycleLeast
import P.GeometricBounds.C.CoxeterPowerCocycleSigns
import P.GeometricBounds.C.CocycleTransitivityLemmas
import P.GeometricBounds.C.CoxeterRetractionWeightCounting
import P.GeometricBounds.O.OrbitCountAndClosureCriterion
import P.GeometricBounds.T.TwistActionInvariance
import P.GeometricBounds.C.ColorCycleExponentSums
import P.GeometricBounds.A.AdaptedElementsAtNonclosedVertices
import P.GeometricBounds.C.ColorTwistRetractionCocycle
import P.GeometricBounds.C.ClosureFromMonotoneColorTwists
import P.GeometricBounds.I.InvariantKernelOnAdaptedRetractions
import P.GeometricBounds.R.ResidualFinitenessViaCocycles
import P.GeometricBounds.M.MonodromyGroupFromInvariantKernel

namespace ArithmeticCore.MilnorWood2.Monodromy

theorem monodromy_reduction_steps : MonodromyReductionSteps where
  hNormal2 := action_cocycle_of_normal_form
  hNormalConsequence := affineCompatible_groupoid
  hBranch3 := exists_edge_indicator_weight
  hBranchStep := twist_weight_coboundary
  leastInput := lift_compatibility_of_adjacent_swaps
  least := coxeter_cocycle_least
  chain := orbit_weight_dichotomy
  hChain8 := cocycle_adapted_translation
  leastData := coxeter_weight_formula
  boundaryData := closed_iff_orbitCount_eq
  chainData := twist_action_invariance
  fix := colored_coxeter_classification
  chainSpec := exists_adapted_of_chain_not_closed
  hBranchChain2 := twist_retract_cocycle
  twist := monotone_coloring_periodicity
  derivedChain := invariant_kernel_of_chain
  hNormalStep := residually_finite_compat_subgroup
  combinedChain := group_data_of_kernel_and_residual

theorem monodromy_package_assembled : MonodromyConclusions := assemble_monodromy_conclusions Order.word_order_and_analytic_steps monodromy_reduction_steps

end ArithmeticCore.MilnorWood2.Monodromy
