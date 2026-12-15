/- Reading edition
Combines word action laws, reduced word properties and auxiliary estimates to establish
the monodromy conclusions for labeled edges.
-/

import P.GeometricBounds.O.OrderPackageAssembly
import P.GeometricBounds.A.ActionAndCocycleHomomorphisms
import P.GeometricBounds.A.AffineCompatibleAutomorphisms
import P.GeometricBounds.R.ReducedWordRetractionBasics
import P.GeometricBounds.A.AdjacentTwistWeightCoboundary
import P.GeometricBounds.S.SortedWalkCocycleLeast
import P.GeometricBounds.C.CoxeterPowerCocycleSigns
import P.GeometricBounds.C.CocycleTransitivityLemmas
import P.GeometricBounds.C.CoxeterRetractionWeightCounting
import P.GeometricBounds.C.ColorTwistRetractionCocycle
import P.GeometricBounds.R.ResidualFinitenessViaCocycles
import P.GeometricBounds.O.OrbitCountAndClosureCriterion
import P.GeometricBounds.T.TwistActionInvariance
import P.GeometricBounds.C.ColorCycleExponentSums
import P.GeometricBounds.E.ErasingExtraWordGenerators
import P.GeometricBounds.C.ClosedVertexStabilizerRetraction
import P.GeometricBounds.F.FiniteRetractsOfClosedEdgeSets
import P.GeometricBounds.I.InfiniteOrderOfDistinctGeneratorPairs
import P.GeometricBounds.G.GeneratorParityAndCoxeterRetracts
import P.GeometricBounds.N.NonclosedVertexWordArgument
import P.GeometricBounds.M.MonotoneAutomorphismProducts
import P.GeometricBounds.R.RecoveringEdgesFromWordActions
import P.GeometricBounds.C.CofinalOrderOnAdaptedRetracts
import P.GeometricBounds.A.AdaptedRetractPermutationAction

namespace ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
open Monodromy

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  erase := generator_erasure_properties
  cm_totally_imaginary := retract_eq_one_of_closed_fixed
  cm_real_subfield := closed_edge_reduction
  cm_degree_two := closed_pair_consequence
  cm_conj_central := column_closure_from_parity
  cm_unit_index := nonclosed_vertex_consequence
  cm_class_number := column_product_fixed_consequence
  cm_regulator := lift_compatibility_from_actions
  cm_discriminant := adapted_retract_order_properties
  cm_main := monodromy_group_from_adapted_retracts

theorem cmFieldPropertiesProof : MonodromyInputs := by
  have o := Order.slope_one_ingredients
  have normalForm := o.normalForm
  have branch := o.branch normalForm
  have branchData := o.branchData normalForm branch (o.normalBranch normalForm branch)
  have branchSpec := o.branchSpec normalForm branch
  have hOrderBase2 := o.hOrderBase2
  have hNormal2 := Monodromy.action_cocycle_of_normal_form normalForm
  have hNormalConsequence := Monodromy.affineCompatible_groupoid hNormal2
  have hBranch3 := Monodromy.exists_edge_indicator_weight normalForm branch branchSpec hNormal2
  have hBranchStep := Monodromy.twist_weight_coboundary normalForm branch hOrderBase2 hNormal2 hBranch3
  have least := Monodromy.coxeter_cocycle_least normalForm branch hNormal2
  have chain := Monodromy.orbit_weight_dichotomy normalForm branch branchData hNormal2 least
  have hChain8 := Monodromy.cocycle_adapted_translation branchData hNormal2 chain
  have leastData := Monodromy.coxeter_weight_formula normalForm branch hNormal2 least
  have hBranchChain2 := Monodromy.twist_retract_cocycle normalForm branch branchData hNormal2 chain
  have hNormalStep := Monodromy.residually_finite_compat_subgroup normalForm hNormal2 hNormalConsequence
  exact ⟨normalForm, branch, branchData, o.inputData o.initialInput2, hOrderBase2, o.hOrderStep, hNormal2, hNormalConsequence,
    hBranchStep, chain, hChain8, leastData, hBranchChain2, hNormalStep⟩

theorem word_monodromy_properties : StepConclusions := slope_one_ingredients.top cmFieldPropertiesProof

theorem monodromy_package_assembled : MonodromyConclusions where
  walkTrace := cmFieldPropertiesProof.hNormal2
  carry := cmFieldPropertiesProof.hNormalConsequence
  lift d V _ _ ε π φ ε' h hd hf := word_monodromy_properties.cm_regulator d V ε π φ ε' h hf fun i hi => absurd hi (hd i)
  boundaryData := closed_iff_orbitCount_eq cmFieldPropertiesProof.normalForm cmFieldPropertiesProof.branch cmFieldPropertiesProof.hNormal2 cmFieldPropertiesProof.chain cmFieldPropertiesProof.leastData
  flat := twist_action_invariance cmFieldPropertiesProof.hNormal2 cmFieldPropertiesProof.hNormalConsequence cmFieldPropertiesProof.chain
  fix := colored_coxeter_classification cmFieldPropertiesProof.normalForm cmFieldPropertiesProof.branch cmFieldPropertiesProof.hNormal2 cmFieldPropertiesProof.chain cmFieldPropertiesProof.leastData
  twist d V _ _ ε m col φ l _ := word_monodromy_properties.cm_class_number d V ε m col φ l
  group d V _ _ ε v h := word_monodromy_properties.cm_main d V ε v h.2

end ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
