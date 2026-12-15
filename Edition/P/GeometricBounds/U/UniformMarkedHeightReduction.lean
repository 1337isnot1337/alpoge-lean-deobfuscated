/- Reading edition
Combines marked height reduction inputs with auxiliary estimates and conditional tower and
mass results to derive the uniform marked height bound.
-/

import P.GeometricBounds.M.MarkedFiltrationArithmeticInterfaces
import P.GeometricBounds.L.LocalModelGrowthDependencies
import P.GeometricBounds.F.FiltrationTheoremAssembly
import P.GeometricBounds.M.MeromorphicGermFieldExistence
import P.GeometricBounds.M.MeromorphicGermValuationFacts
import P.GeometricBounds.V.ValuationLogGrowthStep
import P.GeometricBounds.F.FiniteExtensionRamifiedSplit
import P.GeometricBounds.S.SubalgebraAnalyticEvaluation
import P.GeometricBounds.B.BasisChangeDescentStep
import P.GeometricBounds.C.CompleteSectionFamilyBaseChange
import P.GeometricBounds.M.MonodromyPackageAssemblyPart2
import P.GeometricBounds.W.WeightedFormAndSystemBoundAssembly

namespace ArithmeticCore.MilnorWood2.StepBounds
open Genus2.LocalModelGrowth Genus2.LaurentFiltrations

theorem uniform_marked_height_of_reductions (r : MarkedHeightReductionInputs) (structureData4 : LocalModelGrowth2.AuxiliaryParameterEstimates) (expTower : PointEvaluationProperties2 → TowerFromMarkedModelGrowth)
    (size : PointEvaluationProperties2 → MarkedMassEffectivityAndRigidity) : UniformMarkedHeightBound := by
  obtain ⟨point, -, hPointSpec, -, hHeightSpec, hMaximalEstimate, height, weights, last, -⟩ := r
  exact assemble_uniform_marked_height_bound hHeightSpec hMaximalEstimate Cone.finite_type_valuation_data (structureData4.top ⟨(OrderedLevels.grid_extension_and_elimination additionLawsExistIff).discPullback, gradedFamily, point, hPointSpec,
    meromorphic_germ_field_exists, meromorphic_germ_dvr_facts, log_growth_valuation_step meromorphic_germ_dvr_facts, fg_subalgebra_analytic_eval, basis_change_descent_step gradedFamily,
    complete_section_family_step gradedFamily (finite_extension_ramified_split RootMonodromy.slope_one_ingredients.hCells RootMonodromy.puiseux_root_parametrization meromorphic_germ_dvr_facts)⟩) (expTower point)
    (size point) weights Cone.system_bound_from_weighted_forms height last

end ArithmeticCore.MilnorWood2.StepBounds
