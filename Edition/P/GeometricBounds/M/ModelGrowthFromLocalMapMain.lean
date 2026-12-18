/- Reading edition
Assembles all germ, splitting, section-family, specialization, and valuation-model
component proofs into the auxiliary estimates bundle to prove the main local-map model
growth theorem.
-/

import P.GeometricBounds.M.MeromorphicGermFieldExistence
import P.GeometricBounds.M.MeromorphicGermValuationFacts
import P.GeometricBounds.V.ValuationLogGrowthStep
import P.GeometricBounds.F.FiniteExtensionRamifiedSplit
import P.GeometricBounds.S.SubalgebraAnalyticEvaluation
import P.GeometricBounds.B.BasisChangeDescentStep
import P.GeometricBounds.F.FiniteSpecializationFamily
import P.GeometricBounds.C.CompleteSectionFamilyBaseChange
import P.GeometricBounds.S.SectionFamilyFormsMatching
import P.GeometricBounds.S.ScalingExponentSizeBound
import P.GeometricBounds.S.ScaledValuationModelStep
import P.GeometricBounds.I.IntegralValuationModelStep
import P.GeometricBounds.L.LocalModelGrowthAssemblyProof

namespace ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth

theorem model_growth_assembly_steps : ModelGrowthAssemblySteps where
  universalCover := meromorphic_germ_field_exists
  germFacts2 := meromorphic_germ_dvr_facts
  logGrowth := log_growth_valuation_step
  hGenusPair := finite_extension_ramified_split
  sectionGerm := fg_subalgebra_analytic_eval
  basisChange2 := basis_change_descent_step
  finiteSpecialization := finite_specialization_family_step
  completeFamily := complete_section_family_step
  forms2 := section_family_forms_step
  size := scaling_exponent_size_bound
  hCellCondition := scaled_valuation_model_step
  hCellCompat := integral_valuation_model_step
  model_growth_from_local_map := assembly_from_geometric_estimates

theorem model_growth_from_local_map (hInput63 : DiscAndPullbackCompatibility) (cells : LaurentFiltrations.CellDecomposition) (roots : RootMonodromy.monicPolynomialRootFacts) (puiseux_root_parametrization : RootMonodromy.puiseuxRootParametrization) :
    ModelGrowthFromLocalMap := model_growth_of_auxiliary_bundle hInput63 cells roots puiseux_root_parametrization model_growth_assembly_steps

end ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth
