/- Reading edition
Assembles conditional rational torsion bounds and the final framework statement by
combining many separately stated hypotheses on fields, inertia, charts and growth, without
proving those inputs here.
-/

import P.PureShimura.C.ChartDimensionAndDirectionalDerivatives
import P.PureShimura.A.AlgebraicValuesAtSpecialPoints
import P.PureShimura.F.FunctionFieldEmbeddingIntoLocalData
import P.PureShimura.T.TransformedGrowthAssembly
import P.PureShimura.F.FrameRealizationComparison
import P.PureShimura.L.LieStructureFromIntertwining
import P.PureShimura.F.FrameRankAndDescentLemmas
import P.PureShimura.F.FrameMatricesUnderBaseChange
import P.PureShimura.L.LevelThreeFixedPointRigidity
import P.PureShimura.C.ChartAlgebraPointRealization
import P.PureShimura.R.ReducednessOfSmoothAlgebras
import P.PureShimura.I.InvariantFunctionFieldValuations
import P.PureShimura.S.SemisimpleGradingNormalForm
import P.PureShimura.E.EtaleNeighborhoodsOfFrobeniusPoints
import P.PureShimura.U.UniversalFrameRingSmoothness
import P.PureShimura.R.RegularSubringResidueAndDerivations
import P.PureShimura.A.AlgebraicallyClosedFixedPointGroup

set_option autoImplicit false
namespace PureShimura2.matrixSubring2.FinitenessStatement

theorem main_theorem8 (a2 : Siegel2.F.GaloisTransitivity) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness) (wz : LinearGroup.WronskianNonvanishing) : BoundedLocalDataPrimes :=
  bounded_local_data_of_charts (fun _ _ _ hm _ _ _ hCompat => co hm hCompat discrete_value_height_bounds_holds wz) fun _ _ _ hm => AnalyticBranchSelection.genericFiberMap a2 frameworkInput inertia_of_inputs three_pos dvd_rfl hm
theorem tor : ConditionalRationalTorsionBound := conditional_torsion_bound P.square_zero_frame_lifting_holds smooth_over_domain_reduced
theorem stepFamily3 (a2 : Siegel2.F.GaloisTransitivity) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness) (wz : LinearGroup.WronskianNonvanishing) (hAuxGenerator : LinearGroup.SpecialPointFixingAutomorphism) (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (c2 : scaleFactor5.LocalChartsExist)
    (el : scaleFactor5.SpecialPointStructure2) (size2 : FiniteGrowthAlgebra.FrobeniusTwistedSurjectivity) (r1 : FiniteGrowthAlgebra.BoundedSeminormKernelGenerators) (r2 : FiniteGrowthAlgebra.boundedCommonFieldExtension) (hGrowthInput9 : FiniteGrowthAlgebra.BruhatDecomposition) (hDomainAut2 : FiniteGrowthAlgebra.domainAutomorphismProperties) (hNegationFixes : FiniteGrowthAlgebra.InvariantsSeparateCartanOrbits) (hFinalInput10 : ChartDerivations2) : ExpansionWitness :=
  have hChainCond := P.jets ch idealUnit P.height_bound_of_growth_and_placement
  have fr := P.height_condition_of_subgroup_vanishing ch idealUnit hChainCond
  P.transformed_growth_sum_holds c2 hAuxGenerator P.int P.dual_apply_sum_mul_eval (boundedFrame_from_smoothness_holds size2 tor smooth_etale_neighborhood_holds) discrete_value_height_bounds_holds exists_chart_algebra_containing chart_points_realized_holds hFinalInput10 (main_theorem8 a2 frameworkInput inertia_of_inputs wz)
    (P.gen ch idealUnit discrete_value_height_bounds_holds hChainCond (P.embed2 discrete_value_height_bounds_holds hChainCond (P.localStatement_of P.vanishing_of_lattice_translates hChainCond el) (P.frame_projection_entries ch idealUnit frameworkInput P.right_base_of_compatible_forms)))
    (exists_twisted_conjugate2 semisimple_grading_normal_form_holds (LatticeModel.Reduction25.analytic_function_field_of_inputs r1 r2 hGrowthInput9 hDomainAut2 hNegationFixes)) fr (P.tau2 a2 frameworkInput discrete_value_height_bounds_holds P.dual_apply_sum_mul_eval hChainCond bounded_theta_setup_exists3 fr) (P.hkm2 idealUnit discrete_value_height_bounds_holds hChainCond)

end PureShimura2.matrixSubring2.FinitenessStatement
