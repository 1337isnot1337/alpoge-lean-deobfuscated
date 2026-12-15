/- Reading edition
Combines the lower bound for weighted sums and the profile scheme to prove the two-sided
theta size bound. Together with canonical heights, this yields the dependency statement
and the final height bound.
-/

import P.PureShimura.U.UltraproductAuxiliaryHeightSmallness
import P.PureShimura.P.PoincareSeriesAuxiliaryFunctions
import P.PureShimura.T.ThetaRatioHeightFinalAssembly
import P.PureShimura.L.LinearRelationPropagation
import P.PureShimura.T.ThetaLowerBoundAndDependency
import P.PureShimura.F.FieldEnlargementIntegralityBound
import P.PureShimura.C.ChartTranslationJacobianIdentity
import P.PureShimura.I.IntegralityOfBoundedQuotients
import P.PureShimura.T.ThetaChartDerivativeTransfer
import P.PureShimura.W.WeierstrassPreparationAndLojasiewicz
import P.PureShimura.W.WeakSpecialOrbitInvolutions
import P.PureShimura.S.SummableGramOverCongruenceProof
import P.PureShimura.I.InertiaAndDiscriminantDivisibility
import P.PureShimura.T.ThetaChartLocalInvertibilityProof
import P.PureShimura.R.RationalityOfTameAnalyticFunctions
import P.PureShimura.A.AdaptedProfileSchemeProof
import P.PureShimura.A.AlgebraicLocalUniformization
import P.PureShimura.B.BoundedVectorWronskianComparison
import P.PureShimura.T.ThetaFieldDiscriminantBoundProof
import P.PureShimura.W.WronskianNonvanishingCompletionProof

set_option autoImplicit false
namespace PureShimura2.Z.everyAtom
variable (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (guardedPhi : EntrywiseAnalyticAt.SideFactorFamily)
include cn height_bound_of_offdiag guardedPhi

theorem low : DuplicationModelHeightLowerBound := Lower.low guardedPhi LojasiewiczViaUltrafilters.local_lojasiewicz_inequality height_bound_of_offdiag L.domain_automorphism_properties3 cn
theorem theta_size_bound : H.ThetaRatioExponentialBounds := Lower.theta_size_bound_assembly (low cn height_bound_of_offdiag guardedPhi) (Lattice5.rankStructure cn)
theorem dependsOn (bound_of_adapted_basis_and_cusp : H.FiniteSiegelCellCover) : H.PowerGrowthBound := Lattice5.dependency_bound_assembly L.canonical_heights_holds3 bound_of_adapted_basis_and_cusp (Lattice5.rankStructure cn) (theta_size_bound cn height_bound_of_offdiag guardedPhi)
theorem budget (bound_of_adapted_basis_and_cusp : H.FiniteSiegelCellCover) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (bounded_wronskian_power_expansion : FunctionalTranscendence.BoundedWronskianPowerExpansion) (hCoordInput2 : EntrywiseAnalyticAt.automorphicFormsClosure) (analytic_charts_of_domain_properties : G.AnalyticProjectionSections) (arc_bound_of_chart_properties : G.TranscendenceDegreeComparison) (horizontalPoints : AnalyticUniformization) (hk : LinearGroup.ProjectiveHeightLaws) (pc : LinearGroup.hasSizeBound)
    (hPlace10 : MixedShimura2.Special2.DerivationHeightStatement) (h0 : MixedShimura2.Special2.GlobalSections2) (lim : MixedShimura2.TaggedLimitProperty) (analyticity_and_normal_sums : MixedShimura2.AnalyticUniformization.AnalyticityAndNormalSums) (p1 : Siegel2.F.hMulBound6) (idealUnit : Siegel2.F.GaloisTransitivity) (t1 : Siegel2.HolomorphicTranscendenceDegreeRules)
    (ci : Siegel2.AnalyticUniformization.InverseFunctionTheorem2) (dq : Siegel2.uniformHeightOrSubspace.galoisClosedDescent) (x_of_ground_relation_and_m : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound) (evalRight : Siegel2.uniformHeightOrSubspace.FieldEnlargementBound) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (hCombined3 : ThetaMatrixArithmetic.IntegralScalingHeightBound) (S : Scheme2) : H.ThetaRatioHeightBound S :=
  have level2 := logT.level2 cn height_bound_of_offdiag idealUnit A.galois_invariant_mem_definingIdeal (logT.is_galois_of_algebraic_alg_closed hk pc)
  SizeAtMost2.sizeAtMost_main lim h0 dq hCombined3 (IsNoetherNormal.auxiliary_height_assembly hPlace10 MixedShimura2.Special2.K.exists_nested_height_subfields h0 p1 A.filteredWindow A.tame_analytic_is_rational A.bounded_quotient_integral A.evalRight)
    (Place2.analytic_side_assembly wittDen.wronskian_frame_change wittDen.finiteness_main A.filteredWindow height_bound_of_offdiag hFinMod cn hCoordInput2 L.canonical_heights_holds3 analyticity_and_normal_sums (Lattice5.convolveMatrix cn height_bound_of_offdiag) Lattice5.chart_translation_jacobian (wittDen.vertexProduct cn Lattice5.mid Lattice5.chart_translation_jacobian)
      (Lower.normalization_scale (theta_size_bound cn height_bound_of_offdiag guardedPhi) cn) (wittDen.aevalTower_aeval_scaled (dependsOn cn height_bound_of_offdiag guardedPhi bound_of_adapted_basis_and_cusp) (Lower.jacobianBound_scale (low cn height_bound_of_offdiag guardedPhi) (theta_size_bound cn height_bound_of_offdiag guardedPhi) Lattice5.chart_translation_jacobian bounded_wronskian_power_expansion hFinMod cn))
      (logT.exists_int_lift_of_reduction hFinMod ci) (RelationPropagation.local_relation_propagation t1 L.bounded_frobenius_prime_holds L.domain_automorphism_properties3 analytic_charts_of_domain_properties arc_bound_of_chart_properties horizontalPoints) logT.boundedMeasurable_holds level2)
    level2 (logT.exists_poly_derivation_extends f1 x_of_ground_relation_and_m evalRight A.inertia_prime_dvd_discriminant (logT.is_galois_of_algebraic_alg_closed hk pc) (logT.theta_congruence_up_to_sign cn height_bound_of_offdiag A.den A.hPolar)) S

end PureShimura2.Z.everyAtom
