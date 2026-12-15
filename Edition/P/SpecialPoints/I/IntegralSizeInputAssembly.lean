/- Reading edition
Packages analytic, arithmetic and geometric assumptions and combines them with frame
height and coordinate estimates to establish the integral size input.
-/

import P.SpecialPoints.T.ThetaProductLowerBounds
import P.SpecialPoints.C.CubicArithmeticGrowthBounds
import P.SpecialPoints.W.WronskianStatementsPackaged
import P.SpecialPoints.N.NonarchimedeanRationalRepresentations
import P.SpecialPoints.B.BoundedGeneratorsForRelationIdeals
import P.SpecialPoints.U.UniformIntegralityDenominatorAssembly
import P.PureShimura.C.CongruenceCosetRepresentativesPart2
import P.SpecialPoints.A.AnalyticInputsAndDerivativeTransfer
import P.SpecialPoints.P.PolynomialChartFunctionsAndZeroBounds
import P.SpecialPoints.P.PeriodCoordinateDomainAssembly
import P.SpecialPoints.B.BoundedRatioRepresentations
import P.SpecialPoints.T.ThetaGraphsToIntegralSizeBounds
import P.SpecialPoints.V.ValuationComparisonTransferAssembly
import P.PureShimura.T.ThetaSizeAndDependencyAssembly

set_option autoImplicit false
namespace PureShimuraBounds2.Z.everyAtom
open PureShimura2 PureShimura2.Z
structure CompatibilityConditions : Prop where
  (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (guardedPhi : EntrywiseAnalyticAt.SideFactorFamily) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (analytic_charts_of_domain_properties : G.AnalyticProjectionSections) (arc_bound_of_chart_properties : G.TranscendenceDegreeComparison) (horizontalPoints : AnalyticUniformization) (hk : LinearGroup.ProjectiveHeightLaws) (pc : LinearGroup.hasSizeBound)
  (h0 : MixedShimura2.Special2.GlobalSections2) (f1 : Siegel2.F.hMulBound6) (idealUnit : Siegel2.F.domainAutomorphismProperties) (a2 : Siegel2.F.GaloisTransitivity) (t1 : Siegel2.HolomorphicTranscendenceDegreeRules) (ci : Siegel2.AnalyticUniformization.InverseFunctionTheorem2) (x_of_ground_relation_and_m : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound)
  (g1 : ThetaMatrixArithmetic.pairedRowProduct) (hComp10 : ThetaMatrixArithmetic.IntegralScalingHeightBound) (p1 : Siegel2.FrobeniusProjectiveFiltration.hMulBound6) (p2 : Siegel2.FrobeniusProjectiveFiltration.BinaryPolynomial2) (hStep16 : Siegel2.FrobeniusProjectiveFiltration.hErrorNonneg2) (extendModuli : ZilberPink3.H.LinearFormsHeightBound (GrowthBounds.slotDegree 20))
theorem assemble_integral_size_input (o : CompatibilityConditions) (defectIdeal : K.LatticeIndexBound) (transfer_of_complex_extension_inputs : IdealGeneratedByBoundedPolys → MonicRelationDegreeBound2) (add7 : frameHeightBoundCriterion) (lv : BoundedPointsAndRepresentations) (fr : ValuativeCongruenceLevel) : ThetaRatioHeightBound :=
  have level2 := logT.level2 o.cn o.height_bound_of_offdiag o.a2 PureShimura2.Z.A.galois_invariant_mem_definingIdeal (logT.is_galois_of_algebraic_alg_closed o.hk o.pc)
  have sp := EqualityExpansion.height_bound_of_growth_and_placement o.p1 o.p2
  have eq := BoundedRatios.polynomial_bezout_preparation o.p1 o.p2 o.hStep16
  have hComposite := Estimates32.relation_ideal_bounded_generators defectIdeal o.f1 o.a2 o.p1 o.hStep16
  PureShimuraBounds2.Z.budget level2 o.h0 o.hComp10 (EqualityExpansion.evaluationProof o.idealUnit) eq sp (BoundedRatios.bounded_equiv_of_indep_specialization o.p1 o.p2 o.hStep16 sp) (Estimates32.pow_bound_le_counting_bound o.a2 o.p1 o.p2)
    (add7 o.extendModuli Morphism3.htBound6 eq sp (ValuationComparisonTransfer.valuation_transfer_of_grid_decay o.idealUnit o.a2 o.f1 o.p1) (ValuationRingEtaleCharts.etale_charts_of_grid_decay o.f1 (transfer_of_complex_extension_inputs hComposite) hComposite) Estimates32.abs2 (Estimates32.finite_generic_specializations o.p1 o.hStep16))
    (Place2.of_auxiliary_inputs o.hFinMod o.cn (Lower.normalization_scale (PureShimura2.Z.everyAtom.theta_size_bound o.cn o.height_bound_of_offdiag o.guardedPhi) o.cn) (logT.exists_int_lift_of_reduction o.hFinMod o.ci) (RelationPropagation.local_relation_propagation o.t1 L.bounded_frobenius_prime_holds L.domain_automorphism_properties3 o.analytic_charts_of_domain_properties o.arc_bound_of_chart_properties o.horizontalPoints)
      level2 GeneralizedWronskians.pow GeneralizedWronskians.nonvanishing_wronskian_statement GeneralizedWronskians.wronskian_scaling_ack_bound (PolynomialChartFunctions.zero_estimate_assembly o.cn) ThetaNormalization3.derivative_transfer_holds) lv (logT.exists_bounded_coordinate_field o.g1 o.x_of_ground_relation_and_m PureShimura2.Z.A.inertia_prime_dvd_discriminant (logT.is_galois_of_algebraic_alg_closed o.hk o.pc) K.everyAtom.kerFixedField fr)
end PureShimuraBounds2.Z.everyAtom
