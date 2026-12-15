/- Reading edition
Collects three groups of assumptions covering optimal subvarieties, Lie theory and
analytic geometry, and auxiliary constructions used in mixed Shimura arguments.
-/

import P.Shimura.M.MasterHypothesisBundles
import P.PureShimura.T.ThetaFunctionBaseStructure
import P.MixedShimura.H.HypothesisBundlesAndAssembly
import P.MixedShimura.M.MonodromyAndPlaceCountingInputs

set_option autoImplicit false
namespace MixedShimura3
open PureShimura2
structure OptimalSubvarietyInputs : Prop where
  (G : MixedShimura2.GeometricAndArithmeticHypotheses) (l : MixedShimura2.auxiliaryForms) (k : MixedShimura2.Inputs2) (b : MixedShimura2.factorization3) (a : MixedShimura2.hasModularRealizations) (emb : MixedShimura2.boundedSectionSpan) (hMax2 : MixedShimura2.AnalyticUniformization.CompatibilityData) (wt : MixedShimura2.Special2.WeightedTensor) (h0 : MixedShimura2.Special2.GlobalSections2)
structure LieAndAnalyticInputs : Prop where
  (hc : Lie.Comparison2) (coe : Lie.PeriodDomainCompatibility) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (hBlock5 : F.BlockLieProducts) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (hFiniteRank : F.SpecialPointCountabilityAndDensity)
  (find : F.FiniteCompatibleSubspacesAtLevel) (finiteTranslates : F.FiniteTranslatesMeetingReducedSet) (localFinite : F.LocalFinitenessAndTranslateLifting) (c2 : F.hTwoLeC) (red : AdaptedPolynomialBasis) (genusBound4 : UniformGenusBound) (exists_cell_projection_bound : QuadraticProjectionBound) (base : ThetaBaseExistence) (hPrimeCase : CharacterizationStatement)
  (alg : ThetaAlgebraicityFromTorsion) (ch : N.BoundedFrobeniusPrime) (aut : N.domainAutomorphismProperties) (relfinrank_bounds_of_orbit_card : N.AdaptedValuationEstimates) (slice : N.LocalUnipotentChart) (rowSchedule : N.spanCondition) (hSliceRank : N.ThetaAnalyticContinuation) (cone : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (exists_scalar_of_commute : EntrywiseAnalyticAt.polynomialGrowthOfAnalyticDiscs)
  (chartBound_scale : FunctionalTranscendence.PeriodCoordinateTopology) (mod : FunctionalTranscendence.DefiningMatrixHeightBound) (ub : FunctionalTranscendence.UniformBounds2) (bounded_wronskian_power_expansion : FunctionalTranscendence.BoundedWronskianPowerExpansion) (hCompat45 : FunctionalTranscendence.ConnectedPrimeLocusLift) (lift_condition_of_analytic_inputs : FunctionalTranscendence.FiniteLiftFamily) (hgZero2 : G.HasInvariantPlacementSize) (arc_bound_of_chart_properties : G.TranscendenceDegreeComparison)
  (height_condition_of_subgroup_vanishing : HasLocalProductExpansion.LocalStructureStatement) (estimateData : HasLocalProductExpansion.PeriodCoordinateTopology) (holomorphic_axioms_of_frame : HasLocalProductExpansion.HolomorphicFunctionAxioms) (closed_iff_and_separation : HasLocalProductExpansion.AutomorphicClosedSetCriterion) (loc : HasLocalProductExpansion.LocalLogApproximationAndSeparation) (int : HasLocalProductExpansion.AlgebraicRelationProperty) (idx : HasLocalProductExpansion.ComponentBoundsTransfer)
structure AuxiliaryConstructionInputs : Prop where
  (pd : LinearGroup.ProductDatumExists) (lp : LinearGroup.productCompat) (hPeriods : LinearGroup.ProductClosedSetsViaThetaProducts) (exists_representation_and_projection : LinearGroup.SiegelModelExists) (approximate_nilpotent_ad_exp : LinearGroup.ArithmeticElementsLiftToSiegel) (theta_values_galois_transform : LinearGroup.GaloisConjugationStatement) (swapLabel : LinearGroup.thetaBaseExistenceWithMatching) (wp : LinearGroup.thetaBaseProductProperty) (wz : LinearGroup.thetaClosedSetsProperty)
  (hOrderAux : LinearGroup.HasPermutationExpansion) (pc : LinearGroup.hasSizeBound) (graph : LinearGroup.PairedLeafTransport) (productCompatibility_holds : LinearGroup.ProductCompatibility3) (exists_iterated_contraction : LinearGroup.BoundedSymplecticDiagonalization) (scaleChain : LinearGroup.BlockStatementFamily) (exists_point5 : LinearGroup.DominatingRationalVectorExists) (t1 : LinearGroup.HeightSizeComparisons)
  (k : LinearGroup.K) (share_channel_of_mem_component : LinearGroup.Transfer4) (pair_matching_compatibility : LinearGroup.MatrixTransportAxioms) (m0 : LinearGroup.FrobeniusNorm) (self_correspondence_preserves_leaves : LinearGroup.SelfCorrespondencePreservesLeafSpace) (hConjDiv : F.InertiaFiniteness) (conj : GaloisTransportOfLieDomains) (defectIdeal : H.LatticeIndexBound)
end MixedShimura3
