/- Reading edition
Packages a single propositional hypothesis bundle and derives from it many component
statements, such as height comparisons, Galois and theta descent, Frobenius reduction, Lie
domain transport and frame matrix facts, used in the reduction.
-/

import P.SpecialSubvarieties.D.DiscriminantBoundInstances
import P.SpecialPoints.M.MainTheoremFinalAssembly
import P.PureShimura.T.TwistedTorsionFiberBound
import P.PureShimura.E.ExplicitConstantsForEffectiveBounds
import P.PureShimura.D.DualSpanBoundsAndSmallIntegerPoints
import P.PureShimura.E.ExplicitTranslateCountingBounds
import P.PureShimura.E.ExplicitEliminationAndCentralizerBounds
import P.PureShimura.S.SmallFramesForIsolatedFixedPoints
import P.PureShimura.E.EffectiveStabilizerAssembly
import P.SpecialPoints.A.AnalyticAndPeriodicStabilizerEstimates
import P.SpecialPoints.H.HomogeneousMonomialBasesAndThetaTransfer
import P.SpecialPoints.P.PairedDomainBoundsFromThetaData
import P.SpecialPoints.A.ArithmeticInputsForStabilizerBounds
import P.PureShimura.E.ExplicitStabilizerAndSpectrumBounds
import P.SpecialPoints.B.BoundedEquationsForPeriodModels
import P.SpecialPoints.A.ArithmeticGroupEstimateTransfer
import P.SpecialPoints.I.IteratedBoundsFromValuationEstimates
import P.SpecialPoints.E.ExplicitTowerBoundsAtDivisibleLevels
import P.SpecialPoints.I.IteratedNumberFieldIntegralityBounds
import P.SpecialPoints.S.SchemeEstimateMonotonicity
import P.SpecialPoints.E.ExtractNumberFieldWitnessData
import P.SpecialSubvarieties.G.GroundRelationSchemeTransfer
import P.SpecialSubvarieties.P.PairedBoundsFromCanonicalHeightInput
import P.SpecialPoints.E.ExtendedAckermannIterationBounds
import P.SpecialPoints.A.AnalyticHypothesisSpecializations
import P.SpecialSubvarieties.E.ExplicitBoundsAndTwoVarietyBundle
import P.SpecialPoints.A.AckermannSegmentOutputBounds
import P.SpecialPoints.I.IteratedSegmentReduction
import P.SpecialPoints.B.BoundedAdjointIntertwiningMatrices
import P.PureShimura.S.SecondAuxiliaryIndexAtBound
import P.PureShimura.Q.QuantitativeBranchAssembly
import P.SpecialPoints.S.SupplementaryIntegralityReduction
import P.PureShimura.E.EffectiveFrobeniusReductionAssembly
import P.PureShimura.E.EffectiveFrobHodgeFrameDivisibility
import P.PureShimura.Q.QuantitativeVersionsOfReductionSteps
import P.PureShimura.Q.QuantitativeGaloisLevelCongruence
import P.PureShimura.R.RectangleKernelTransfer
import P.SpecialPoints.I.ImportedResultInstancesHub
import P.PureShimura.U.UniformBoundReductionVariants
import P.SpecialPoints.G.GradedFamilyAndHeightAssembly
import P.PureShimura.M.ModelValuationUpperBound
import P.PureShimura.T.ThetaSpanningAndIteratedBoundAssembly
import P.PureShimura.C.CoordinateMonomialFamilies
import P.PureShimura.Q.QuantitativeTorusSimilitudeApprox
import P.PureShimura.Q.QuantitativeCentralizerSimilitudeCongruence
import P.SpecialPoints.M.ModelEvaluationsAndValuationBounds
import P.PureShimura.P.PrimeToPTorsionAssembly
import P.PureShimura.C.CoreStatementAssembly
import P.PureShimura.Q.QuantitativeCosetRepresentatives
import P.PureShimura.F.FrameworkQuadraticExtensionBound
import P.SpecialPoints.D.DomainBoundsAndExplicitConstantsAssembly
import P.SpecialPoints.P.PolynomialSubstitutionAndChartDerivatives
import P.SpecialPoints.U.UniformStabilizerWitnessEstimates
import P.PureShimura.A.AdditiveRootRelationCertificates
import P.SpecialPoints.F.FactorialCongruencesAndAdjointDegrees
import P.SpecialPoints.B.BoundedFactorizationOnMinimalSubspaces
import P.PureShimura.P.ProductReductionAndKernelBounds
import P.PureShimura.E.EffectiveKillingAndDegreeBounds
import P.SpecialPoints.A.AlgebraicWitnessesFromHeightBounds
import P.SpecialPoints.S.ShortCosetWordsAndMatrixBounds
import P.SpecialPoints.B.BoundedIntegralSpansFromCoordinates
import P.SpecialPoints.B.BoundedProductDomainData
import P.SpecialPoints.A.ArithmeticActionAndTorsionBounds
import P.SpecialPoints.R.ReductionOfBoundedSpecialPoints
import P.SpecialPoints.G.GeneralCongruenceLiftAndRigidity
import P.SpecialPoints.T.ThetaPowerAndPeriodTransfer
import P.SpecialPoints.I.IntegralMatrixBoundsForPeriodValues
import P.SpecialPoints.I.IntegralVectorsFromKillingPairings
import P.SpecialPoints.C.CountableFibersAndScaledThetaPairs
import P.SpecialPoints.T.ThetaWronskianScaleLowerBound
import P.SpecialPoints.Q.QuantitativeThetaSetupAssembly
import P.SpecialPoints.T.ThetaChoiceFromWronskianBounds
import P.SpecialPoints.B.BoundedChartCoverFromMatrixWitnesses
import P.SpecialPoints.E.EquivalenceCompatibilityAssembly
import P.SpecialPoints.C.CellProjectionEntryBounds
import P.SpecialPoints.P.PeriodFiberZeroFreeBound
import P.SpecialPoints.C.CompatibilityScaleBound
import P.SpecialPoints.A.AuxiliaryScaleBound
import P.SpecialPoints.Q.QuadraticFormSizeBound
import P.SpecialPoints.R.ReductionTheoryCounting
import P.SpecialPoints.S.StabilityOfIntegralCoordinateBounds
import P.SpecialPoints.H.HolomorphicGrowthAssembly
import P.SpecialPoints.H.HomogeneousApproximationBounds
import P.SpecialPoints.P.ProjectiveJacobianLowerBounds
import P.SpecialPoints.C.ChartPointDimensionAndBounds
import P.SpecialPoints.T.ThetaWeightLowerBounds
import P.SpecialPoints.T.TransformedThetaHeightBounds
import P.SpecialPoints.Q.QuadraticFormComparison
import P.SpecialPoints.B.BoundedDirectionsForLocalProducts
import P.SpecialPoints.E.EffectiveDomainPointBounds
import P.SpecialPoints.J.JacobianBoundAssembly
import P.SpecialPoints.T.ThetaNormalizationChains
import P.SpecialPoints.G.GlobalHomogeneousGrowthEstimates
import P.SpecialPoints.F.FirstJointChartEstimate
import P.SpecialPoints.T.ThetaCoordinateUpperEstimates
import P.SpecialPoints.I.IntegralSizeFromCongruenceRepresentatives
import P.SpecialPoints.S.ShortMatrixWordsAndCoefficientBounds
import P.SpecialPoints.E.EffectivePrimeAndValuationBounds
import P.SpecialPoints.H.HomogeneousEvaluationAndDeterminantBounds
import P.SpecialPoints.G.GaloisThetaCompatibilityVariants
import P.SpecialPoints.G.GradedIntegralityAndCommonDenominators
import P.SpecialPoints.T.ThetaProductCoordinateModels
import P.SpecialPoints.B.BoundsForNormalizedModelCoordinates
import P.SpecialPoints.T.TorusCharactersAndAnalyticVanishing
import P.PureShimura.B.BoundedHeckeCosetCount
import P.SpecialPoints.C.CountableNormalizedPolynomialValues
import P.SpecialPoints.T.ThetaRatiosAndUnitValues
import P.SpecialPoints.E.EffectiveModelNoetherNormalization
import P.SpecialPoints.B.BoundedRelationsAndIntegralPresentations
import P.SpecialPoints.B.BoundedGaloisFieldsAndTorsion
import P.SpecialPoints.G.GenericEvaluationAndCoordinateAlgebraicity
import P.SpecialPoints.M.MonomialCoverAndInverseModelBounds
import P.SpecialPoints.R.RationalMatrixProductsAndTorsionBounds
import P.SpecialPoints.P.PrimeParameterMatrixEntryBounds
import P.PureShimura.S.SubringInjectivityAndReindexing
import P.PureShimura.N.NormalizedJetFrameExistence
import P.PureShimura.B.BoundedGlobalChartRealization
import P.SpecialPoints.K.KillingFormPullbackIdentities
import P.SpecialPoints.B.BoundedIdealIdentitiesAndLocalization
import P.SpecialPoints.E.EffectiveEtaleLieFrameBounds
import P.SpecialPoints.J.JetRowReconstructionAssembly
import P.SpecialPoints.T.TransformedPolynomialNumeratorBounds
import P.SpecialPoints.I.InvariantNumeratorsAndRowDenominators
import P.SpecialPoints.G.GenericDerivativeAndTransitionBounds
import P.SpecialPoints.B.BoundedDeterminantNumerators
import P.SpecialPoints.L.LevelThreeInvarianceAndPairingBounds
import P.SpecialPoints.P.PeriodBoundProjections
import P.SpecialPoints.F.FieldExtensionAndProductReductions
import P.PureShimura.I.IteratedBoundTransferForTraceBounds
import P.SpecialPoints.H.HermitianPeriodRepresentationBounds
import P.SpecialPoints.O.OpenSetCommutingTangents
import P.SpecialPoints.R.RootDataBoundsFromGrowthInputs
import P.PureShimura.R.RationalSubdomainEmbeddingsOfGadgets
import P.SpecialPoints.S.SmallPrimeAndFieldBounds
import P.SpecialPoints.B.BoundedSimpleDecomposition
import P.SpecialPoints.S.SubspaceDatumBounds
import P.PureShimura.S.SlTwoRepresentationConstructionBounds
import P.PureShimura.D.DominatedHyperbolicityHeightBound
import P.SpecialPoints.I.IntegralSubdatumAndProducts
import P.SpecialPoints.S.SubspaceHeightBounds
import P.SpecialPoints.B.BoundedEigenvectorsForAdjointSeparation
import P.SpecialPoints.R.RationalSubspaceWitnessBounds
import P.SpecialPoints.B.BoundedLieRepresentationEquations
import P.SpecialPoints.B.BoundedUnitaryLieLattices
import P.SpecialPoints.I.IteratedScaleArithmeticBounds
import P.SpecialPoints.K.KernelSpanAndExtension
import P.SpecialPoints.M.MatrixScaleChainBounds
import P.SpecialPoints.W.WeightMovingAndSeparation
import P.SpecialPoints.U.UniformLocalizedEtaleLiftBounds
import P.SpecialPoints.F.FinalDomainConstantBoundAssembly
import P.SpecialPoints.U.UniformGenusBoundAssembly
import P.SpecialPoints.C.CombinedGaloisTraceDescentConsequences
import P.SpecialPoints.A.AssemblyOfPeriodCoordinateConsequences
import P.SpecialPoints.F.FinitenessBranchInputAssembly

set_option autoImplicit false
set_option linter.all false
namespace TwoVarietyReduction
open PureShimuraBounds2 PureShimuraBounds2.J

structure Hypotheses : Prop where
  structureInput : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds

theorem height_bridge_holds (o : Hypotheses) : FinitenessBranchBridge.Hypotheses :=
  PureShimuraBounds2.J.to_combined_input o.structureInput
theorem prelim_auxiliary_hypothesis (o : Hypotheses) : Siegel2.GramDeterminantBounds :=
  FinitenessBranchBridge.prelim_auxiliary_hypothesis (height_bridge_holds o)
theorem polynomial_perturbation_bounds2 (o : Hypotheses) : Siegel2.SpecialLieStructure :=
  FinitenessBranchBridge.polynomial_perturbation_bounds2 (height_bridge_holds o)
theorem energy_valuation_bounds2 (o : Hypotheses) : Siegel2.SubvarietyBasicProperties :=
  FinitenessBranchBridge.energy_valuation_bounds2 (height_bridge_holds o)
theorem block_lie_products (o : Hypotheses) : Siegel2.BlockLieProducts :=
  FinitenessBranchBridge.block_lie_products (height_bridge_holds o)
theorem lie_domain_transport_by_iso (o : Hypotheses) : Siegel2.LieDomainTransportByIsomorphism :=
  FinitenessBranchBridge.lie_domain_transport_by_iso (height_bridge_holds o)
theorem base_lemma_input (o : Hypotheses) : Siegel2.TorsionCriterion :=
  Siegel2.projection_characterizes_domain
theorem quadratic_projection_bound2 (o : Hypotheses) : Siegel2.QuadraticProjectionBound :=
  FinitenessBranchBridge.quadratic_projection_bound2 (height_bridge_holds o)
theorem aux_index_holds (o : Hypotheses) : Siegel2.SecondAuxIndex :=
  FinitenessBranchBridge.aux_index_holds (height_bridge_holds o)
theorem atypical_assembly (o : Hypotheses) : Siegel2.FrobeniusGradingExists :=
  FinitenessBranchBridge.atypical_assembly (height_bridge_holds o)
theorem primary_structure_input (o : Hypotheses) : Siegel2.F.LevelThreeSpecialSetSpec :=
  FinitenessBranchBridge.primary_structure_input (height_bridge_holds o)
theorem primary_structure_derived (o : Hypotheses) : Siegel2.F.AdjointPairs :=
  FinitenessBranchBridge.primary_structure_derived (height_bridge_holds o)
theorem auxiliary_estimate_input (o : Hypotheses) : Siegel2.F.OperatorAnticommutators :=
  FinitenessBranchBridge.auxiliary_estimate_input (height_bridge_holds o)
theorem frame_product_expansion_norm_bounds (o : Hypotheses) : Siegel2.F.ProductExpansionNormBounds :=
  FinitenessBranchBridge.frame_product_expansion_norm_bounds (height_bridge_holds o)
theorem combined_primary_estimate (o : Hypotheses) : Siegel2.F.ModelDimensionFormula :=
  FinitenessBranchBridge.combined_primary_estimate (height_bridge_holds o)
theorem theta_height_parallelogram_bounds4 (o : Hypotheses) : Siegel2.F.hNPos4 :=
  FinitenessBranchBridge.theta_height_parallelogram_bounds4 (height_bridge_holds o)
theorem binary_polynomial_input (o : Hypotheses) : Siegel2.F.BinaryPolynomial2 :=
  FinitenessBranchBridge.binary_polynomial_input (height_bridge_holds o)
theorem dyadic_theta_dependence4 (o : Hypotheses) : Siegel2.F.hErrorNonneg2 :=
  FinitenessBranchBridge.dyadic_theta_dependence4 (height_bridge_holds o)
theorem unramified_discriminant2 (o : Hypotheses) : Siegel2.F.hRate2 :=
  FinitenessBranchBridge.unramified_discriminant2 (height_bridge_holds o)
theorem base_frame_input (o : Hypotheses) : Siegel2.F.domainAutomorphismProperties :=
  FinitenessBranchBridge.base_frame_input (height_bridge_holds o)
theorem height_bridge_frame_statement (o : Hypotheses) : Siegel2.F.GaloisTransitivity :=
  FinitenessBranchBridge.height_bridge_frame_statement (height_bridge_holds o)
theorem defining_matrix_height_bound5 (o : Hypotheses) : Siegel2.DefiningMatrixHeightBound :=
  FinitenessBranchBridge.defining_matrix_height_bound5 (height_bridge_holds o)
theorem local_uniformization2 (o : Hypotheses) : Siegel2.LocalUniformization :=
  FinitenessBranchBridge.local_uniformization2 (height_bridge_holds o)
theorem lie_domain_algebraicity2 (o : Hypotheses) : Siegel2.LieDomainAlgebraicityAndIrreducibility :=
  FinitenessBranchBridge.lie_domain_algebraicity2 (height_bridge_holds o)
theorem lie_algebraic_input (o : Hypotheses) : Siegel2.LevelThreeSpecialSetDescription :=
  Siegel2.AnalyticInputs2.level_three_special_set_description2 (prelim_auxiliary_hypothesis o) (local_uniformization2 o) (energy_valuation_bounds2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (aux_index_holds o) (lie_domain_algebraicity2 o)
theorem stabilizer_finiteness (o : Hypotheses) : Siegel2.SiegelCoordinateChart :=
  FinitenessBranchBridge.stabilizer_finiteness (height_bridge_holds o)
theorem subalgebra_gradient_models2 (o : Hypotheses) : Siegel2.TangentSymplecticCorrespondence :=
  FinitenessBranchBridge.subalgebra_gradient_models2 (height_bridge_holds o)
theorem galois_twist_scalars (o : Hypotheses) : Siegel2.MemSubvarietyIffCoordInSlice :=
  FinitenessBranchBridge.galois_twist_scalars (height_bridge_holds o)
theorem transcendence_bound_from_tangent_kernel2 (o : Hypotheses) : Siegel2.TranscendenceBoundFromTangentKernel :=
  FinitenessBranchBridge.transcendence_bound_from_tangent_kernel2 (height_bridge_holds o)
theorem holomorphic_transcendence_degree_rules (o : Hypotheses) : Siegel2.HolomorphicTranscendenceDegreeRules :=
  FinitenessBranchBridge.holomorphic_transcendence_degree_rules (height_bridge_holds o)
theorem coeff_norm_holds (o : Hypotheses) : Siegel2.coefficientNorm2 :=
  FinitenessBranchBridge.coeff_norm_holds (height_bridge_holds o)
theorem atypical_estimates (o : Hypotheses) : Siegel2.hCoordBounds :=
  FinitenessBranchBridge.atypical_estimates (height_bridge_holds o)
theorem height_size_prelim (o : Hypotheses) : Siegel2.SliceAndProjectionIdentities :=
  Siegel2.AnalyticInputs2.slice_and_projection_identities (coeff_norm_holds o) (atypical_estimates o) (polynomial_perturbation_bounds2 o) (stabilizer_finiteness o) (subalgebra_gradient_models2 o) (block_lie_products o)
theorem height_size_comparisons3 (o : Hypotheses) : Siegel2.HeightSizeComparisons :=
  Siegel2.AnalyticInputs2.modular_relation_of_countable_zeros (stabilizer_finiteness o) (subalgebra_gradient_models2 o) (galois_twist_scalars o) (transcendence_bound_from_tangent_kernel2 o) (holomorphic_transcendence_degree_rules o) (height_size_prelim o)
theorem defining_height_consequence (o : Hypotheses) : Siegel2.hMulLe17 :=
  Siegel2.AnalyticInputs2.algebraic_size_bounds2 (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (block_lie_products o) (aux_index_holds o) (defining_matrix_height_bound5 o) (lie_domain_algebraicity2 o) (primary_structure_derived o) (auxiliary_estimate_input o) (combined_primary_estimate o) (theta_height_parallelogram_bounds4 o) (lie_algebraic_input o) (height_size_comparisons3 o)
theorem paired_flag_transfer (o : Hypotheses) : Siegel2.F.HasPairedFlagTransfer :=
  FinitenessBranchBridge.paired_flag_transfer (height_bridge_holds o)
theorem shift_algebraic_input (o : Hypotheses) : Siegel2.hBetaLe5 :=
  Siegel2.AnalyticInputs2.torsion_values_of_inputs2 (prelim_auxiliary_hypothesis o) (lie_domain_transport_by_iso o) (aux_index_holds o) (paired_flag_transfer o) (lie_algebraic_input o)
theorem derived_analytic_input (o : Hypotheses) : Siegel2.ModularAndThetaFormPowerComparison :=
  FinitenessBranchBridge.derived_analytic_input (height_bridge_holds o)
theorem projective_theta_invariance (o : Hypotheses) : Siegel2.ProjectiveThetaImageInvariance :=
  FinitenessBranchBridge.projective_theta_invariance (height_bridge_holds o)
theorem theta_invariance_input (o : Hypotheses) : Siegel2.BoundedThetaFormZeroLocusClosed :=
  Siegel2.AnalyticInputs2.bounded_theta_form_zero_locus_closed (coeff_norm_holds o) (block_lie_products o) (aux_index_holds o) (projective_theta_invariance o)
theorem prelim_consequence (o : Hypotheses) : Siegel2.integralFractionGeneratorBounds :=
  Siegel2.AnalyticInputs2.reduction_of_hypotheses (prelim_auxiliary_hypothesis o)
theorem assembled_analytic_input (o : Hypotheses) : Siegel2.ModularClosedIffThetaClosedSaturated :=
  Siegel2.AnalyticInputs2.theta_locus_closedness_assembly (prelim_auxiliary_hypothesis o) (aux_index_holds o) (frame_product_expansion_norm_bounds o) (derived_analytic_input o) (theta_invariance_input o) (prelim_consequence o)
theorem atypical_input_alpha (o : Hypotheses) : Siegel2.SpecialPointCountabilityAndDensity :=
  FinitenessBranchBridge.atypical_input_alpha (height_bridge_holds o)
theorem base_axiom_input (o : Hypotheses) : Siegel2.FiniteCompatibleSubspacesAtLevel :=
  Siegel2.finite_special_subalgebras_bounded_level
theorem galois_transport_lie_domains (o : Hypotheses) : Siegel2.GaloisTransportOfLieDomains :=
  FinitenessBranchBridge.galois_transport_lie_domains (height_bridge_holds o)
theorem ten_pow_eight_le_T_holds (o : Hypotheses) : Siegel2.ten_pow_eight_le_T :=
  FinitenessBranchBridge.ten_pow_eight_le_T_holds (height_bridge_holds o)
theorem galois_height_input (o : Hypotheses) : Siegel2.ThetaSpecialSetSpecification :=
  Siegel2.AnalyticInputs2.theta_special_set_specification (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (energy_valuation_bounds2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (atypical_input_alpha o) (base_axiom_input o) (aux_index_holds o) (lie_domain_algebraicity2 o) (frame_product_expansion_norm_bounds o) (galois_transport_lie_domains o) (ten_pow_eight_le_T_holds o) (lie_algebraic_input o)
theorem explicit_tower_trivial_on (o : Hypotheses) : GrowthBounds.IsTrivialOn :=
  ⟨(prelim_auxiliary_hypothesis o), (polynomial_perturbation_bounds2 o), (energy_valuation_bounds2 o), (block_lie_products o), (lie_domain_transport_by_iso o), (base_lemma_input o), (quadratic_projection_bound2 o), (aux_index_holds o), (atypical_assembly o), (primary_structure_input o), (primary_structure_derived o), (auxiliary_estimate_input o), (frame_product_expansion_norm_bounds o), (combined_primary_estimate o), (theta_height_parallelogram_bounds4 o), (binary_polynomial_input o), (dyadic_theta_dependence4 o), (unramified_discriminant2 o), (base_frame_input o), (height_bridge_frame_statement o), (defining_matrix_height_bound5 o), (lie_algebraic_input o), (defining_height_consequence o), (shift_algebraic_input o), (assembled_analytic_input o), (galois_height_input o)⟩
theorem canonical_heights_finiteness (o : Hypotheses) : PureShimura2.F.CanonicalHeights2 :=
  FinitenessBranchBridge.canonical_heights_finiteness (height_bridge_holds o)
theorem finiteness_branch_fact (o : Hypotheses) : PureShimura2.LevelThreeSpecialSetSpec :=
  FinitenessBranchBridge.finiteness_branch_fact (height_bridge_holds o)
theorem core_lattice_index_bound (o : Hypotheses) : PureShimuraBounds2.K.LatticeIndexBound :=
  PureShimuraBounds2.K.everyAtom.defectIdeal
theorem complex_equivalence_extension_holds (o : Hypotheses) : PureShimuraBounds2.K.complexEquivalenceExtension :=
  PureShimuraBounds2.FieldClosureComparison.complex_equivalence_extension
theorem automorphic_zilber_pink_reduction2 (o : Hypotheses) : PureShimuraBounds2.U.AutomorphicZilberPinkReduction :=
  PureShimuraBounds2.U.adjoin_eq_top_of_tower_generators (explicit_tower_trivial_on o) (canonical_heights_finiteness o) (finiteness_branch_fact o) (core_lattice_index_bound o) (complex_equivalence_extension_holds o)
theorem bounded_auxiliary_polynomial_exists (o : Hypotheses) : PureShimuraBounds2.U.BoundedAuxiliaryPolynomial :=
  PureShimuraBounds2.U.everyAtom.selectByKeyOrder (height_bridge_holds o)
theorem theta_algebraicity_from_torsion (o : Hypotheses) : PureShimura2.ThetaAlgebraicityFromTorsion :=
  FinitenessBranchBridge.theta_algebraicity_from_torsion (height_bridge_holds o)
theorem iteration_count_bound_holds (o : Hypotheses) : PureShimuraBounds2.U.IterationCountBound :=
  PureShimuraBounds2.U.CoordPolynomial.iteration_count_bound (theta_algebraicity_from_torsion o) (canonical_heights_finiteness o)
theorem bounded_equation_environment (o : Hypotheses) : PureShimura2.BoundedEquationFamily.Environment :=
  PureShimuraBounds2.U.everyAtom.norm_sq_variation_bounds (height_bridge_holds o)
theorem local_expansion_chart_bound (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.PeriodCoordinateTopology :=
  FinitenessBranchBridge.local_expansion_chart_bound (height_bridge_holds o)
theorem component_bounds_from_periods (o : Hypotheses) : PureShimuraBounds2.U.ComponentBoundsFromPeriods :=
  PureShimuraBounds2.U.combine_level_three_scale_bounds (bounded_equation_environment o) (local_expansion_chart_bound o) (explicit_tower_trivial_on o)
theorem bounded_coordinate_descent2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalStructureStatement :=
  FinitenessBranchBridge.bounded_coordinate_descent2 (height_bridge_holds o)
theorem cut_out_orbit_transfer2 (o : Hypotheses) : PureShimuraBounds2.B.CutOutOrbitTransfer :=
  PureShimuraBounds2.B.FormAlgebra.cut_out_orbit_transfer (canonical_heights_finiteness o) (bounded_coordinate_descent2 o)
theorem component_bounds_transfer3 (o : Hypotheses) : PureShimuraBounds2.B.ComponentBoundsTransfer :=
  PureShimuraBounds2.B.component_transfer_holds (cut_out_orbit_transfer2 o)
theorem adic_ideal_holds (o : Hypotheses) : PureShimuraBounds2.U.adicIdeal :=
  PureShimuraBounds2.U.finiteIndex (component_bounds_transfer3 o)
theorem transfer_across_domain_holds (o : Hypotheses) : PureShimuraBounds2.transferAcrossDomain :=
  PureShimuraBounds2.U.CoordPolynomial.basepoint_invariance
theorem projective_theta_image_invariance2 (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.ProjectiveThetaImageInvariance :=
  FinitenessBranchBridge.projective_theta_image_invariance2 (height_bridge_holds o)
theorem degree_height_comparison (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.automorphicFormsClosure :=
  FinitenessBranchBridge.degree_height_comparison (height_bridge_holds o)
theorem has_permutation_expansion (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.HasPermutationExpansion :=
  FinitenessBranchBridge.has_permutation_expansion (height_bridge_holds o)
theorem peaking_approximation_hypothesis (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.PeakingApproximationHypothesis :=
  FinitenessBranchBridge.peaking_approximation_hypothesis (height_bridge_holds o)
theorem entrywise_analytic_degree_bound (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.finiteCover :=
  FinitenessBranchBridge.entrywise_analytic_degree_bound (height_bridge_holds o)
theorem entrywise_analytic_n_side (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.localSliceParametrization :=
  FinitenessBranchBridge.entrywise_analytic_n_side (height_bridge_holds o)
theorem side_factor_family (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.SideFactorFamily :=
  FinitenessBranchBridge.side_factor_family (height_bridge_holds o)
theorem entrywise_analytic_embedding_criterion (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.boundedFormsVanishAtCusps :=
  FinitenessBranchBridge.entrywise_analytic_embedding_criterion (height_bridge_holds o)
theorem finitely_generated_from_family (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover :=
  FinitenessBranchBridge.finitely_generated_from_family (height_bridge_holds o)
theorem n_side_input (o : Hypotheses) : PureShimura2.N.BoundedFrobeniusPrime :=
  FinitenessBranchBridge.n_side_input (height_bridge_holds o)
theorem domain_automorphism_properties (o : Hypotheses) : PureShimura2.N.domainAutomorphismProperties :=
  FinitenessBranchBridge.domain_automorphism_properties (height_bridge_holds o)
theorem chart_bound_scale (o : Hypotheses) : PureShimura2.FunctionalTranscendence.PeriodCoordinateTopology :=
  FinitenessBranchBridge.chart_bound_scale (height_bridge_holds o)
theorem defining_matrix_height_bound3 (o : Hypotheses) : PureShimura2.FunctionalTranscendence.DefiningMatrixHeightBound :=
  FinitenessBranchBridge.defining_matrix_height_bound3 (height_bridge_holds o)
theorem finiteness_z_branch_statement (o : Hypotheses) : PureShimura2.Z.BoundedResidueBasisDegree :=
  FinitenessBranchBridge.finiteness_z_branch_statement (height_bridge_holds o)
theorem lie_comparison (o : Hypotheses) : PureShimura2.Lie.Comparison2 :=
  FinitenessBranchBridge.lie_comparison (height_bridge_holds o)
theorem lie_domain_fact (o : Hypotheses) : PureShimura2.Lie.PeriodDomainCompatibility :=
  FinitenessBranchBridge.lie_domain_fact (height_bridge_holds o)
theorem algebraic_integer_galois2 (o : Hypotheses) : PureShimura2.F.hTwoLeC :=
  FinitenessBranchBridge.algebraic_integer_galois2 (height_bridge_holds o)
theorem polynomial_perturbation_bounds (o : Hypotheses) : PureShimura2.F.SpecialLieStructure :=
  FinitenessBranchBridge.polynomial_perturbation_bounds (height_bridge_holds o)
theorem finiteness_input_fact2 (o : Hypotheses) : PureShimura2.F.MinimalLieDomainProperties :=
  FinitenessBranchBridge.finiteness_input_fact2 (height_bridge_holds o)
theorem lie_domain_transport_by_isomorphism (o : Hypotheses) : PureShimura2.F.LieDomainTransportByIsomorphism :=
  FinitenessBranchBridge.lie_domain_transport_by_isomorphism (height_bridge_holds o)
theorem special_point_countability_and_density (o : Hypotheses) : PureShimura2.F.SpecialPointCountabilityAndDensity :=
  FinitenessBranchBridge.special_point_countability_and_density (height_bridge_holds o)
theorem finite_translates_meeting_reduced_set (o : Hypotheses) : PureShimura2.F.FiniteTranslatesMeetingReducedSet :=
  FinitenessBranchBridge.finite_translates_meeting_reduced_set (height_bridge_holds o)
theorem finitely_generated_base (o : Hypotheses) : PureShimura2.ThetaBaseExistence :=
  FinitenessBranchBridge.finitely_generated_base (height_bridge_holds o)
theorem adapted_polynomial_basis2 (o : Hypotheses) : PureShimura2.AdaptedPolynomialBasis :=
  FinitenessBranchBridge.adapted_polynomial_basis2 (height_bridge_holds o)
theorem local_height_bound_from_regularity2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AlgebraicRelationProperty :=
  FinitenessBranchBridge.local_height_bound_from_regularity2 (height_bridge_holds o)
theorem local_expansion_product (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.HolomorphicFunctionAxioms :=
  FinitenessBranchBridge.local_expansion_product (height_bridge_holds o)
theorem numerical_bounds2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.NumericalBounds :=
  FinitenessBranchBridge.numerical_bounds2 (height_bridge_holds o)
theorem component_bounds_transfer (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.ComponentBoundsTransfer :=
  FinitenessBranchBridge.component_bounds_transfer (height_bridge_holds o)
theorem side_family_kernel_input (o : Hypotheses) : PureShimura2.hPowDiv2.ModelDimensionFormula :=
  FinitenessBranchBridge.side_family_kernel_input (height_bridge_holds o)
theorem adic_lift_paired_flag_transfer (o : Hypotheses) : PureShimura2.hPowDiv2.HasPairedFlagTransfer :=
  FinitenessBranchBridge.adic_lift_paired_flag_transfer (height_bridge_holds o)
theorem adic_lift_extension (o : Hypotheses) : PureShimura2.hPowDiv2.QuadraticFieldExtensionBound :=
  FinitenessBranchBridge.adic_lift_extension (height_bridge_holds o)
theorem adic_lift_uniqueness (o : Hypotheses) : PureShimura2.hPowDiv2.QuotientGrowthBound :=
  FinitenessBranchBridge.adic_lift_uniqueness (height_bridge_holds o)
theorem weight_basis_eigen_relation (o : Hypotheses) : PureShimura2.hDivMulLe.BoundedThetaSetupExists :=
  FinitenessBranchBridge.weight_basis_eigen_relation (height_bridge_holds o)
theorem weight_basis_spanning (o : Hypotheses) : PureShimura2.hDivMulLe.HolomorphicDivision2 :=
  FinitenessBranchBridge.weight_basis_spanning (height_bridge_holds o)
theorem weight_basis_independent (o : Hypotheses) : PureShimura2.hDivMulLe.LinearProjectiveEmbedding :=
  FinitenessBranchBridge.weight_basis_independent (height_bridge_holds o)
theorem weight_basis_rational (o : Hypotheses) : PureShimura2.hDivMulLe.ProjectiveEmbeddingFromForms :=
  FinitenessBranchBridge.weight_basis_rational (height_bridge_holds o)
theorem model_valuation_lower_bound (o : Hypotheses) : PureShimura2.hLtMulDivSucc.ModelChartReductionBridge :=
  FinitenessBranchBridge.model_valuation_lower_bound (height_bridge_holds o)
theorem model_valuation_upper_bound (o : Hypotheses) : PureShimura2.hLtMulDivSucc.PrimeZeroLocusOpenDense :=
  FinitenessBranchBridge.model_valuation_upper_bound (height_bridge_holds o)
theorem model_unit_jacobian_minor (o : Hypotheses) : PureShimura2.hLtMulDivSucc.existsUnitJacobianMinor :=
  FinitenessBranchBridge.model_unit_jacobian_minor (height_bridge_holds o)
theorem bridge_filtration_step_input (o : Hypotheses) : PureShimura2.scaleFactor5.torsionLevelFromThreeBounds :=
  FinitenessBranchBridge.bridge_filtration_step_input (height_bridge_holds o)
theorem adapted_valuation_estimates4 (o : Hypotheses) : PureShimura2.N.AdaptedValuationEstimates :=
  FinitenessBranchBridge.adapted_valuation_estimates4 (height_bridge_holds o)
theorem theta_descent_galois_stable (o : Hypotheses) : PureShimura2.scaleFactor5.ConjugationDataLaws :=
  PureShimura2.scaleFactor5.ChartVectorFieldCalculus.conjugation_data_laws_hold (domain_automorphism_properties o) (n_side_input o) (adapted_valuation_estimates4 o)
theorem bridge_filtration_aux_input (o : Hypotheses) : PureShimura2.scaleFactor5.valuationModelCriterion :=
  FinitenessBranchBridge.bridge_filtration_aux_input (height_bridge_holds o)
theorem bridge_filtration_input (o : Hypotheses) : PureShimura2.scaleFactor5.ChartAnalyticityLaws :=
  FinitenessBranchBridge.bridge_filtration_input (height_bridge_holds o)
theorem entrywise_analytic_bridge (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.existsEquivariantMatrixForm :=
  FinitenessBranchBridge.entrywise_analytic_bridge (height_bridge_holds o)
theorem theta_descent_adapted_profile (o : Hypotheses) : PureShimura2.scaleFactor5.AdaptedProfileScheme :=
  PureShimura2.scaleFactor5.S.rankStructure (n_side_input o) (domain_automorphism_properties o) (projective_theta_image_invariance2 o) (canonical_heights_finiteness o) (entrywise_analytic_bridge o) (bridge_filtration_input o) (bridge_filtration_aux_input o) (bridge_filtration_step_input o)
theorem automorphic_closed_set_criterion2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AutomorphicClosedSetCriterion :=
  FinitenessBranchBridge.automorphic_closed_set_criterion2 (height_bridge_holds o)
theorem theta_descent_field_of_definition (o : Hypotheses) : PureShimura2.scaleFactor5.ModularAlgebraicityLaws :=
  PureShimura2.scaleFactor5.K.reduction_step2 (lie_comparison o) (lie_domain_fact o) (projective_theta_image_invariance2 o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (chart_bound_scale o) (component_bounds_transfer o) (automorphic_closed_set_criterion2 o)
theorem theta_descent_frobenius_map (o : Hypotheses) : PureShimura2.scaleFactor5.ValuationLowerBound2 :=
  PureShimura2.scaleFactor5.S.valuation_lower_bound_proof (n_side_input o) (domain_automorphism_properties o) (projective_theta_image_invariance2 o) (bridge_filtration_input o) (bridge_filtration_aux_input o) (theta_descent_adapted_profile o) (theta_descent_field_of_definition o)
theorem theta_descent_orbit_bound (o : Hypotheses) : PureShimura2.scaleFactor5.AlgebraicDerivativeBounds :=
  PureShimura2.scaleFactor5.LocalLiftData.twistedKillingForm
theorem theta_descent_degree_bound (o : Hypotheses) : PureShimura2.scaleFactor5.BoundedGenericLift2 :=
  PureShimura2.scaleFactor5.LocalLiftData.bounded_generic_lift_holds (n_side_input o) (theta_descent_orbit_bound o) (bridge_filtration_aux_input o) (theta_descent_galois_stable o)
theorem theta_descent_height_bound (o : Hypotheses) : PureShimura2.scaleFactor5.JetCorrespondenceRingLaws :=
  PureShimura2.scaleFactor5.JetCorrespondenceAlgebra.jet_correspondence_ring_laws
theorem theta_descent_level_bound (o : Hypotheses) : PureShimura2.scaleFactor5.factorization3 :=
  PureShimura2.scaleFactor5.MatrixAnalyticDerivatives.parameterFiber (domain_automorphism_properties o) (n_side_input o)
theorem theta_descent_transition_bounds (o : Hypotheses) : PureShimura2.scaleFactor5.ModelTransitionBounds :=
  PureShimura2.scaleFactor5.S.exists_bounded_algebraic_lift (n_side_input o) (domain_automorphism_properties o) (theta_descent_height_bound o) (bridge_filtration_aux_input o) (theta_descent_galois_stable o) (theta_descent_adapted_profile o) (bridge_filtration_input o) (theta_descent_level_bound o)
theorem bridge_level_input (o : Hypotheses) : PureShimura2.scaleFactor5.AlgebraicIdempotentExists :=
  FinitenessBranchBridge.bridge_level_input (height_bridge_holds o)
theorem bridge_level_aux_input (o : Hypotheses) : PureShimura2.scaleFactor5.CompactProjectionLaws :=
  FinitenessBranchBridge.bridge_level_aux_input (height_bridge_holds o)
theorem local_expansion_valuation (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.WeakSpecialTranscendenceBound :=
  FinitenessBranchBridge.local_expansion_valuation (height_bridge_holds o)
theorem theta_descent_conjugate_bound (o : Hypotheses) : PureShimura2.scaleFactor5.LocalImmersionStatement :=
  PureShimura2.scaleFactor5.S.etaOfScale (polynomial_perturbation_bounds o) (bridge_filtration_input o) (local_expansion_valuation o)
theorem theta_descent_reduction_step (o : Hypotheses) : PureShimura2.scaleFactor5.PolyGrowthCongruentIsUnipotent :=
  PureShimura2.scaleFactor5.Ab.unique_up_to_congruence (projective_theta_image_invariance2 o) (domain_automorphism_properties o) (bridge_filtration_step_input o) (theta_descent_galois_stable o) (bridge_level_aux_input o) (theta_descent_conjugate_bound o)
theorem theta_descent_integrality (o : Hypotheses) : PureShimura2.scaleFactor5.ContinuationAlongContractible :=
  PureShimura2.scaleFactor5.Ab.final_theorem_of_inputs (theta_descent_galois_stable o) (projective_theta_image_invariance2 o) (degree_height_comparison o) (bridge_filtration_step_input o) (bridge_level_input o) (bridge_filtration_input o) (theta_descent_frobenius_map o) (theta_descent_degree_bound o) (theta_descent_reduction_step o)
theorem bridge_level_setup (o : Hypotheses) : PureShimura2.scaleFactor5.SpecialPointStructure2 :=
  FinitenessBranchBridge.bridge_level_setup (height_bridge_holds o)
theorem theta_descent_norm_bound (o : Hypotheses) : PureShimura2.scaleFactor5.TraceBallsContractibleAndCovering :=
  PureShimura2.scaleFactor5.ContractibleTraceBalls.trace_balls_contractible_covering (bridge_level_setup o)
theorem theta_descent_index_bound (o : Hypotheses) : PureShimura2.scaleFactor5.TraceBallProperties :=
  PureShimura2.scaleFactor5.ContractibleTraceBalls.domain_property_of_invariance (projective_theta_image_invariance2 o)
theorem theta_descent_nested_statement (o : Hypotheses) : PureShimura2.scaleFactor5.RationalProjection2.spanCondition :=
  FinitenessBranchBridge.theta_descent_nested_statement (height_bridge_holds o)
theorem theta_descent_good_prime (o : Hypotheses) : PureShimura2.scaleFactor5.CommutationCriterion :=
  PureShimura2.scaleFactor5.CayleyChart.perm_apply_eq_of_fixes_torsion
theorem theta_descent_coefficient_bound (o : Hypotheses) : PureShimura2.scaleFactor5.TraceAlgebraExtension :=
  PureShimura2.scaleFactor5.ThresholdObstructionExclusion.no_obstruction_beyond_threshold
theorem theta_descent_valuation_bound (o : Hypotheses) : PureShimura2.scaleFactor5.LiftingStatement3 :=
  PureShimura2.scaleFactor5.ProjectionAlgebra.mem_intertwiner_iff (bridge_level_setup o) (theta_descent_coefficient_bound o)
theorem theta_descent_unramified (o : Hypotheses) : PureShimura2.scaleFactor5.existsGoodWronskianScalar :=
  PureShimura2.scaleFactor5.S.lam (bridge_filtration_input o) (theta_descent_galois_stable o) (bridge_level_input o) (theta_descent_adapted_profile o) (theta_descent_frobenius_map o) (theta_descent_degree_bound o) (theta_descent_transition_bounds o) (theta_descent_reduction_step o)
theorem theta_descent_stabilizer_bound (o : Hypotheses) : PureShimura2.scaleFactor5.powerSumNonvanishing :=
  PureShimura2.scaleFactor5.PowerInjectivity.pow
theorem scale_factor_fact (o : Hypotheses) : PureShimura2.scaleFactor5.LocalChartsExist :=
  FinitenessBranchBridge.scale_factor_fact (height_bridge_holds o)
theorem theta_descent_torsion_bound (o : Hypotheses) : PureShimura2.scaleFactor5.IsogenyImageLevelCompatibility :=
  PureShimura2.scaleFactor5.RationalProjection2.mul_eq_smul_one_of_reverse (polynomial_perturbation_bounds o) (projective_theta_image_invariance2 o) (theta_descent_nested_statement o) (theta_descent_stabilizer_bound o) (bridge_level_input o) (bridge_level_aux_input o) (scale_factor_fact o) (theta_descent_galois_stable o)
theorem theta_descent_compatibility (o : Hypotheses) : PureShimura2.scaleFactor5.discLiftingCriterion :=
  PureShimura2.scaleFactor5.DominatesLogIterates.hGlb (projective_theta_image_invariance2 o) (bridge_filtration_step_input o) (theta_descent_galois_stable o) (bridge_level_aux_input o) (bridge_filtration_input o) (theta_descent_field_of_definition o) (theta_descent_reduction_step o) (theta_descent_integrality o) (theta_descent_norm_bound o) (bridge_level_setup o) (theta_descent_unramified o) (theta_descent_torsion_bound o)
theorem theta_descent_nested_variant (o : Hypotheses) : PureShimura2.scaleFactor5.DominatesLogIterates.PointCountHypotheses :=
  ⟨(projective_theta_image_invariance2 o), (bridge_filtration_step_input o), (theta_descent_galois_stable o), (bridge_level_aux_input o), (bridge_filtration_input o), (theta_descent_field_of_definition o), (theta_descent_reduction_step o), (theta_descent_integrality o), (theta_descent_norm_bound o), (bridge_level_setup o)⟩
theorem theta_base_with_divisible_weight (o : Hypotheses) : PureShimura2.EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.ThetaBaseWithDivisibleWeight :=
  FinitenessBranchBridge.theta_base_with_divisible_weight (height_bridge_holds o)
theorem theta_descent_final_bound (o : Hypotheses) : PureShimura2.scaleFactor5.IntertwinerEntryBound :=
  PureShimura2.scaleFactor5.IntertwinerBoundFromModularData.standardProductBasis (theta_base_with_divisible_weight o)
theorem theta_descent_level_transport (o : Hypotheses) : PureShimura2.scaleFactor5.LevelTransport :=
  PureShimura2.scaleFactor5.DominatesLogIterates.hkReal (theta_descent_nested_variant o) (canonical_heights_finiteness o) (component_bounds_transfer o) (theta_descent_final_bound o) (theta_descent_compatibility o)
theorem scale_factor_bound (o : Hypotheses) : PureShimura2.scaleFactor5.GenusTransferExists :=
  FinitenessBranchBridge.scale_factor_bound (height_bridge_holds o)
theorem core_torsion_values_satisfied (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.everyAtom.RestIndex :=
  ⟨(projective_theta_image_invariance2 o), (degree_height_comparison o), (has_permutation_expansion o), (peaking_approximation_hypothesis o), (entrywise_analytic_degree_bound o), (entrywise_analytic_n_side o), (side_factor_family o), (entrywise_analytic_embedding_criterion o), (finitely_generated_from_family o), (n_side_input o), (domain_automorphism_properties o), (chart_bound_scale o), (defining_matrix_height_bound3 o), (finiteness_z_branch_statement o), (lie_comparison o), (lie_domain_fact o), (base_frame_input o), (canonical_heights_finiteness o), (algebraic_integer_galois2 o), (polynomial_perturbation_bounds o), (finiteness_input_fact2 o), (lie_domain_transport_by_isomorphism o), (special_point_countability_and_density o), (finite_translates_meeting_reduced_set o), (finitely_generated_base o), (adapted_polynomial_basis2 o), (local_height_bound_from_regularity2 o), (local_expansion_product o), (numerical_bounds2 o), (component_bounds_transfer o), (side_family_kernel_input o), (adic_lift_paired_flag_transfer o), (adic_lift_extension o), (adic_lift_uniqueness o), (weight_basis_eigen_relation o), (weight_basis_spanning o), (weight_basis_independent o), (weight_basis_rational o), (model_valuation_lower_bound o), (model_valuation_upper_bound o), (model_unit_jacobian_minor o), (bridge_filtration_step_input o), (theta_descent_galois_stable o), (bridge_filtration_aux_input o), (bridge_filtration_input o), (theta_descent_adapted_profile o), (theta_descent_frobenius_map o), (theta_descent_degree_bound o), (theta_descent_transition_bounds o), (theta_descent_integrality o), (theta_descent_norm_bound o), (theta_descent_index_bound o), (theta_descent_nested_statement o), (theta_descent_reduction_step o), (bridge_level_input o), (bridge_level_aux_input o), (bridge_level_setup o), (theta_descent_good_prime o), (theta_descent_valuation_bound o), (theta_descent_compatibility o), (theta_descent_level_transport o), (scale_factor_fact o), (scale_factor_bound o)⟩
theorem jacobian_transfer (o : Hypotheses) : Siegel2.AnalyticRigidity :=
  FinitenessBranchBridge.jacobian_transfer (height_bridge_holds o)
theorem scheme_setting_applied (o : Hypotheses) : Siegel2.AlgebraicLocusFromLocalCharts :=
  FinitenessBranchBridge.scheme_setting_applied (height_bridge_holds o)
theorem preliminary_consequence_input (o : Hypotheses) : Siegel2.AdaptedPolynomialBasis :=
  FinitenessBranchBridge.preliminary_consequence_input (height_bridge_holds o)
theorem integral_descent_base_case (o : Hypotheses) : PureShimuraBounds2.Ackermann2.uniformSiegelLevelEstimates :=
  PureShimuraBounds2.J.hTagSpec
theorem estimates_lower_branch (o : Hypotheses) : PureShimura2.E.GlobalSections2 :=
  FinitenessBranchBridge.estimates_lower_branch (height_bridge_holds o)
theorem estimates_upper_branch (o : Hypotheses) : PureShimura2.E.ArithmeticElementsLiftToSiegel :=
  FinitenessBranchBridge.estimates_upper_branch (height_bridge_holds o)
theorem bounded_symplectic_diagonalization3 (o : Hypotheses) : PureShimura2.LinearGroup.BoundedSymplecticDiagonalization :=
  FinitenessBranchBridge.bounded_symplectic_diagonalization3 (height_bridge_holds o)
theorem aux_generator_input_fact (o : Hypotheses) : PureShimura2.LinearGroup.WronskianNonvanishing :=
  FinitenessBranchBridge.aux_generator_input_fact (height_bridge_holds o)
theorem auxiliary_norm_comparison (o : Hypotheses) : PureShimura2.FiniteGrowthAlgebra.invariantSubspaceClosed :=
  FinitenessBranchBridge.auxiliary_norm_comparison (height_bridge_holds o)
theorem height_submodule_estimate (o : Hypotheses) : PureShimura2.heightSubmodule.AuxiliaryPolynomialExistence4 :=
  FinitenessBranchBridge.height_submodule_estimate (height_bridge_holds o)
theorem height_auxiliary_statement (o : Hypotheses) : PureShimura2.H.FiniteSiegelCellCover :=
  FinitenessBranchBridge.height_auxiliary_statement (height_bridge_holds o)
theorem analytic_frame_coordinates (o : Hypotheses) : PureShimura2.Lie.AnalyticFrameCoordinates :=
  FinitenessBranchBridge.analytic_frame_coordinates (height_bridge_holds o)
theorem binary_polynomial_degree_bound (o : Hypotheses) : PureShimura2.BinaryPolynomial2.WeylCompleteReducibility :=
  FinitenessBranchBridge.binary_polynomial_degree_bound (height_bridge_holds o)
theorem finiteness_branch_statement (o : Hypotheses) : PureShimura2.UniformGenusBound :=
  FinitenessBranchBridge.finiteness_branch_statement (height_bridge_holds o)
theorem local_expansion_closure_lemma2 (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.LocalWeakSpecialCharts :=
  FinitenessBranchBridge.local_expansion_closure_lemma2 (height_bridge_holds o)
theorem bounded_representatives (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.boundedRepresentatives :=
  FinitenessBranchBridge.bounded_representatives (height_bridge_holds o)
theorem ratio_integrality_input (o : Hypotheses) : PureShimura2.Z.BoundedQuotientIntegralOver :=
  FinitenessBranchBridge.ratio_integrality_input (height_bridge_holds o)
theorem z_adapted_profile_scheme (o : Hypotheses) : PureShimura2.Z.AdaptedProfileScheme :=
  FinitenessBranchBridge.z_adapted_profile_scheme (height_bridge_holds o)
theorem core_auxiliary_count_bound (o : Hypotheses) : PureShimuraBounds2.CoreInputAssembly.QuasiperiodicLift :=
  PureShimuraBounds2.CoreInputAssembly.core_conclusion_of_finiteness_inputs (aux_index_holds o) (jacobian_transfer o) (scheme_setting_applied o) (prelim_auxiliary_hypothesis o) (preliminary_consequence_input o) (integral_descent_base_case o) (entrywise_analytic_embedding_criterion o) (entrywise_analytic_degree_bound o) (projective_theta_image_invariance2 o) (finitely_generated_from_family o) (degree_height_comparison o) (entrywise_analytic_n_side o) (side_factor_family o) (chart_bound_scale o) (defining_matrix_height_bound3 o) (finitely_generated_base o) (estimates_lower_branch o) (estimates_upper_branch o) (finite_translates_meeting_reduced_set o) (polynomial_perturbation_bounds o) (canonical_heights_finiteness o) (bounded_symplectic_diagonalization3 o) (aux_generator_input_fact o) (auxiliary_norm_comparison o) (height_submodule_estimate o) (height_auxiliary_statement o) (lie_domain_fact o) (analytic_frame_coordinates o) (lie_comparison o) (domain_automorphism_properties o) (n_side_input o) (binary_polynomial_degree_bound o) (adapted_polynomial_basis2 o) (finiteness_branch_statement o) (local_expansion_closure_lemma2 o) (bounded_representatives o) (local_height_bound_from_regularity2 o) (local_expansion_valuation o) (ratio_integrality_input o) (z_adapted_profile_scheme o)
theorem bridge_chart_premise (o : Hypotheses) : HermitianTransfer.HermitianPointsHaveDomainLifts :=
  FinitenessBranchBridge.bridge_chart_premise (height_bridge_holds o)
theorem bridge_transfer_premise (o : Hypotheses) : PureShimura2.Lie.PeriodRepresentationOfChartBounds :=
  FinitenessBranchBridge.bridge_transfer_premise (height_bridge_holds o)
theorem finiteness_lie_base_input (o : Hypotheses) : PureShimura2.Lie.MinusculeAbelianDichotomy :=
  FinitenessBranchBridge.finiteness_lie_base_input (height_bridge_holds o)
theorem finiteness_lie_bounded_weight (o : Hypotheses) : PureShimura2.Lie.boundedWeightRealization :=
  FinitenessBranchBridge.finiteness_lie_bounded_weight (height_bridge_holds o)
theorem frame_base_lie_identity (o : Hypotheses) : Frame2 6 0 fun F => PureShimuraBounds2.J.DominatesAckIterates 9 F :=
  fun F g l => PureShimuraBounds2.J.ground_dominates_ack_iterates (ground_iterated_scale g 0)
theorem frame_base_lie_normalization (o : Hypotheses) : Frame2 6 0 fun F => PureShimuraBounds2.LatticeExpressionJoinBound.GaloisAnnihilatorHeightBound F :=
  fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.ratio_scalar_descends (F := (hxPolar^[0] F)) ((frame_base_lie_identity o).at g l 0)
theorem frame_lie_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.tripleNormLimit F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.PeriodDomainPowers.hSignSq (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem frame_lie_transfer (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.frameCoordinateAndSubspaceBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedRootData.blockProjectionMatrix (F := (hxPolar^[1] F)) (G := (hxPolar (hxPolar^[1] F))) ⟨ground_iterated_scale g 1, fun _ => le_rfl⟩ ((frame_base_lie_normalization o).at g l 1) ((frame_lie_setup o).at g l 1)
theorem frame_lie_trace_step (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.jetRowReconstruction F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.jet_row_reconstruction_of_inputs (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem frame_lie_bracket_step (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.ConditionalRationalTorsionBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.FrameHeightCriterion.tor (F := (hxPolar^[1] F)) (G := (hxPolar (hxPolar^[1] F))) ⟨ground_iterated_scale g 1, fun _ => le_rfl⟩ ((frame_lie_setup o).at g l 1)
theorem frame_lie_closure_step (o : Hypotheses) : Frame2 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.boundedFullFrameExists F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedRootData.fix_advice (F := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) (base_frame_input o) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((frame_base_lie_normalization o).at g l 2) ((frame_lie_trace_step o).at g l 2) ((frame_lie_bracket_step o).at g l 2)
theorem frame_lie_weight_step (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldBounds3 F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2.number_field_bounds (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩ ((frame_base_lie_normalization o).at g l 0)
theorem frame_lie_span_step (o : Hypotheses) : Frame2 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.boundedAbelianWeightRepresentation F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedMatrixModels.shifted_power_root_bound (F := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((frame_lie_transfer o).at g l 2)
theorem frame_lie_dimension_step (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.PeriodRepresentationOfChartBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.PeriodRepBounds.cast_val_of_dvd (F := (hxPolar^[3] F)) (G := (hxPolar (hxPolar^[3] F))) ⟨ground_iterated_scale g 3, fun _ => le_rfl⟩ ((frame_lie_weight_step o).at g l 3) ((frame_lie_span_step o).at g l 3)
theorem frame_lie_normalizer_step (o : Hypotheses) : Frame2 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.boundedWeightRealization F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2.move (F := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((frame_lie_weight_step o).at g l 2) ((frame_lie_transfer o).at g l 2)
theorem frame_lie_center_step (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.RepresentationIdentities F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.PeriodDomainPowers.right_independent_of_basis_change (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem frame_lie_kernel_step (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.ResiduePowerLifting F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.KernelSpans.ext (F := (hxPolar^[1] F)) (G := (hxPolar (hxPolar^[1] F))) (height_bridge_frame_statement o) ⟨ground_iterated_scale g 1, fun _ => le_rfl⟩ ((frame_base_lie_normalization o).at g l 1) ((frame_lie_center_step o).at g l 1) ((frame_lie_weight_step o).at g l 1)
theorem frame_lie_image_step (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.boundedCommonFieldExtension F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra.hundred_le_lam (F := (hxPolar^[1] F)) (G := (hxPolar (hxPolar^[1] F))) ⟨ground_iterated_scale g 1, fun _ => le_rfl⟩ ((frame_lie_trace_step o).at g l 1)
theorem lie_frame_reduction_exists (o : Hypotheses) : PureShimura2.LieFrameReduction.MinusculeSetsNormalize :=
  PureShimura2.LieFrameReduction.T.selectorValue
theorem lie_frame_canonical_heights (o : Hypotheses) : PureShimura2.LieFrameReduction.CanonicalHeights2 :=
  PureShimura2.LieFrameReduction.affineLineGrading
theorem lie_frame_affine_image (o : Hypotheses) : PureShimura2.LieFrameReduction.EquationHeightBound :=
  PureShimura2.LT.A.cut2 (height_bridge_frame_statement o)
theorem lie_frame_dimension_drop (o : Hypotheses) : PureShimura2.LieFrameReduction.ValuationCenterCountBound :=
  PureShimura2.LT.A.lieCenter (height_bridge_frame_statement o)
theorem lie_frame_base_point (o : Hypotheses) : PureShimura2.LieFrameReduction.TermModelProperties :=
  PureShimura2.LieFrameReduction.S.derive_bound_from_cut (lie_frame_dimension_drop o) (lie_frame_affine_image o)
theorem lie_frame_nonempty_slice (o : Hypotheses) : PureShimura2.LieFrameReduction.ProjectorTraceCompatibility :=
  PureShimura2.LieFrameReduction.S.derive_paired_subspace_bound
theorem lie_frame_prime_to_p_torsion (o : Hypotheses) : PureShimura2.LieFrameReduction.PrimeToPTorsionGeneration :=
  PureShimura2.LieFrameReduction.S.gen
theorem frame_reduction_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedPointsAndRepresentations F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2.normalized_theta_chart_bounds (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem frame_reduction_transfer (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedConjugatorPairRanked F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2.liftArgumentPerm (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem frame_reduction_conclusion (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.RetractionForLocalCharts F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2.energy (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem number_field_integrality_bound (o : Hypotheses) : PureShimuraBounds2.LatticeExpressionJoinBound.BoundedFrameMatrixExists :=
  PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2.bounded_of_bounded_mul
theorem frame_integrality_assembly2 (o : Hypotheses) : Frame2 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedTermModelExists F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.LieFrameReduction.S.boundedTermModel_of_dominance (𝔉 := (hxPolar^[2] F)) (𝔊 := (hxPolar (hxPolar^[2] F))) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((frame_base_lie_normalization o).at g l 2) ((frame_lie_weight_step o).at g l 2) ((frame_lie_transfer o).at g l 2) (number_field_integrality_bound o) (lie_frame_canonical_heights o)
theorem frame_integrality_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedDescendedSections F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.TorsionRigidity.reindexRat (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩ ((frame_base_lie_normalization o).at g l 0)
theorem frame_integrality_transfer (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedSubdatumBasis F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.TransferLemmas.bounded_subdatum_basis (F := (hxPolar^[1] F)) (G := (hxPolar (hxPolar^[1] F))) ((frame_base_lie_normalization o).at g l 1) ⟨ground_iterated_scale g 1, fun _ => le_rfl⟩ ((frame_lie_setup o).at g l 1)
theorem frame_integrality_combination (o : Hypotheses) : Frame2 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedSubdatumReduction F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.LT.A.hbStep (Φ := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) (height_bridge_frame_statement o) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((frame_base_lie_normalization o).at g l 2) ((frame_lie_transfer o).at g l 2) ((frame_integrality_transfer o).at g l 2)
theorem frame_integrality_base (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.HyperbolicityFromHeightBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.LieFrameReduction.S.hyperbolicity_from_height_bounds_dominated (𝔉 := (hxPolar^[0] F)) (𝔊 := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩ ((frame_base_lie_normalization o).at g l 0)
theorem frame_integrality_extension (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.positiveRepresentationTraceBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.LieFrameReduction.positive_trace_bounds_of_ingredients (Φ := (hxPolar^[3] F)) (Ψ := (hxPolar (hxPolar^[3] F))) ⟨ground_iterated_scale g 3, fun _ => le_rfl⟩ (lie_frame_reduction_exists o) (lie_frame_canonical_heights o) (lie_frame_affine_image o) (lie_frame_base_point o) (lie_frame_nonempty_slice o) (lie_frame_prime_to_p_torsion o) ((frame_lie_transfer o).at g l 3) ((frame_lie_normalizer_step o).at g l 3) ((frame_reduction_setup o).at g l 3) ((frame_reduction_transfer o).at g l 3) ((frame_reduction_conclusion o).at g l 3) ((frame_integrality_assembly2 o).at g l 3) ((frame_integrality_setup o).at g l 3) ((frame_integrality_combination o).at g l 3) ((frame_integrality_base o).at g l 3)
theorem frame_integrality_conclusion (o : Hypotheses) : Frame2 6 (1 + 4) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.PeriodRepresentationBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.period_rep_bounds_of_inputs (F := (hxPolar^[4] F)) (G := (hxPolar (hxPolar^[4] F))) ⟨ground_iterated_scale g 4, fun _ => le_rfl⟩ (coeff_norm_holds o) (bridge_chart_premise o) (lie_comparison o) (bridge_transfer_premise o) (finiteness_lie_base_input o) (finiteness_lie_bounded_weight o) ((frame_lie_transfer o).at g l 4) ((frame_lie_closure_step o).at g l 4) ((frame_lie_dimension_step o).at g l 4) ((frame_lie_normalizer_step o).at g l 4) ((frame_lie_kernel_step o).at g l 4) ((frame_lie_image_step o).at g l 4) ((frame_integrality_extension o).at g l 4)
theorem frame_integrality_large_shift (o : Hypotheses) : Frame2 6 (784 + 5) fun F => PureShimuraBounds2.hBetaLe5.BoundedPeriodDichotomy F :=
  .intStep 784 (fun G => (hxPolar^[784] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.CoreInputAssembly.torsion_bound_of_integrality_input (core_auxiliary_count_bound o) (hxPolar^[5] F) (ground_iterated_scale g 5) ((frame_integrality_conclusion o).at g l 5)
theorem integral_descent_inductive_step (o : Hypotheses) : PureShimuraBounds2.Ackermann2.torsionTransferFromPeriodEstimates :=
  PureShimuraBounds2.Ackermann2.torsion_transfer_of_domain_lifts (bridge_chart_premise o)
theorem b_galois_orbit_bound (o : Hypotheses) : PureShimuraBounds2.B.DiagonalTorsionFromInverse :=
  PureShimuraBounds2.B.HeightLinearAlgebra.main_statement_of_component_inputs
theorem galois_annihilator_height_bound4 (o : Hypotheses) : PureShimuraBounds2.B.GaloisAnnihilatorHeightBound :=
  PureShimuraBounds2.B.HeightLinearAlgebra.ratio_scalar_descends
theorem b_galois_orbit_bound_consequence (o : Hypotheses) : PureShimuraBounds2.B.BoundedDiagonalTorsion :=
  (b_galois_orbit_bound o) (galois_annihilator_height_bound4 o)
theorem b_degree_comparison (o : Hypotheses) : PureShimuraBounds2.B.WiringFromInputs :=
  PureShimuraBounds2.B.wiring_construction (bridge_chart_premise o)
theorem b_degree_comparison_consequence (o : Hypotheses) : PureShimuraBounds2.B.BoundedWiringExists :=
  (b_degree_comparison o) (galois_annihilator_height_bound4 o) (b_galois_orbit_bound_consequence o)
theorem b_index_comparison (o : Hypotheses) : PureShimuraBounds2.B.ApproximableFromInverse :=
  PureShimuraBounds2.B.convex_on
theorem b_index_comparison_consequence (o : Hypotheses) : PureShimuraBounds2.B.ApproximableFromWiring :=
  (b_index_comparison o) (galois_annihilator_height_bound4 o)
theorem atypical_height_lower_bound (o : Hypotheses) : Siegel2.ExplicitReducedMetricBounds :=
  Siegel2.explicit_reduced_metric_bounds
theorem atypical_height_upper_bound (o : Hypotheses) : Siegel2.ExplicitIntegerTraceBound :=
  Siegel2.explicit_integer_entry_trace_bound
theorem b_lattice_index_bound (o : Hypotheses) : PureShimuraBounds2.B.LatticeIndexBound :=
  PureShimuraBounds2.B.IndexBound.defectIdeal (atypical_height_lower_bound o) (atypical_height_upper_bound o)
theorem adic_lift_continuation (o : Hypotheses) : PureShimura2.hPowDiv2.ComplexStructureAlgebraicBound :=
  FinitenessBranchBridge.adic_lift_continuation (height_bridge_holds o)
theorem b_finiteness_transfer (o : Hypotheses) : PureShimuraBounds2.B.ThetaCharacterExists :=
  PureShimura2.hPowDiv2.R.transfer_statement (side_family_kernel_input o) (adic_lift_continuation o)
theorem b_branch_reduction (o : Hypotheses) : PureShimuraBounds2.B.GradingLevelBounds :=
  PureShimura2.hPowDiv2.T.level_structure_assembly
theorem atypical_branch (o : Hypotheses) : Siegel2.ThetaBaseExistence :=
  FinitenessBranchBridge.atypical_branch (height_bridge_holds o)
theorem atypical_reduction (o : Hypotheses) : Siegel2.NormalizedThetaGaloisExistence :=
  FinitenessBranchBridge.atypical_reduction (height_bridge_holds o)
theorem explicit_tower_bound_holds (o : Hypotheses) : GrowthBounds.ExplicitProjectionEntryBound :=
  Siegel2.explicit_projection_entry_bound_proof (coeff_norm_holds o) (polynomial_perturbation_bounds2 o)
theorem dyadic_theta_dependence_bound (o : Hypotheses) : Siegel2.hErrorNonneg2.LieSizeExponentBound :=
  Siegel2.hErrorNonneg2.lie_size_exponent_bound (polynomial_perturbation_bounds2 o) (explicit_tower_bound_holds o)
theorem integral_descent_coefficient_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.thetaFieldBoundFromCommutingSpan :=
  PureShimura2.hPowDiv2.T.explicit_descent_assembly (atypical_branch o) (atypical_reduction o) (dyadic_theta_dependence_bound o)
theorem integral_descent_denominator_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.algebraicBoundFromFieldAndHeight :=
  PureShimuraBounds2.Ackermann2.algebraic_bound_of_degree_and_height
theorem adic_lift_analyticity (o : Hypotheses) : PureShimura2.hPowDiv2.CongruenceLiftOfLevel :=
  FinitenessBranchBridge.adic_lift_analyticity (height_bridge_holds o)
theorem integral_descent_height_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.coefficientNormByThetaPower :=
  PureShimura2.hPowDiv2.U.explicit_reduction_assembly (adapted_polynomial_basis2 o) (finiteness_branch_statement o) (adic_lift_analyticity o)
theorem bridge_frame_consequence (o : Hypotheses) : HermitianTransfer.DomainPointsHaveHermitianLifts :=
  FinitenessBranchBridge.bridge_frame_consequence (height_bridge_holds o)
theorem b_orbit_stabilizer_bound (o : Hypotheses) : PureShimuraBounds2.B.ThetaHeightBoundOfGeneratingSet :=
  PureShimuraBounds2.B.TorsionRigidity.den (coeff_norm_holds o) (local_uniformization2 o) (block_lie_products o) (dyadic_theta_dependence_bound o)
theorem integral_descent_norm_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.uniformCongruenceLiftBound :=
  PureShimuraBounds2.B.TorsionRigidity.torsion_rigidity_chain (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_estimates o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (bridge_frame_consequence o) (bridge_chart_premise o) (galois_annihilator_height_bound4 o) (b_orbit_stabilizer_bound o) (explicit_tower_bound_holds o)
theorem integral_descent_trace_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.MinimalSubspaceSpanBound :=
  PureShimuraBounds2.Ackermann2.bounded_integral_span_of_coords
theorem integral_descent_generator_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.DiscreteValueAndLogHeightBounds :=
  PureShimuraBounds2.Ackermann2.val (integral_descent_trace_bound o)
theorem frame_descent_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.hBetaLe5.ColumnsFromBoundedPeriods F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (integral_descent_inductive_step o) (b_galois_orbit_bound_consequence o) (b_degree_comparison_consequence o) (b_index_comparison_consequence o) (b_lattice_index_bound o) (b_finiteness_transfer o) (b_branch_reduction o) (integral_descent_base_case o) (integral_descent_coefficient_bound o) (integral_descent_denominator_bound o) (integral_descent_height_bound o) (integral_descent_norm_bound o) (integral_descent_generator_bound o) (hxPolar^[0] F) (ground_iterated_scale g 0)
theorem integral_descent_level_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.torsionBoundFromPeriodGeneration :=
  PureShimuraBounds2.Ackermann2.torsion_bound_from_period_generation
theorem integral_descent_combined_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.FiniteCosetRepresentatives :=
  PureShimuraBounds2.Ackermann2.bounded_coset_representatives
theorem valuation_matrix_lower_bound (o : Hypotheses) : PureShimuraBounds2.ValuationMatrixBounds.HasAckermannReduction :=
  PureShimuraBounds2.ValuationMatrixBounds.ackermann_reduction
theorem valuation_matrix_upper_bound (o : Hypotheses) : PureShimuraBounds2.ValuationMatrixBounds.ua_mem_univ :=
  PureShimuraBounds2.ValuationMatrixBounds.conjugate_entry_bound_holds
theorem frame_valuation_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.UniformDedekindZetaZeroFreeRegion F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.zeroFree_scale (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_valuation_transfer (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.valuationBounds3 F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.sizeBound_scale (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_valuation_combination (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.ValuationMatrixBounds.ArithmeticActionClosedSetCriterion F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ArithmeticClosedSetReduction (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) (valuation_matrix_lower_bound o) (valuation_matrix_upper_bound o) ((frame_valuation_setup o).at g l 1) ((frame_valuation_transfer o).at g l 1)
theorem frame_valuation_base (o : Hypotheses) : Frame2 6 0 fun F => PureShimuraBounds2.ValuationMatrixBounds.boundedSublattice F :=
  fun F g l => PureShimuraBounds2.ValuationMatrixBounds.cellBound_of_ground (G := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_valuation_conclusion (o : Hypotheses) : Frame2 6 (1 + 2) fun F => PureShimuraBounds2.AdaptedPolynomialBasis F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.LocalCoordinateBounds.reduce2 (F := (hxPolar^[2] F)) (ground_iterated_scale g 2) ((frame_valuation_combination o).at g l 2) ((frame_valuation_base o).at g l 2)
theorem integral_descent_final_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.periodGenerationFromReduction :=
  PureShimuraBounds2.Ackermann2.period_generation_from_reduction
theorem frame_descent_assembly (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.hBetaLe5.SubFamilyStable F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (integral_descent_final_bound o) (hxPolar^[3] F) (ground_iterated_scale g 3) ((frame_valuation_conclusion o).at g l 3) ((frame_lie_setup o).at g l 3)
theorem frame_descent_large_base (o : Hypotheses) : Frame2 6 (784 + 0) fun F => PureShimuraBounds2.Ackermann2.uniformSimpleDatumBound F :=
  .intStep 784 (fun G => (hxPolar^[784] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.CoreInputAssembly.coefficient_descent_at_iterated_scale (core_auxiliary_count_bound o) (hxPolar^[0] F) (ground_iterated_scale g 0)
theorem frame_descent_large_variant (o : Hypotheses) : Frame2 6 (784 + 0) fun F => PureShimuraBounds2.Ackermann2.uniformDimensionParameterBound F :=
  .intStep 784 (fun G => (hxPolar^[784] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.CoreInputAssembly.vertexSetoid (core_auxiliary_count_bound o) (hxPolar^[0] F) (ground_iterated_scale g 0)
theorem frame_descent_large_offset (o : Hypotheses) : Frame2 6 (1 + 784) fun F => PureShimuraBounds2.hBetaLe5.IrreducibleFormBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (integral_descent_level_bound o) (integral_descent_combined_bound o) (hxPolar^[784] F) (ground_iterated_scale g 784) ((frame_valuation_conclusion o).at g l 784) ((frame_descent_assembly o).at g l 784) ((frame_descent_large_base o).at g l 784) ((frame_descent_large_variant o).at g l 784)
theorem frame_descent_combination (o : Hypotheses) : Frame2 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedSimpleDecomposition F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra.bounded_simple_decomposition (F := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((frame_base_lie_normalization o).at g l 2) ((frame_lie_setup o).at g l 2) ((frame_integrality_transfer o).at g l 2)
theorem frame_descent_triple (o : Hypotheses) : Frame2 6 3 fun F => PureShimuraBounds2.hBetaLe5.BoundedIrreducibleDecomposition F :=
  fun F g l => PureShimuraBounds2.J.extract_field_and_map_witnesses (F := (hxPolar^[3] F)) ((frame_descent_combination o).at g l 3)
theorem frame_descent_shifted (o : Hypotheses) : Frame2 6 (9 + 789) fun F => PureShimuraBounds2.hBetaLe5.BoundedFormProperty F :=
  .intStep 9 (fun G => (hxPolar^[9] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.hBetaLe5.everyAtom.all (core_torsion_values_satisfied o) (F := (hxPolar^[789] F)) (ground_iterated_scale g 789) ((frame_integrality_large_shift o).at g l 789) ((frame_descent_setup o).at g l 789) ((frame_descent_large_offset o).at g l 789) ((frame_descent_assembly o).at g l 789) ((frame_descent_triple o).at g l 789) ((frame_valuation_conclusion o).at g l 789)
theorem frame_descent_extension (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.hBetaLe5.CongruenceLiftFixingCentralizer F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.hBetaLe5.MatrixSubspaceSizeProperties.exists_int_lift_of_reduction (F := (hxPolar^[3] F)) (ground_iterated_scale g 3) ((frame_valuation_conclusion o).at g l 3)
theorem frame_descent_far_shift (o : Hypotheses) : Frame2 6 (9 + 798) fun F => PureShimuraBounds2.existsAdmissibleThetaChoice F :=
  .intStep 9 (fun G => (hxPolar^[9] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.hBetaLe5.everyAtom.top (core_torsion_values_satisfied o) (F := (hxPolar^[798] F)) (ground_iterated_scale g 798) ((frame_descent_shifted o).at g l 798) ((frame_descent_triple o).at g l 798) ((frame_descent_extension o).at g l 798)
theorem core_implication_chain (o : Hypotheses) : PureShimuraBounds2.existsAdmissibleThetaChoice PureShimuraBounds2.hFirstFamily :=
  scheme_bound_of_iterated_base (frame_descent_far_shift o)
theorem frame_scheme_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.approxPoint F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.DomainPointBounds.hyPos (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_scheme_statement (o : Hypotheses) (S : PureShimura2.Scheme2) : Frame2 6 0 fun F => PureShimuraBounds2.ThetaChartSetup.AdmissibleSetupFromThetaData F S :=
  fun F g l => PureShimuraBounds2.ThetaChartSetup.admissible_setup_of_theta_bounds (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (hxPolar^[0] F) S
theorem height_size_lower_comparison (o : Hypotheses) : PureShimuraBounds2.HeightSizeComparisons.uniformFromCore :=
  PureShimuraBounds2.HeightSizeComparisons.everyAtom.top (height_bridge_holds o)
theorem height_size_upper_comparison (o : Hypotheses) : PureShimuraBounds2.HeightSizeComparisons.algebraicAdmissibleGrowth :=
  PureShimuraBounds2.HeightSizeComparisons.PolynomialFiberBounds.ack_growth_of_bounded_parameters
theorem bounded_wronskian_power_expansion2 (o : Hypotheses) : PureShimura2.FunctionalTranscendence.BoundedWronskianPowerExpansion :=
  FinitenessBranchBridge.bounded_wronskian_power_expansion2 (height_bridge_holds o)
theorem height_size_frame_coordinates (o : Hypotheses) : PureShimuraBounds2.HeightSizeComparisons.AnalyticFrameCoordinates :=
  PureShimuraBounds2.HeightSizeComparisons.hFLe3.left_supplement_of_base (n_side_input o) (domain_automorphism_properties o) (defining_matrix_height_bound3 o) (bounded_wronskian_power_expansion2 o) (bridge_filtration_step_input o)
theorem dense_period_subspace_is_top4 (o : Hypotheses) : PureShimuraBounds2.HeightSizeComparisons.DensePeriodSubspaceIsTop :=
  PureShimuraBounds2.HeightSizeComparisons.hFLe3.Comparison3 (scale_factor_fact o)
theorem theta_chart_existence (o : Hypotheses) : PureShimuraBounds2.ThetaChartSetup.ChartsFromBoundedThetaData :=
  PureShimuraBounds2.ThetaChartSetup.FieldInequalityAt.uniform_flag_bound_of_step (defining_matrix_height_bound3 o) (canonical_heights_finiteness o) (aux_generator_input_fact o) (height_size_frame_coordinates o) (dense_period_subspace_is_top4 o)
theorem frame_theta_chart_base (o : Hypotheses) : Frame2 6 0 fun F => PureShimuraBounds2.ThetaChartSetup.GeometryFromTransportAndInverse F :=
  fun F g l => PureShimuraBounds2.ThetaChartSetup.FrameCountingBounds.geometryFromTransportAndInverse_holds (hxPolar^[0] F)
theorem theta_chart_projected_transport (o : Hypotheses) : PureShimuraBounds2.ThetaChartSetup.ProjectedTransportBound :=
  PureShimuraBounds2.ThetaChartSetup.KillingFormTransport.exists_supported_translate_relation (lie_comparison o) (lie_domain_fact o)
theorem theta_chart_compatibility (o : Hypotheses) : PureShimuraBounds2.ThetaChartSetup.ExistsCommutingIdempotentInverse :=
  PureShimuraBounds2.HeightSizeComparisons.everyAtom.mid (height_bridge_holds o)
theorem frame_theta_chart_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.AnalyticDiscDistortionBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.LocalChart.comparisonBound_scale (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_theta_chart_transfer (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.PeriodCoordinateTopology F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.LocalChart.chartBound_scale (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_theta_chart_combination (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.HeightSizeComparisons.EffectiveDomainAndChartBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => ((frame_theta_chart_base o).at g l 1) (theta_chart_projected_transport o) (theta_chart_compatibility o) (ground_iterated_scale g 1) ((frame_theta_chart_setup o).at g l 1) ((frame_theta_chart_transfer o).at g l 1)
theorem frame_theta_chart_scheme (o : Hypotheses) (S : PureShimura2.Scheme2) : Frame2 6 0 fun F => PureShimuraBounds2.ThetaChartSetup.ThetaSetupFromQuantitativeBounds F S :=
  fun F g l => PureShimuraBounds2.ThetaChartSetup.FrameCountingBounds.bounded_theta_setup_of_estimates (hxPolar^[0] F) S
theorem theta_chart_cover (o : Hypotheses) : PureShimuraBounds2.ThetaChartSetup.CommonAlgebraicParameter :=
  PureShimuraBounds2.ThetaChartSetup.exists_common_algebraic_parameter
theorem theta_chart_refinement (o : Hypotheses) : PureShimuraBounds2.ThetaChartSetup.WronskianScaleLowerBound :=
  PureShimuraBounds2.ThetaChartSetup.wronskian_scale_lower_bound
theorem frame_theta_scheme_variant (o : Hypotheses) (S : PureShimura2.Scheme2) : Frame2 6 0 fun F => PureShimuraBounds2.ThetaChartSetup.WronskiansFromTorsionValues F S :=
  fun F g l => PureShimuraBounds2.ThetaChartSetup.wronskian_rep_of_torsion_bounds (canonical_heights_finiteness o) (aux_generator_input_fact o) (hxPolar^[0] F) S
theorem torsion_values_finite (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.HeightDominationReduction :=
  PureShimuraBounds2.hBetaLe5.IndexBound.height_domination_statement
theorem torsion_values_bounded_order (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.HeightDominationExtension :=
  (torsion_values_finite o) (finitely_generated_base o) (weight_basis_independent o)
theorem torsion_retraction_local_charts (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.RetractionForLocalCharts :=
  PureShimuraBounds2.hBetaLe5.PolynomialChartFunctions.energy (defining_matrix_height_bound3 o) (finiteness_z_branch_statement o)
theorem torsion_galois_annihilator_bound (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.GaloisAnnihilatorHeightBound :=
  PureShimuraBounds2.hBetaLe5.Morphism3.ratio_scalar_descends
theorem torsion_values_algebraic (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.CoordPolynomial.PointCountHypotheses :=
  ⟨(projective_theta_image_invariance2 o), (n_side_input o), (domain_automorphism_properties o), (bridge_filtration_step_input o), (theta_descent_galois_stable o), (bridge_filtration_aux_input o), (bridge_filtration_input o), (degree_height_comparison o), (component_bounds_transfer o), (theta_descent_adapted_profile o), (theta_descent_frobenius_map o), (theta_descent_degree_bound o), (theta_descent_transition_bounds o), (theta_descent_integrality o), (theta_descent_norm_bound o), (theta_descent_index_bound o), (theta_descent_nested_statement o), (adic_lift_extension o), (torsion_retraction_local_charts o), (torsion_galois_annihilator_bound o)⟩
theorem torsion_values_dense (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.LocalConstancyOfEigenfunction :=
  PureShimuraBounds2.hBetaLe5.CoordPolynomial.rigidity_from_chart_input (torsion_values_algebraic o) (scale_factor_fact o)
theorem torsion_values_orbit_property (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.WronskianPowerBounds.PointCountHypotheses :=
  ⟨(canonical_heights_finiteness o), (polynomial_perturbation_bounds o), (lie_domain_transport_by_isomorphism o), (special_point_countability_and_density o), (finitely_generated_base o), (local_height_bound_from_regularity2 o), (local_expansion_product o), (model_valuation_lower_bound o), (model_unit_jacobian_minor o), (adic_lift_uniqueness o), (bridge_filtration_input o), (torsion_values_bounded_order o), (torsion_values_dense o)⟩
theorem torsion_values_height_bound (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.ContractingStabilizerReduction :=
  PureShimuraBounds2.hBetaLe5.PolynomialChartFunctions.bounded_contracting_stabilizers
theorem torsion_values_level_bound (o : Hypotheses) : PureShimuraBounds2.hBetaLe5.BoundedContractingStabilizers (PureShimuraBounds2.A 20) :=
  (torsion_values_height_bound o) (base_frame_input o) (adic_lift_extension o)
theorem frame_torsion_base (o : Hypotheses) : Frame2 6 0 fun F => PureShimuraBounds2.hBetaLe5.BoundedWronskianPowerExpansion F :=
  fun F g l => PureShimuraBounds2.hBetaLe5.WronskianPowerBounds.bounded_wronskian_power_expansion (F := (hxPolar^[0] F)) (torsion_values_orbit_property o) (torsion_values_level_bound o) (ground_iterated_scale g 0)
theorem frame_torsion_large_shift (o : Hypotheses) : Frame2 6 798 fun F => PureShimuraBounds2.ThetaChartSetup.TorsionEmbeddingInputs F :=
  fun F g l => PureShimuraBounds2.J.paired_bounds_of_height_and_growth (canonical_heights_finiteness o) (F := (hxPolar^[798] F)) ((frame_descent_shifted o).at g l 798)
theorem frame_torsion_scheme (o : Hypotheses) (S : PureShimura2.Scheme2) : Frame2 6 0 fun F => PureShimuraBounds2.ThetaChartSetup.TorsionValuesFromExplicitBounds F S :=
  fun F g l => PureShimuraBounds2.ThetaChartSetup.val_of_cleared_denominator (hxPolar^[0] F) S
theorem frame_torsion_scheme_level (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 0) fun F => PureShimuraBounds2.ThetaChartSetup.DiscreteValueAndLogHeightBounds F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => ((frame_torsion_scheme o S).at g l 0) (ground_iterated_scale g 0) ((of_groundRelation n).at g l 0)
theorem frame_torsion_scheme_level_variant (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (2 + 798) fun F => PureShimuraBounds2.ThetaChartSetup.WronskianPowerRepresentation F S :=
  .intStep 2 (fun G => (hxPolar (hxPolar G))) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => ((frame_theta_scheme_variant o S).at g l 798) (ground_iterated_scale g 798) ((of_groundRelation n).at g l 798) ((frame_torsion_base o).at g l 798) ((frame_torsion_large_shift o).at g l 798) ((frame_torsion_scheme_level o S n).at g l 798)
theorem aux_generator_special_linear (o : Hypotheses) : PureShimura2.LinearGroup.SL :=
  FinitenessBranchBridge.aux_generator_special_linear (height_bridge_holds o)
theorem frame_torsion_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.ProjectiveThetaImageInvariance F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.compatibility_scale (F := (hxPolar^[0] F)) (projective_theta_image_invariance2 o) (ground_iterated_scale g 0)
theorem frame_torsion_transfer (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.uniformLevelPointsInCusps F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.BoundedEquationFamily.bounded_chart_cover_of_growth (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_torsion_combination (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.ValuationMatrixBounds.ThetaModularProducts F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3.cusp_of_orders_11223 (F := (hxPolar^[3] F)) (ground_iterated_scale g 3) ((frame_valuation_conclusion o).at g l 3) ((frame_torsion_transfer o).at g l 3)
theorem frame_torsion_reduction (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.scaleFactor5 F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.CuspNeighborhoods.dist_sq_le_of_segment (projective_theta_image_invariance2 o) (side_factor_family o) (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_torsion_extension (o : Hypotheses) : Frame2 6 (1 + 4) fun F => PureShimuraBounds2.ValuationMatrixBounds.growthEstimate2 F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ExponentialChartBounds.tagCoordMap (F := (hxPolar^[4] F)) (domain_automorphism_properties o) (projective_theta_image_invariance2 o) (side_factor_family o) (ground_iterated_scale g 4) ((frame_torsion_combination o).at g l 4) ((frame_torsion_reduction o).at g l 4) ((frame_torsion_setup o).at g l 4)
theorem frame_torsion_conclusion (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.IsSpecialPoint F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.DomainPointBounds.genericFiberMap (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem core_lattice_reduction_step (o : Hypotheses) : PureShimuraBounds2.EffectiveBounds3.uniformDimensionWitnessBound2 :=
  PureShimuraBounds2.EffectiveBounds3.EquivariantExponentBounds.finite_doubleCosets_of_bound (height_bridge_frame_statement o)
theorem core_volume_comparison (o : Hypotheses) : PureShimuraBounds2.EffectiveStabilizerBounds.uniformPointStabilizerBound :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.uniform_point_stabilizer_explicit
theorem frame_volume_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.uniformPointStabilizerBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.stabilizer_bound_iterated (F := (hxPolar^[0] F)) (core_lattice_reduction_step o) (core_volume_comparison o) (ground_iterated_scale g 0)
theorem frame_volume_transfer (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.ValuationMatrixBounds.LocalModels F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.LocalMatrixProducts.supportFiltration (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((frame_volume_setup o).at g l 1)
theorem frame_volume_extension (o : Hypotheses) : Frame2 6 (1 + 5) fun F => PureShimuraBounds2.ValuationMatrixBounds.boundedPointVanishingCriterion F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.HolomorphicGrowth.growthBound_scale (F := (hxPolar^[5] F)) (ground_iterated_scale g 5) ((frame_torsion_extension o).at g l 5) ((frame_theta_chart_transfer o).at g l 5) ((frame_volume_transfer o).at g l 5)
theorem scheme_level_volume_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 6) fun F => PureShimuraBounds2.ValuationMatrixBounds.HolomorphicCoordinateHeightComparison F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.HomogeneousApprox.composeLeft (F := (hxPolar^[6] F)) (S := S) (ground_iterated_scale g 6) ((of_groundRelation n).at g l 6) ((frame_torsion_conclusion o).at g l 6) ((frame_volume_extension o).at g l 6) ((frame_theta_chart_transfer o).at g l 6)
theorem scheme_level_degree_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 7) fun F => PureShimuraBounds2.ValuationMatrixBounds.ProjectiveHeightLaws F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.TransformedThetaBounds.height_properties_of_number_field_eq (projective_theta_image_invariance2 o) (aux_generator_special_linear o) (height_submodule_estimate o) (F := (hxPolar^[7] F)) (S := S) (ground_iterated_scale g 7) ((frame_valuation_conclusion o).at g l 7) ((frame_torsion_setup o).at g l 7) ((frame_torsion_extension o).at g l 7) ((scheme_level_volume_bound o S n).at g l 7)
theorem scheme_level_height_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 8) fun F => PureShimuraBounds2.ValuationMatrixBounds.FrameDeterminantBounds F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3.nu2 (F := (hxPolar^[8] F)) (S := S) (projective_theta_image_invariance2 o) (ground_iterated_scale g 8) ((of_groundRelation n).at g l 8) ((scheme_level_degree_bound o S n).at g l 8) ((frame_volume_extension o).at g l 8) ((frame_torsion_combination o).at g l 8) ((frame_torsion_reduction o).at g l 8) ((frame_torsion_setup o).at g l 8) ((frame_valuation_transfer o).at g l 8)
theorem height_final_input (o : Hypotheses) : PureShimura2.H.ThetaRatioExponentialBounds :=
  FinitenessBranchBridge.height_final_input (height_bridge_holds o)
theorem z_branch_reduction (o : Hypotheses) : PureShimura2.Z.ThetaDecayBeatsPolynomial :=
  PureShimura2.Z.Lower.normalization_scale (height_final_input o) (projective_theta_image_invariance2 o)
theorem scheme_level_orbit_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 9) fun F => PureShimuraBounds2.ValuationMatrixBounds.DimensionUltraproduct F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ExponentialChartBounds.up (F := (hxPolar^[9] F)) (S := S) (domain_automorphism_properties o) (projective_theta_image_invariance2 o) (side_factor_family o) (ground_iterated_scale g 9) (entrywise_analytic_embedding_criterion o) (z_branch_reduction o) ((of_groundRelation n).at g l 9) ((frame_torsion_combination o).at g l 9) ((frame_torsion_reduction o).at g l 9) ((scheme_level_height_bound o S n).at g l 9)
theorem scheme_level_index_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 10) fun F => PureShimuraBounds2.ValuationMatrixBounds.growthProp F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3.zero_add_shift_eq_mixed_add_zero (F := (hxPolar^[10] F)) (S := S) (ground_iterated_scale g 10) ((scheme_level_orbit_bound o S n).at g l 10)
theorem scheme_level_torsion_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 1) fun F => PureShimuraBounds2.ValuationMatrixBounds.existsUnitJacobianMinor F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ProjectiveJacobian.base_scale_input (defining_matrix_height_bound3 o) (finiteness_z_branch_statement o) (F := (hxPolar^[1] F)) (S := S) (ground_iterated_scale g 1) ((of_groundRelation n).at g l 1) ((frame_theta_chart_transfer o).at g l 1)
theorem height_growth_prop (o : Hypotheses) : PureShimura2.H.growthProp :=
  FinitenessBranchBridge.height_growth_prop (height_bridge_holds o)
theorem scheme_level_galois_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.HeightNormalization F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.PolynomialFiberBounds.ad_diagonal_mulVec_basis (F := (hxPolar^[0] F)) (S := S) (height_growth_prop o) (z_adapted_profile_scheme o) (height_final_input o) (ground_iterated_scale g 0) ((of_groundRelation n).at g l 0)
theorem frame_scheme_transfer (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.ValuationMatrixBounds.LinearDescentOfTrivialTorsionFiber F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ExponentialChartBounds.first_joint_of_inputs (F := (hxPolar^[1] F)) (domain_automorphism_properties o) (projective_theta_image_invariance2 o) (side_factor_family o) (ground_iterated_scale g 1) ((frame_torsion_reduction o).at g l 1)
theorem scheme_level_norm_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 9) fun F => PureShimuraBounds2.ValuationMatrixBounds.unitCombination F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.PolynomialFiberBounds.lo (F := (hxPolar^[9] F)) (S := S) (ground_iterated_scale g 9) ((of_groundRelation n).at g l 9) ((scheme_level_height_bound o S n).at g l 9) ((scheme_level_galois_bound o S n).at g l 9) ((frame_volume_extension o).at g l 9) ((frame_scheme_transfer o).at g l 9) ((frame_torsion_conclusion o).at g l 9) ((frame_torsion_combination o).at g l 9) ((frame_torsion_reduction o).at g l 9)
theorem scheme_level_trace_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 800) fun F => PureShimuraBounds2.ThetaChartSetup.BoundedThetaSetupExists F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => ((frame_theta_chart_scheme o S).at g l 800) (theta_chart_cover o) (theta_chart_refinement o) (ground_iterated_scale g 800) ((of_groundRelation n).at g l 800) ((frame_torsion_scheme_level_variant o S n).at g l 800) ((frame_theta_chart_combination o).at g l 800) ((frame_valuation_conclusion o).at g l 800) ((scheme_level_height_bound o S n).at g l 800) ((scheme_level_index_bound o S n).at g l 800) ((scheme_level_torsion_bound o S n).at g l 800) ((scheme_level_norm_bound o S n).at g l 800)
theorem scheme_level_count_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 801) fun F => PureShimuraBounds2.ArithmeticFormBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => ((frame_scheme_statement o S).at g l 801) (height_size_lower_comparison o) (height_size_upper_comparison o) (theta_chart_existence o) (scaled_pair_bound_of_family_equation.at g l 801) n.2 ((frame_theta_chart_combination o).at g l 801) ((scheme_level_trace_bound o S n).at g l 801) ((frame_valuation_conclusion o).at g l 801)
theorem theta_paired_row_product (o : Hypotheses) : ThetaMatrixArithmetic.pairedRowProduct :=
  FinitenessBranchBridge.theta_paired_row_product (height_bridge_holds o)
theorem energy_valuation_bounds (o : Hypotheses) : PureShimura2.F.SubvarietyBasicProperties :=
  FinitenessBranchBridge.energy_valuation_bounds (height_bridge_holds o)
theorem core_f_finiteness (o : Hypotheses) : PureShimuraBounds2.F.SpecialClosureSpec :=
  PureShimura2.PrimeFiltrationFamily.M.height_statement_of_inputs (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (theta_algebraicity_from_torsion o)
theorem level_three_special_set_description (o : Hypotheses) : PureShimura2.F.LevelThreeSpecialSetDescription :=
  FinitenessBranchBridge.level_three_special_set_description (height_bridge_holds o)
theorem aux_generator_matrix_fact (o : Hypotheses) : PureShimura2.LinearGroup.StepDescentProperty :=
  FinitenessBranchBridge.aux_generator_matrix_fact (height_bridge_holds o)
theorem integral_descent_torsion_level (o : Hypotheses) : PureShimuraBounds2.Ackermann2.torsionLevelFromDescentBounds :=
  PureShimura2.LinearGroup.CoordinateAgreement.torsion_level_from_descent (level_three_special_set_description o) (aux_generator_matrix_fact o)
theorem core_from_finiteness_branch (o : Hypotheses) : PureShimuraBounds2.torsionLevelOfIterate :=
  PureShimura2.LinearGroup.CoordinateAgreement.branch_witness_assembly (theta_paired_row_product o) (core_f_finiteness o) (integral_descent_torsion_level o)
theorem integral_descent_prime_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.kernelLevelFromProductAndThetaBounds :=
  PureShimura2.Top.MainReduction4.kernelLevel_proof
theorem integral_descent_discriminant_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.boundedProductDatum :=
  PureShimuraBounds2.Ackermann2.bounded_product_datum2
theorem integral_descent_unit_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.compatibleLiftFromProductBound :=
  PureShimura2.Top.ProductDatumLevels.compatibleLift_of_productBound (canonical_heights_finiteness o) (lie_domain_transport_by_isomorphism o) (integral_descent_trace_bound o) (integral_descent_discriminant_bound o)
theorem integral_descent_index_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.thetaLiftFromScaledPairs :=
  PureShimuraBounds2.Ackermann2.ThetaRatiosAndUnitValues.theta_lift_bound_of_scaled_pairs
theorem frame_integral_transfer (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.EigenvectorHeightBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.RootSpaces.weight_vector_bound_of_inputs (F := (hxPolar^[1] F)) (G := (hxPolar (hxPolar^[1] F))) ⟨ground_iterated_scale g 1, fun _ => le_rfl⟩ ((frame_base_lie_normalization o).at g l 1) ((frame_lie_trace_step o).at g l 1)
theorem frame_integral_combination (o : Hypotheses) : Frame2 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.boundedFrameRescaling F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.RootSpaces.rep (F := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((frame_integral_transfer o).at g l 2)
theorem frame_integral_extension (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.ChartStatements F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedMatrixModels.selectionMatrix (F := (hxPolar^[3] F)) (G := (hxPolar (hxPolar^[3] F))) (height_bridge_frame_statement o) ⟨ground_iterated_scale g 3, fun _ => le_rfl⟩ ((frame_lie_trace_step o).at g l 3) ((frame_integral_combination o).at g l 3)
theorem frame_integral_variant (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.NonabelianReduction F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedMatrixModels.matrix_model_of_lattice_and_rep_bounds (F := (hxPolar^[3] F)) (G := (hxPolar (hxPolar^[3] F))) ⟨ground_iterated_scale g 3, fun _ => le_rfl⟩ ((frame_base_lie_normalization o).at g l 3) ((frame_lie_trace_step o).at g l 3) ((frame_lie_weight_step o).at g l 3) ((frame_lie_span_step o).at g l 3)
theorem frame_integral_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedProductDatum F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.TransferLemmas.bounded_product_datum (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem frame_integral_conclusion (o : Hypotheses) : Frame2 6 (1 + 4) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.boundedAffineSubspaceLift F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.main_reduction_of_inputs (F := (hxPolar^[4] F)) (G := (hxPolar (hxPolar^[4] F))) ⟨ground_iterated_scale g 4, fun _ => le_rfl⟩ (lie_comparison o) (finiteness_lie_base_input o) (finiteness_lie_bounded_weight o) ((frame_lie_transfer o).at g l 4) ((frame_integral_extension o).at g l 4) ((frame_lie_closure_step o).at g l 4) ((frame_lie_normalizer_step o).at g l 4) ((frame_lie_kernel_step o).at g l 4) ((frame_integral_variant o).at g l 4) ((frame_descent_combination o).at g l 4) ((frame_integral_setup o).at g l 4) ((frame_lie_image_step o).at g l 4)
theorem integral_descent_closing_bound (o : Hypotheses) : PureShimuraBounds2.Ackermann2.reductionToFiniteFamilyBounds :=
  PureShimura2.LinearGroup.EffectiveHeightBounds4.cartan_embedding (polynomial_perturbation_bounds o)
theorem frame_integral_assembly (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.EffectiveBounds3.uniformReductionFamilyBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (integral_descent_closing_bound o) (hxPolar^[3] F) (ground_iterated_scale g 3) ((frame_valuation_conclusion o).at g l 3)
theorem k_index_lower_bound (o : Hypotheses) : PureShimuraBounds2.K.algebraicHeightProperties :=
  PureShimuraBounds2.K.EqualityExpansion.algebraic_height_properties
theorem k_index_upper_bound (o : Hypotheses) : PureShimuraBounds2.K.boundedPrimitiveElementStatement :=
  PureShimuraBounds2.K.AuxiliaryGaloisFields.bounded_primitive_element (k_index_lower_bound o)
theorem core_auxiliary_vanishing (o : Hypotheses) : PureShimuraBounds2.Setup6.traceDescentBounds :=
  PureShimuraBounds2.hTLarge2.core_bound_two_mul_sq
theorem explicit_tower_unipotent_growth (o : Hypotheses) : GrowthBounds.unipotentGrowth :=
  GrowthBounds.growth_at_twentieth_iterate
theorem explicit_tower_degree_bound (o : Hypotheses) : GrowthBounds.KernelAndDescentFromGrowthBounds :=
  PureShimuraBounds2.J.paired_tower_bounds_at_thirty
theorem explicit_tower_height_bound (o : Hypotheses) : GrowthBounds.ThetaRatioEquationsFromGrowthBounds :=
  PureShimuraBounds2.J.tower_equation_bound_at_eight
theorem explicit_tower_level_bound (o : Hypotheses) : GrowthBounds.algebraicRelationHeightBound :=
  GrowthBounds.J.htBound6
theorem dyadic_theta_transfer (o : Hypotheses) : Siegel2.hErrorNonneg2.PeriodMatrixStructure :=
  FinitenessBranchBridge.dyadic_theta_transfer (height_bridge_holds o)
theorem branch_auxiliary_statement (o : Hypotheses) : Siegel2.hErrorNonneg2.ValuationBoundStatement :=
  FinitenessBranchBridge.branch_auxiliary_statement (height_bridge_holds o)
theorem explicit_tower_descent_level (o : Hypotheses) : GrowthBounds.torsionLevelFromDescentBounds :=
  Siegel2.hErrorNonneg2.assemble_relation_input_bundle (dyadic_theta_transfer o) (branch_auxiliary_statement o)
theorem atypical_counting_bound (o : Hypotheses) : Siegel2.DerivedSubalgebraIndexBound :=
  Siegel2.derived_subalgebra_index_bound (coeff_norm_holds o) (atypical_estimates o) (polynomial_perturbation_bounds2 o)
theorem atypical_dimension_bound (o : Hypotheses) : Siegel2.ExplicitWeightedInverseBound :=
  Siegel2.explicit_inverse_weighted_estimate
theorem core_uniform_genus_bound (o : Hypotheses) : PureShimuraBounds2.UniformConstantBounds.UniformGenusBound :=
  PureShimuraBounds2.UniformConstantBounds.uniform_genus_bound_of_auxiliaries GrowthBounds.J.mem_admissible_iff (explicit_tower_unipotent_growth o) (explicit_tower_degree_bound o) (explicit_tower_height_bound o) (explicit_tower_level_bound o) (explicit_tower_descent_level o) (atypical_counting_bound o) (atypical_dimension_bound o) (atypical_height_lower_bound o) (atypical_height_upper_bound o)
theorem minimal_lie_domain_properties2 (o : Hypotheses) : Siegel2.MinimalLieDomainProperties :=
  FinitenessBranchBridge.minimal_lie_domain_properties2 (height_bridge_holds o)
theorem prelim_reduction_hypothesis (o : Hypotheses) : Siegel2.ReducedBoundProperties :=
  FinitenessBranchBridge.prelim_reduction_hypothesis (height_bridge_holds o)
theorem galois_inverse_commutant (o : Hypotheses) : Siegel2.GaloisInverseAndCommutantTransport :=
  FinitenessBranchBridge.galois_inverse_commutant (height_bridge_holds o)
theorem theta_standard_rational2 (o : Hypotheses) : Siegel2.hErrorNonneg2.ThetaStandardAndRational :=
  FinitenessBranchBridge.theta_standard_rational2 (height_bridge_holds o)
theorem theta_matrix_level_four_fixed (o : Hypotheses) : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed :=
  FinitenessBranchBridge.theta_matrix_level_four_fixed (height_bridge_holds o)
theorem bridge_domain_input (o : Hypotheses) : PureShimura2.GaloisTransportOfRealizations :=
  FinitenessBranchBridge.bridge_domain_input (height_bridge_holds o)
theorem aux_final_consequence (o : Hypotheses) : PureShimura2.StabilizerFixesCentralizerModLevel :=
  FinitenessBranchBridge.aux_final_consequence (height_bridge_holds o)
theorem aux_generator_bound (o : Hypotheses) : PureShimura2.LinearGroup.SelfCorrespondencePreservesLeafSpace :=
  FinitenessBranchBridge.aux_generator_bound (height_bridge_holds o)
theorem valuation_matrix_bounds3 (o : Hypotheses) : PureShimura2.LinearGroup.ValuationMatrixBounds :=
  FinitenessBranchBridge.valuation_matrix_bounds3 (height_bridge_holds o)
theorem integral_scaling_height_bound2 (o : Hypotheses) : PureShimura2.LinearGroup.IntegralScalingHeightBound :=
  FinitenessBranchBridge.integral_scaling_height_bound2 (height_bridge_holds o)
theorem aux_generator_base_input (o : Hypotheses) : PureShimura2.LinearGroup.FrobeniusNorm :=
  FinitenessBranchBridge.aux_generator_base_input (height_bridge_holds o)
theorem aux_generator_field (o : Hypotheses) : PureShimura2.LinearGroup.K :=
  FinitenessBranchBridge.aux_generator_field (height_bridge_holds o)
theorem minimal_lie_domain_galois_transport (o : Hypotheses) : PureShimura2.LinearGroup.MinimalLieDomainGaloisTransport :=
  FinitenessBranchBridge.minimal_lie_domain_galois_transport (height_bridge_holds o)
theorem paired_coordinates_cut_out_by_torsion (o : Hypotheses) : PureShimura2.LinearGroup.ProductCompatibility3 :=
  FinitenessBranchBridge.paired_coordinates_cut_out_by_torsion (height_bridge_holds o)
theorem bridge_chart_input (o : Hypotheses) : PureShimura2.LinearGroup.SiegelModelExists :=
  FinitenessBranchBridge.bridge_chart_input (height_bridge_holds o)
theorem bridge_chart_aux_input (o : Hypotheses) : PureShimura2.LinearGroup.GaloisConjugationStatement :=
  FinitenessBranchBridge.bridge_chart_aux_input (height_bridge_holds o)
theorem bridge_domain_premise (o : Hypotheses) : PureShimura2.LinearGroup.HasPermutationExpansion :=
  FinitenessBranchBridge.bridge_domain_premise (height_bridge_holds o)
theorem permutation_expansion_holds2 (o : Hypotheses) : PureShimura2.HasPermutationExpansion.galoisCompatibilityStatement :=
  PureShimura2.LinearGroup.ResidueSubspaceFamily.compatible_of_reduction (integral_scaling_height_bound2 o) (polynomial_perturbation_bounds o) (aux_generator_base_input o) (aux_generator_field o) (minimal_lie_domain_galois_transport o) (paired_coordinates_cut_out_by_torsion o) (bridge_chart_input o) (bridge_chart_aux_input o) (bridge_domain_premise o)
theorem binary_polynomial_coprime (o : Hypotheses) : PureShimura2.BinaryPolynomial2.CoordinateDenominatorBound :=
  PureShimura2.BinaryPolynomial2.padic_embedding_statement_holds
theorem bridge_frame_derived (o : Hypotheses) : PureShimura2.F.FieldEmbeddingTransfer :=
  FinitenessBranchBridge.bridge_frame_derived (height_bridge_holds o)
theorem bridge_orbit_input (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.TorsionReductionRigidity :=
  FinitenessBranchBridge.bridge_orbit_input (height_bridge_holds o)
theorem bridge_orbit_aux_input (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.FixingEndomorphismProperties :=
  FinitenessBranchBridge.bridge_orbit_aux_input (height_bridge_holds o)
theorem bridge_orbit_step_input (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds :=
  FinitenessBranchBridge.bridge_orbit_step_input (height_bridge_holds o)
theorem bridge_orbit_setup (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.unipotentGrowth :=
  FinitenessBranchBridge.bridge_orbit_setup (height_bridge_holds o)
theorem size_bound (o : Hypotheses) : PureShimura2.LinearGroup.hasSizeBound :=
  FinitenessBranchBridge.size_bound (height_bridge_holds o)
theorem binary_polynomial_resultant (o : Hypotheses) : PureShimura2.BinaryPolynomial2.EffectivePrimeBound.BoundedLocalDataPrimes :=
  PureShimura2.BinaryPolynomial2.EffectivePrimeBound.main_theorem8 (integral_scaling_height_bound2 o) (polynomial_perturbation_bounds o) (aux_generator_base_input o) (aux_generator_field o) (minimal_lie_domain_galois_transport o) (paired_coordinates_cut_out_by_torsion o) (size_bound o)
theorem scheme_binary_input (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.BinaryPolynomial2.ladicLieAlgebraFromInputs S :=
  PureShimura2.BinaryPolynomial2.EffectivePrimeBound.conditional_inputs_of_linear_hyp (binary_polynomial_coprime o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (special_point_countability_and_density o) (algebraic_integer_galois2 o) (bridge_frame_derived o) (aux_generator_base_input o) (valuation_matrix_bounds3 o) (bounded_symplectic_diagonalization3 o) (bridge_orbit_input o) (bridge_orbit_aux_input o) (bridge_orbit_step_input o) (bridge_orbit_setup o) (binary_polynomial_resultant o) S
theorem binary_jacobian_or_power_basis (o : Hypotheses) : PureShimura2.BinaryPolynomial2.LogarithmExistence :=
  PureShimura2.BinaryPolynomial2.padic_logVector_properties
theorem galois_transport_of_lie_domains (o : Hypotheses) : PureShimura2.GaloisTransportOfLieDomains :=
  FinitenessBranchBridge.galois_transport_of_lie_domains (height_bridge_holds o)
theorem bridge_domain_step_input (o : Hypotheses) : PureShimura2.GaloisTransportOfHomomorphisms :=
  FinitenessBranchBridge.bridge_domain_step_input (height_bridge_holds o)
theorem finiteness_top_aux_consequence (o : Hypotheses) : PureShimura2.Top.boundedAffineSubspaceLift :=
  FinitenessBranchBridge.finiteness_top_aux_consequence (height_bridge_holds o)
theorem bridge_orbit_premise (o : Hypotheses) : PureShimura2.hasTranslationInvariantSize.PlaceExistenceHypothesis :=
  FinitenessBranchBridge.bridge_orbit_premise (height_bridge_holds o)
theorem bridge_filtration_consequence (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.hasTranslationInvariantSize.EigenDecomposition S :=
  FinitenessBranchBridge.bridge_filtration_consequence (height_bridge_holds o) S
theorem scheme_binary_degree (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.BinaryPolynomial2.factorial_power_intertwined_mod_subgroup S :=
  PureShimura2.BinaryPolynomial2.A.twisted_minor_bound_holds (binary_jacobian_or_power_basis o) (binary_polynomial_coprime o) (valuation_matrix_bounds3 o) (bridge_orbit_premise o) (bridge_orbit_input o) (bridge_orbit_aux_input o) (bridge_orbit_step_input o) S (bridge_filtration_consequence o S)
theorem scheme_binary_height (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.BinaryPolynomial2.LadicLieAlgebraProperties S :=
  (scheme_binary_input o S) (binary_jacobian_or_power_basis o) (galois_transport_of_lie_domains o) (bridge_domain_step_input o) (aux_final_consequence o) (aux_generator_bound o) (finiteness_top_aux_consequence o) (scheme_binary_degree o S)
theorem number_field_height_props (o : Hypotheses) : PureShimura2.LinearGroup.ProjectiveHeightLaws :=
  FinitenessBranchBridge.number_field_height_props (height_bridge_holds o)
theorem scheme_binary_norm (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.BinaryPolynomial2.TorsionGenerationReduction S :=
  PureShimura2.BinaryPolynomial2.BoundedRepresentation.gen (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_branch o) (atypical_reduction o) (theta_standard_rational2 o) (theta_matrix_level_four_fixed o) (theta_paired_row_product o) (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (aux_generator_bound o) (number_field_height_props o) (bridge_domain_premise o) (bridge_chart_aux_input o) (bridge_orbit_step_input o) S
theorem binary_polynomial_eval_bound (o : Hypotheses) : PureShimura2.BinaryPolynomial2.TraceFormReductiveCriterionAlgClosed :=
  PureShimura2.BinaryPolynomial2.W.killing_derived_compl_center
theorem binary_polynomial_leading_coeff (o : Hypotheses) : PureShimura2.BinaryPolynomial2.CentralizerVanishingReduction :=
  PureShimura2.BinaryPolynomial2.W.centralizer_of_dense_specialization
theorem binary_polynomial_homogeneous (o : Hypotheses) : PureShimura2.BinaryPolynomial2.CartanConjugacy :=
  FinitenessBranchBridge.binary_polynomial_homogeneous (height_bridge_holds o)
theorem binary_polynomial_nonvanishing (o : Hypotheses) : PureShimura2.BinaryPolynomial2.CentralizerDichotomyReduction :=
  PureShimura2.BinaryPolynomial2.X.specializations_bound
theorem binary_polynomial_scaling (o : Hypotheses) : PureShimura2.BinaryPolynomial2.DenseSpecializationProperties :=
  PureShimura2.BinaryPolynomial2.W.faithful_representation_statement
theorem bridge_frame_bound (o : Hypotheses) : PureShimura2.Lie.CartanClassification :=
  FinitenessBranchBridge.bridge_frame_bound (height_bridge_holds o)
theorem bridge_transfer_input (o : Hypotheses) : PureShimura2.Lie.DefiningMatrixHeightBound :=
  FinitenessBranchBridge.bridge_transfer_input (height_bridge_holds o)
theorem binary_polynomial_composition (o : Hypotheses) : PureShimura2.BinaryPolynomial2.CentralizerRankDichotomy :=
  (binary_polynomial_nonvanishing o) (binary_polynomial_degree_bound o) (binary_polynomial_scaling o) (bridge_frame_bound o) (finiteness_lie_base_input o) (bridge_transfer_input o)
theorem binary_polynomial_iteration (o : Hypotheses) : PureShimura2.BinaryPolynomial2.UniformConjugationBound :=
  (binary_polynomial_leading_coeff o) (binary_polynomial_homogeneous o) (binary_polynomial_composition o)
theorem binary_polynomial_height (o : Hypotheses) : PureShimura2.BinaryPolynomial2.poincareSeriesConvergence :=
  PureShimura2.BinaryPolynomial2.IsAdStable.sum2 (height_bridge_frame_statement o)
theorem binary_polynomial_valuation (o : Hypotheses) : PureShimura2.BinaryPolynomial2.NormalizerConjugation :=
  PureShimura2.HasPermutationExpansion.real_ceiling_bound (binary_polynomial_degree_bound o) (height_bridge_frame_statement o) (polynomial_perturbation_bounds o) (finiteness_input_fact2 o)
theorem lattice_index_bound2 (o : Hypotheses) : Siegel2.LatticeIndexBound :=
  FinitenessBranchBridge.lattice_index_bound2 (height_bridge_holds o)
theorem main_theorem9 (o : Hypotheses) : Siegel2.torsionLevelFromThreeBounds :=
  FinitenessBranchBridge.main_theorem9 (height_bridge_holds o)
theorem binary_polynomial_reduction (o : Hypotheses) : PureShimura2.BinaryPolynomial2.ModPSpanWitness :=
  PureShimura2.HasPermutationExpansion.span_bounded_elements_eq_top (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (block_lie_products o) (lie_domain_transport_by_iso o) (lattice_index_bound2 o) (atypical_branch o) (atypical_reduction o) (main_theorem9 o) (theta_standard_rational2 o) (theta_matrix_level_four_fixed o) (theta_paired_row_product o)
theorem scheme_binary_reduction (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.SourceHypotheses.UnipotentClosureVanishing S :=
  FinitenessBranchBridge.scheme_binary_reduction (height_bridge_holds o) S
theorem scheme_binary_valuation (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.LAdicLieSpanContains S :=
  FinitenessBranchBridge.scheme_binary_valuation (height_bridge_holds o) S
theorem prelim_scaling_input (o : Hypotheses) : Siegel2.WeightedSlTwoNormEstimate :=
  FinitenessBranchBridge.prelim_scaling_input (height_bridge_holds o)
theorem reduced_metric_complex_bounds (o : Hypotheses) : Siegel2.placesFour :=
  FinitenessBranchBridge.reduced_metric_complex_bounds (height_bridge_holds o)
theorem prelim_reduction_input (o : Hypotheses) : Siegel2.TraceBoundedConjugatesInSet :=
  FinitenessBranchBridge.prelim_reduction_input (height_bridge_holds o)
theorem scheme_binary_iteration (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.BinaryPolynomial2.modelDescentFromInputs S :=
  PureShimura2.BinaryPolynomial2.everyAtom.exists_domain_genus_constant_le_A60 (height_bridge_frame_statement o) (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (preliminary_consequence_input o) (prelim_scaling_input o) (prelim_reduction_hypothesis o) (reduced_metric_complex_bounds o) (prelim_reduction_input o) (atypical_branch o) (atypical_reduction o) (galois_inverse_commutant o) (theta_standard_rational2 o) (theta_matrix_level_four_fixed o) (theta_paired_row_product o) (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (valuation_matrix_bounds3 o) (permutation_expansion_holds2 o) S
theorem binary_polynomial_discriminant (o : Hypotheses) : PureShimura2.BinaryPolynomial2.ChainPropagationBound :=
  PureShimura2.BinaryPolynomial2.traceForm_rational_comparison
theorem scheme_binary_discriminant (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.BinaryPolynomial2.ModelDescentOverBoundedField S :=
  (scheme_binary_iteration o S) (binary_polynomial_degree_bound o) (binary_polynomial_discriminant o) (bridge_domain_input o) (aux_generator_bound o)
theorem scheme_binary_conclusion (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.BinaryPolynomial2.PrimeToPTorsionGeneration S :=
  (scheme_binary_norm o S) (binary_polynomial_degree_bound o) (binary_polynomial_eval_bound o) (binary_polynomial_iteration o) (binary_jacobian_or_power_basis o) (binary_polynomial_coprime o) (binary_polynomial_height o) (binary_polynomial_valuation o) (binary_polynomial_reduction o) (bridge_domain_input o) (bridge_chart_input o) (scheme_binary_reduction o S) (scheme_binary_valuation o S) (scheme_binary_discriminant o S) (scheme_binary_height o S)
theorem bridge_reduction_input (o : Hypotheses) : PureShimura2.EffectiveLieBound.BoundedIndexNonvanishingSubgroup :=
  FinitenessBranchBridge.bridge_reduction_input (height_bridge_holds o)
theorem bridge_reduction_aux_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.SpectrumCardAlgebraic :=
  FinitenessBranchBridge.bridge_reduction_aux_input (height_bridge_holds o)
theorem bridge_reduction_premise (o : Hypotheses) : PureShimura2.EffectiveLieBound.UnipotentCriterion :=
  FinitenessBranchBridge.bridge_reduction_premise (height_bridge_holds o)
theorem bridge_reduction_step_input (o : Hypotheses) : PureShimura2.EffectiveLieBound.EffectiveBoundStatement :=
  FinitenessBranchBridge.bridge_reduction_step_input (height_bridge_holds o)
theorem bridge_reduction_setup (o : Hypotheses) : PureShimura2.EffectiveLieBound.NumberFieldGaloisIndex :=
  FinitenessBranchBridge.bridge_reduction_setup (height_bridge_holds o)
theorem bridge_reduction_estimate (o : Hypotheses) : PureShimura2.EffectiveLieBound.LocalAlignmentMatrices :=
  FinitenessBranchBridge.bridge_reduction_estimate (height_bridge_holds o)
theorem bridge_reduction_bound (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.LogarithmExistence :=
  FinitenessBranchBridge.bridge_reduction_bound (height_bridge_holds o)
theorem bridge_reduction_derived (o : Hypotheses) : PureShimura2.EffectiveLieBound.CentralIdempotentDecomposition :=
  FinitenessBranchBridge.bridge_reduction_derived (height_bridge_holds o)
theorem bridge_reduction_refined (o : Hypotheses) : PureShimura2.EffectiveLieBound.CentralizerSeparabilityBound :=
  FinitenessBranchBridge.bridge_reduction_refined (height_bridge_holds o)
theorem bridge_reduction_consequence (o : Hypotheses) : PureShimura2.EffectiveLieBound.CompatibleSystemsExist :=
  FinitenessBranchBridge.bridge_reduction_consequence (height_bridge_holds o)
theorem scheme_padic_comparison (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.GeometricPointStabilizers.Ext S :=
  FinitenessBranchBridge.scheme_padic_comparison (height_bridge_holds o) S
theorem scheme_core_transfer (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.UniformConstantBounds.QuasiperiodicLift S :=
  ⟨⟨(height_bridge_frame_statement o), ⟨(coeff_norm_holds o), ⟨(prelim_auxiliary_hypothesis o), ⟨(local_uniformization2 o), ⟨(polynomial_perturbation_bounds2 o), ⟨(energy_valuation_bounds2 o), ⟨(minimal_lie_domain_properties2 o), ⟨(block_lie_products o), ⟨(lie_domain_transport_by_iso o), ⟨(prelim_reduction_hypothesis o), ⟨(atypical_branch o), ⟨(atypical_reduction o), ⟨(galois_inverse_commutant o), ⟨(theta_standard_rational2 o), ⟨(theta_matrix_level_four_fixed o), (theta_paired_row_product o)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨(polynomial_perturbation_bounds o), ⟨(finiteness_input_fact2 o), ⟨(bridge_domain_input o), ⟨(aux_final_consequence o), ⟨(aux_generator_bound o), ⟨(valuation_matrix_bounds3 o), ⟨(permutation_expansion_holds2 o), ⟨(scheme_binary_height o S), (scheme_binary_conclusion o S)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨(bridge_reduction_input o), ⟨(bridge_reduction_aux_input o), ⟨(bridge_reduction_premise o), ⟨(fun _ => (bridge_reduction_step_input o)), ⟨(bridge_reduction_setup o), ⟨(bridge_reduction_estimate o), ⟨(bridge_reduction_bound o), ⟨(bridge_reduction_derived o), ⟨(bridge_reduction_refined o), ⟨(bridge_reduction_consequence o), (scheme_padic_comparison o S)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem frame_number_field_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.hTLarge2.jacobsonEtaleLiftsUnderLocalization F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.hTLarge2.localized_etale_lifts_of_growth (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem number_field_denominator_bound (o : Hypotheses) : PureShimuraBounds2.LatticeExpressionJoinBound.uniformPrimeForSubspacePoints :=
  PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra.exists_small_odd_prime
theorem frame_number_field_transfer (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.SpanCongruenceBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.PeriodDomainPowers.height_bound_of_growth_and_placement (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem frame_number_field_extension (o : Hypotheses) : Frame2 6 (1 + 4) fun F => PureShimuraBounds2.M.ChartStatements F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.zero_weight_witness_transfer (F := (hxPolar^[4] F)) (ground_iterated_scale g 4) ((frame_number_field_transfer o).at g l 4) ((frame_lie_bracket_step o).at g l 4) ((frame_integral_extension o).at g l 4)
theorem scheme_level_number_field (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 0 fun F => PureShimuraBounds2.M.ComplementaryIndex F S :=
  fun F g l => PureShimuraBounds2.M.norm_bound_of_explicit_inequalities (F := (hxPolar^[0] F)) (S := S) ((of_groundRelation n).at g l 0)
theorem bridge_level_step_input (o : Hypotheses) : PureShimura2.LinearGroup.CorrespondenceCommutesWithCentralizer :=
  FinitenessBranchBridge.bridge_level_step_input (height_bridge_holds o)
theorem reduction_specs_good_reduction (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.KummerInertiaRootGeneration :=
  PureShimura2.isBoundedMeasurable2.pairModel_property
theorem descent_reduction_specs (o : Hypotheses) : PureShimura2.Lattice3.isBoundedMeasurable2.KummerInertiaRootGeneration :=
  PureShimura2.Lattice3.IsRelated2.pairModel_property (reduction_specs_good_reduction o)
theorem frobenius_prime_to_p_torsion (o : Hypotheses) : PureShimura2.ModPFrobenius.PrimeToPTorsionGeneration :=
  PureShimura2.ModPFrobenius.residue_kernel_eq_ideal
theorem frobenius_eigenvalue_bound (o : Hypotheses) : PureShimura2.ModPFrobenius.GoodPointStatement :=
  PureShimura2.ModPFrobenius.P.inj (frobenius_prime_to_p_torsion o)
theorem descent_galois_invariance (o : Hypotheses) : PureShimura2.Lattice3.exists_adapted_valuation_of_chart :=
  PureShimura2.Lattice3.P.framework_mem_of_intertwine (frobenius_eigenvalue_bound o)
theorem descent_field_restriction (o : Hypotheses) : PureShimura2.Lattice3.exists_translate_compatible_reduction :=
  PureShimura2.Lattice3.P.exists_good_translate_holds
theorem descent_cocycle_trivial (o : Hypotheses) : PureShimura2.Lattice3.FrobeniusLiftingProperty :=
  PureShimura2.Lattice3.P.period_matrices_of_integral_pairing (frobenius_eigenvalue_bound o)
theorem descent_model_exists (o : Hypotheses) : PureShimura2.Lattice3.BoundedWeightEigenbasis :=
  PureShimura2.Lattice3.TorusWeightDecomposition.progression2
theorem frame_descent_reduction_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.M.AlgebraicIdempotentExists F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.IntegralityBoundReduction.algebraicIdempotentExists_of_groundRelation (F := (hxPolar^[0] F)) (bridge_level_aux_input o) (ground_iterated_scale g 0) ((frame_base_lie_normalization o).at g l 0)
theorem reduction_specs_smooth_model (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.LevelThreeActsFreely :=
  PureShimuraBounds2.M.CoordPolynomial.factorization_statement (height_bridge_holds o)
theorem reduction_specs_level_structure (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.explicitStabilizerConstants :=
  PureShimura2.isBoundedMeasurable2.linear_combination_not_torsion
theorem reduction_specs_unramified (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.ReductionTransferUnderTranslation :=
  PureShimura2.isBoundedMeasurable2.scaled_translate_of_good_reduction
theorem reduction_level_transport (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.LevelTransport :=
  PureShimura2.isBoundedMeasurable2.hkBound6
theorem reduction_specs_isogeny (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.ModelProjectionProperties :=
  PureShimura2.isBoundedMeasurable2.model_projection_properties
theorem frobenius_norm_bound2 (o : Hypotheses) : PureShimura2.FrobeniusNorm.ModularFormStatement :=
  PureShimuraBounds2.M.CoordPolynomial.base_frame_statement (height_bridge_holds o)
theorem frobenius_norm_multiplicative (o : Hypotheses) : PureShimura2.FrobeniusNorm.invariantIntegralityAtPrimes :=
  PureShimura2.FrobeniusNorm.B.invariant_integrality_holds
theorem reduction_specs_torsion_injective (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.ReductionMatchesSubfamily :=
  PureShimura2.FrobeniusNorm.B.chart_assembly_holds (frobenius_norm_bound2 o) (frobenius_norm_multiplicative o)
theorem reduction_bounded_weight_realization (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.boundedWeightRealization :=
  PureShimuraBounds2.M.CoordPolynomial.move_statement (height_bridge_holds o)
theorem reduction_specs_monodromy (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.SpecialPointsUniformResidues :=
  PureShimuraBounds2.M.CoordPolynomial.ramified_chain_conclusion (height_bridge_holds o)
theorem frobenius_norm_group_bound (o : Hypotheses) : PureShimura2.FrobeniusNorm.G.PointCountHypotheses :=
  PureShimuraBounds2.M.CoordPolynomial.point_count_hypotheses (height_bridge_holds o)
theorem frobenius_norm_degree (o : Hypotheses) : PureShimura2.FrobeniusNorm.analyticDivisionProperty :=
  PureShimura2.FrobeniusNorm.G.exists_complex_compatible_form
theorem frobenius_norm_resultant (o : Hypotheses) : PureShimura2.FrobeniusNorm.ComponentBoundsAssembly :=
  PureShimura2.FrobeniusNorm.G.component_bounds_assembly (lie_comparison o) (lie_domain_fact o) (chart_bound_scale o) (defining_matrix_height_bound3 o)
theorem frame_frobenius_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.M.PrimeAvoidanceFiniteness F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.EqualityExpansion.height_noether_normalization (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_frobenius_transfer (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.M.AlgRelTransitivity F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.BoundedIntegralPresentations.bounded_dependence_transitive (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_frobenius_combination (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.M.existsWeightZeroQuotient F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.AlgebraicRelationsAndJets.shiftDerivation (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) (core_lattice_index_bound o) ((frame_frobenius_transfer o).at g l 1)
theorem k_field_degree_bound (o : Hypotheses) : PureShimuraBounds2.K.complexFiberWitnesses :=
  PureShimuraBounds2.FieldClosureComparison.complex_fiber_witnesses
theorem k_field_height_bound (o : Hypotheses) : PureShimuraBounds2.K.coordinateHeightTransfer :=
  PureShimuraBounds2.K.EqualityExpansion.coordinate_height_transfer
theorem frame_k_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.M.BoundedIntegralProps F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.BoundedIntegralPresentations.partitionEntropy (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_k_transfer (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.M.BoundedCommonDenominator F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.PolynomialValueDescent.assemble_polynomial_value_bounds (complex_equivalence_extension_holds o) (k_field_degree_bound o) (k_field_height_bound o) (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((frame_k_setup o).at g l 1)
theorem scheme_level_field_degree (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 2) fun F => PureShimuraBounds2.M.ExistsJointDomainModels F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (PureShimura2.FrobeniusNorm.G.theta_model_conclusions_of_estimates (F := (hxPolar^[2] F)) (frobenius_norm_group_bound o) (frobenius_norm_degree o) (frobenius_norm_resultant o) (S := S) (ground_iterated_scale g 2) ((of_groundRelation n).at g l 2) ((frame_frobenius_setup o).at g l 2) ((frame_frobenius_combination o).at g l 2) ((frame_k_transfer o).at g l 2) ((frame_frobenius_transfer o).at g l 2)).1
theorem scheme_level_field_height (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 2) fun F => PureShimuraBounds2.M.ExistsThetaCoordModel F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (PureShimura2.FrobeniusNorm.G.theta_model_conclusions_of_estimates (F := (hxPolar^[2] F)) (frobenius_norm_group_bound o) (frobenius_norm_degree o) (frobenius_norm_resultant o) (S := S) (ground_iterated_scale g 2) ((of_groundRelation n).at g l 2) ((frame_frobenius_setup o).at g l 2) ((frame_frobenius_combination o).at g l 2) ((frame_k_transfer o).at g l 2) ((frame_frobenius_transfer o).at g l 2)).2
theorem frame_reduction_base_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.M.BoundedPrimitiveElement2 F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.EqualityExpansion.normalization_with_primitive_element (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_reduction_base_transfer (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.M.BoundedDenominator F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.BoundedIntegralPresentations.boundedDenominator_holds2 (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_reduction_base_combination (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.M.BoundedIntegralEquation F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.EqualityExpansion.generic_eval_bound_transfer (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((frame_reduction_base_transfer o).at g l 1)
theorem frame_reduction_base (o : Hypotheses) : Frame2 6 0 fun F => PureShimuraBounds2.M.IntegralLinearSolvability F :=
  fun F g l => PureShimuraBounds2.M.BoundedIntegralPresentations.exists_integral_lift2 (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_reduction_base_variant (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.CoordPolynomial.prime_valuation_bounds_of_growth (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem frame_reduction_base_extension (o : Hypotheses) : Frame2 6 (1 + 2) fun F => PureShimuraBounds2.M.ReductionDenominatorBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.GradedIntegrality.integrality_bound_of_normalization (F := (hxPolar^[2] F)) (ground_iterated_scale g 2) ((frame_frobenius_setup o).at g l 2) ((frame_reduction_base_setup o).at g l 2) ((frame_reduction_base_combination o).at g l 2) ((frame_reduction_base o).at g l 2) ((frame_reduction_base_variant o).at g l 2)
theorem frame_reduction_base_conclusion (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.M.FullModelReductionAbove F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.isBoundedMeasurable2.uniform_full_reduction_of_ground (ℱ := (hxPolar^[3] F)) (ground_iterated_scale g 3) ((frame_reduction_base_extension o).at g l 3)
theorem reduction_specs_lift (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.vanishingCriterion :=
  PureShimura2.isBoundedMeasurable2.star
theorem reduction_specs_comparison (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.Level3GaloisActionLift :=
  PureShimura2.isBoundedMeasurable2.level3_galois_action_lift
theorem scheme_level_reduction (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 2) fun F => PureShimuraBounds2.M.DomainModelTransitionAndLift F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.NormalizedModelCoordinates.hEqOn (F := (hxPolar^[2] F)) (S := S) (ground_iterated_scale g 2) ((of_groundRelation n).at g l 2) ((frame_frobenius_transfer o).at g l 2) ((frame_frobenius_setup o).at g l 2) ((frame_k_setup o).at g l 2) ((frame_frobenius_combination o).at g l 2)
theorem scheme_level_reduction_variant (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 5) fun F => PureShimuraBounds2.M.GoodReductionLevelWitness F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.isBoundedMeasurable2.uniform_good_reduction_residues (ℱ := (hxPolar^[5] F)) (S := S) (ground_iterated_scale g 5) (height_bridge_frame_statement o) (reduction_specs_level_structure o) (reduction_specs_good_reduction o) (reduction_specs_lift o) (reduction_specs_isogeny o) (reduction_specs_comparison o) (reduction_specs_monodromy o) ((scheme_level_field_height o S n).at g l 5) ((frame_reduction_base_conclusion o).at g l 5) ((frame_number_field_extension o).at g l 5) ((scheme_level_reduction o S n).at g l 5)
theorem reduction_specs_closure (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.BoundedPolynomialForIntegrality :=
  PureShimuraBounds2.M.CoordPolynomial.bounded_integrality_polynomial (height_bridge_holds o)
theorem scheme_level_reduction_closure (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 10) fun F => PureShimuraBounds2.ValuationMatrixBounds.PowerGrowthBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3.dependsOn (F := (hxPolar^[10] F)) (S := S) (ground_iterated_scale g 10) ((scheme_level_orbit_bound o S n).at g l 10) ((scheme_level_norm_bound o S n).at g l 10) ((frame_torsion_reduction o).at g l 10)
theorem core_z_lower (o : Hypotheses) : PureShimuraBounds2.Z.finiteRepresentativesOfReduction :=
  PureShimuraBounds2.Z.GenericValueBounds.subalgebra_eq_top_of_generators
theorem core_z_upper (o : Hypotheses) : PureShimuraBounds2.Z.congruenceReductionCriterion :=
  PureShimuraBounds2.Z.GenericValueBounds.bounded_congruence_reduction
theorem frame_z_extension (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.Z.boundedCongruenceReductionAtPeriodPoints F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (core_z_upper o) (hxPolar^[3] F) (ground_iterated_scale g 3) ((frame_valuation_conclusion o).at g l 3) ((frame_valuation_combination o).at g l 3)
theorem frame_z_conclusion (o : Hypotheses) : Frame2 6 (1 + 4) fun F => PureShimuraBounds2.Z.ThetaTorsionAndClosedSubgroupBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (core_z_lower o) (hxPolar^[4] F) (ground_iterated_scale g 4) ((frame_z_extension o).at g l 4)
theorem reduction_model_transition_bounds (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.ModelTransitionBounds :=
  PureShimura2.isBoundedMeasurable2.exists_bounded_algebraic_lift
theorem frame_model_transition_setup (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.M.ModelTransitionBounds F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.ValuationComparisonTransfer.exists_bounded_algebraic_lift (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) (reduction_model_transition_bounds o) ((frame_frobenius_transfer o).at g l 1) ((frame_reduction_base o).at g l 1) ((frame_frobenius_setup o).at g l 1) ((frame_k_setup o).at g l 1) ((frame_reduction_base_transfer o).at g l 1)
theorem frame_model_transition_variant (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.M.BoundedPolynomialForIntegrality F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.ValuationComparisonTransfer.pow_bound_le_counting_bound (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((frame_reduction_base_transfer o).at g l 1)
theorem scheme_level_transition (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 11) fun F => PureShimuraBounds2.M.SimilitudeValuationSquaring F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.isBoundedMeasurable2.similitude_squaring_of_inputs (Fs := (hxPolar^[11] F)) (depth4 := S) (ground_iterated_scale g 11) (reduction_specs_closure o) (reduction_specs_isogeny o) ((scheme_level_field_height o S n).at g l 11) ((scheme_level_reduction_closure o S n).at g l 11) ((frame_z_conclusion o).at g l 11) ((scheme_level_reduction o S n).at g l 11) ((frame_model_transition_setup o).at g l 11) ((frame_model_transition_variant o).at g l 11)
theorem scheme_level_transition_lower (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 12) fun F => PureShimuraBounds2.M.LevelWitnessToGoodReduction F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.isBoundedMeasurable2.uniform_level_witness (ℱ := (hxPolar^[12] F)) (S := S) (ground_iterated_scale g 12) (height_bridge_frame_statement o) (reduction_bounded_weight_realization o) ((scheme_level_transition o S n).at g l 12)
theorem scheme_level_transition_upper (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 13) fun F => PureShimuraBounds2.M.GoodReductionAndHeckeBounds F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.isBoundedMeasurable2.uniform_good_reduction_hecke_bounds (ℱ := (hxPolar^[13] F)) (S := S) (ground_iterated_scale g 13) (height_bridge_frame_statement o) (special_point_countability_and_density o) (reduction_specs_smooth_model o) (reduction_specs_level_structure o) (reduction_specs_good_reduction o) (reduction_specs_unramified o) (reduction_level_transport o) (reduction_specs_isogeny o) (reduction_specs_torsion_injective o) (reduction_bounded_weight_realization o) (reduction_specs_monodromy o) ((scheme_level_field_degree o S n).at g l 13) ((scheme_level_field_height o S n).at g l 13) ((frame_reduction_base_conclusion o).at g l 13) ((scheme_level_reduction_variant o S n).at g l 13) ((scheme_level_transition_lower o S n).at g l 13)
theorem scheme_level_transition_degree (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 4) fun F => PureShimuraBounds2.M.ModelChartReductionBridge F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.FrobeniusNorm.B.scheme_bound_of_theta_model_estimates (F := (hxPolar^[4] F)) (ground_iterated_scale g 4) (canonical_heights_finiteness o) (frobenius_norm_bound2 o) (frobenius_norm_multiplicative o) (reduction_specs_isogeny o) (reduction_specs_level_structure o) (reduction_specs_good_reduction o) (S := S) ((of_groundRelation n).at g l 4) ((scheme_level_field_degree o S n).at g l 4) ((scheme_level_reduction o S n).at g l 4) ((frame_reduction_base_conclusion o).at g l 4) ((frame_model_transition_setup o).at g l 4) ((frame_frobenius_setup o).at g l 4) ((frame_k_transfer o).at g l 4)
theorem scheme_level_transition_height (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 0) fun F => PureShimuraBounds2.M.ThetaRatioBounded F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.NormalizedModelCoordinates.theta_ratio_bounds (F := (hxPolar^[0] F)) (S := S) (ground_iterated_scale g 0) ((of_groundRelation n).at g l 0)
theorem scheme_level_transition_final (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 1 fun F => PureShimuraBounds2.M.SpecialPointGaloisTriviality F S :=
  fun F g l => PureShimuraBounds2.M.galois_theta_compat (F := (hxPolar^[1] F)) (S := S) (algebraic_integer_galois2 o) ((scheme_level_transition_height o S n).at g l 1) ((scheme_level_number_field o S n).at g l 1)
theorem descent_orbit_finite (o : Hypotheses) : PureShimura2.Lattice3.BaseCaseAndSquaring :=
  PureShimuraBounds2.M.CoordPolynomial.base_case_and_squaring (height_bridge_holds o)
theorem frame_descent_orbit (o : Hypotheses) : Frame2 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.BoundedSubspaceCount F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.AdjointSeparation.stable_subspace_bounds_of_root_bounds (F := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((frame_integral_transfer o).at g l 2) ((frame_lie_setup o).at g l 2)
theorem frame_descent_orbit_triple (o : Hypotheses) : Frame2 6 3 fun F => PureShimuraBounds2.M.BoundedWeightEigenbasis F :=
  fun F g l => PureShimuraBounds2.M.poly_indep_of_linear_indep (F := (hxPolar^[3] F)) ((frame_number_field_transfer o).at g l 3) ((frame_descent_orbit o).at g l 3)
theorem frame_scheme_orbit (o : Hypotheses) (S : PureShimura2.Scheme2) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.M.CongruenceSubgroupLevelData F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.GoodParams.congruence_level_data_quantitative (ℱ := (hxPolar^[3] F)) (S := S) (ground_iterated_scale g 3) (descent_orbit_finite o) ((frame_descent_orbit_triple o).at g l 3)
theorem frobenius_characteristic_polynomial (o : Hypotheses) : PureShimura2.ModPFrobenius.GoodReductionBound2 :=
  PureShimura2.isBoundedMeasurable2.intervalGrading
theorem frame_scheme_orbit_variant (o : Hypotheses) (S : PureShimura2.Scheme2) : Frame2 6 (1 + 4) fun F => PureShimuraBounds2.M.GaloisActionLevelCongruence F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.GoodParams.galois_level_congruence_quantitative (ℱ := (hxPolar^[4] F)) (S := S) (ground_iterated_scale g 4) (bridge_level_input o) (bridge_level_step_input o) (frobenius_characteristic_polynomial o) ((frame_descent_reduction_setup o).at g l 4) ((frame_scheme_orbit o S).at g l 4)
theorem frame_frobenius_extension (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.ExistsBoundedSubdomainData F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.HeightLinearAlgebra.bounded_subspace_datum (F := (hxPolar^[3] F)) (G := (hxPolar (hxPolar^[3] F))) ⟨ground_iterated_scale g 3, fun _ => le_rfl⟩ (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (bounded_symplectic_diagonalization3 o) ((frame_base_lie_normalization o).at g l 3) ((frame_lie_setup o).at g l 3) ((frame_descent_orbit o).at g l 3) ((frame_integrality_transfer o).at g l 3)
theorem frame_frobenius_further (o : Hypotheses) : Frame2 6 (1 + 4) fun F => PureShimuraBounds2.M.ExistsBoundedSubdomainData F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.base_change_witness_transfer (F := (hxPolar^[4] F)) (ground_iterated_scale g 4) ((frame_number_field_transfer o).at g l 4) ((frame_frobenius_extension o).at g l 4)
theorem frame_frobenius_conclusion (o : Hypotheses) : Frame2 6 (1 + 5) fun F => PureShimuraBounds2.M.PrimeToPTorsionGeneration F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.GeneralPos.primeToPTorsion_of_core_inputs (Φ := (hxPolar^[5] F)) (ground_iterated_scale g 5) (bounded_symplectic_diagonalization3 o) ((frame_descent_reduction_setup o).at g l 5) ((frame_frobenius_further o).at g l 5)
theorem frobenius_weight_bound (o : Hypotheses) : PureShimura2.ModPFrobenius.HolomorphicCoordinateHeightComparison :=
  PureShimura2.ModPFrobenius.P.composeLeft (frobenius_eigenvalue_bound o)
theorem descent_matrix_group (o : Hypotheses) : PureShimura2.Lattice3.frobenius_lift_of_scaled_point :=
  PureShimura2.Lattice3.hInitialBound3.main_of_good_point_and_comparison (frobenius_eigenvalue_bound o) (frobenius_weight_bound o)
theorem matrix_group_closed (o : Hypotheses) : PureShimura2.MatrixGroup.EtaleCriterionStatement :=
  PureShimuraBounds2.M.CoordPolynomial.base_frame_valuation (height_bridge_holds o)
theorem descent_group_action (o : Hypotheses) : PureShimura2.Lattice3.hasFamilySizeWithAdvice :=
  PureShimura2.Lattice3.P.hZero5 (matrix_group_closed o) (frobenius_eigenvalue_bound o)
theorem matrix_group_finite_index (o : Hypotheses) : PureShimura2.MatrixGroup.FrameChartExistence :=
  PureShimura2.MatrixGroup.IntegralSpecialization2.frame_chart_exists (frobenius_characteristic_polynomial o)
theorem descent_stabilizer_finite (o : Hypotheses) : PureShimura2.Lattice3.factorial_power_intertwined_mod_subgroup :=
  PureShimura2.Lattice3.P.twisted_minor_bound_holds (matrix_group_finite_index o) (frobenius_eigenvalue_bound o)
theorem descent_conjugacy (o : Hypotheses) : PureShimura2.Lattice3.DiagonalTorsionMultiplicative :=
  PureShimuraBounds2.M.CoordPolynomial.progression_base_statement (height_bridge_holds o)
theorem descent_index_bound (o : Hypotheses) : PureShimura2.Lattice3.CentralizerSimilitudeCongr :=
  PureShimuraBounds2.M.CoordPolynomial.filtration_chart_consequence (height_bridge_holds o)
theorem frame_matrix_group_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.TorusElementsBounded F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.PeriodDomainPowers.torus_elements_bounded (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem frame_matrix_group_combination (o : Hypotheses) : Frame2 6 (1 + 2) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.ExistsBoundedBaseRep F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.AdjointSeparation.exists_fourth_root_of_vanishing (F := (hxPolar^[2] F)) (G := (hxPolar (hxPolar^[2] F))) ⟨ground_iterated_scale g 2, fun _ => le_rfl⟩ ((frame_integral_transfer o).at g l 2) ((frame_matrix_group_setup o).at g l 2)
theorem frame_matrix_group_triple (o : Hypotheses) : Frame2 6 3 fun F => PureShimuraBounds2.M.ExistsBoundedBaseRep F :=
  fun F g l => PureShimuraBounds2.M.bounded_representation_of_integral (F := (hxPolar^[3] F)) (ground_iterated_scale g 3) ((frame_number_field_transfer o).at g l 3) ((frame_matrix_group_combination o).at g l 3)
theorem frobenius_trace_bound (o : Hypotheses) : PureShimura2.ModPFrobenius.totalVGram :=
  PureShimura2.isBoundedMeasurable2.binaryEncode
theorem frobenius_unit_jacobian_minor (o : Hypotheses) : PureShimura2.ModPFrobenius.existsUnitJacobianMinor :=
  PureShimura2.ModPFrobenius.polynomial_relations_of_derivations
theorem frobenius_lift_exists (o : Hypotheses) : PureShimura2.ModPFrobenius.uniformGeneralTypeBound :=
  PureShimura2.ModPFrobenius.uniform_general_type_bound3
theorem frobenius_commutes_with_reduction (o : Hypotheses) : PureShimura2.ModPFrobenius.p_basis_of_dual_derivations :=
  PureShimura2.ModPFrobenius.pBasis_criterion
theorem frobenius_integrality (o : Hypotheses) : PureShimura2.ModPFrobenius.GaloisEquivThetaRatios :=
  PureShimura2.ModPFrobenius.assemble_height_witness_bound
theorem frobenius_retraction_local_charts (o : Hypotheses) : PureShimura2.ModPFrobenius.RetractionForLocalCharts :=
  (((((((((PureShimura2.ModPFrobenius.P.expTower (frobenius_characteristic_polynomial o) (frobenius_trace_bound o) (frobenius_prime_to_p_torsion o) (frobenius_unit_jacobian_minor o) (frobenius_lift_exists o) (frobenius_commutes_with_reduction o) (frobenius_integrality o)).2).2).2).2).2).2).2).2).2
theorem frobenius_fixed_points (o : Hypotheses) : PureShimura2.ModPFrobenius.correspondence_integrality_and_places :=
  PureShimura2.ModPFrobenius.P.generatorInAdjoin (frobenius_characteristic_polynomial o) (frobenius_trace_bound o) (frobenius_prime_to_p_torsion o) (frobenius_unit_jacobian_minor o) (frobenius_lift_exists o)
theorem frobenius_orbit_bound (o : Hypotheses) : PureShimura2.ModPFrobenius.valuationTransfer :=
  PureShimura2.ModPFrobenius.IsBetweenAt.isBetweenAt_of_affine (frobenius_fixed_points o) (frobenius_lift_exists o)
theorem frobenius_map_of_correspondences (o : Hypotheses) : PureShimura2.ModPFrobenius.ValuationLowerBound2 :=
  (((((PureShimura2.ModPFrobenius.P.expTower (frobenius_characteristic_polynomial o) (frobenius_trace_bound o) (frobenius_prime_to_p_torsion o) (frobenius_unit_jacobian_minor o) (frobenius_lift_exists o) (frobenius_commutes_with_reduction o) (frobenius_integrality o)).2).2).2).2).1
theorem frobenius_projected_transport (o : Hypotheses) : PureShimura2.ModPFrobenius.ProjectedTransportBound :=
  PureShimura2.ModPFrobenius.IsRelated2.exists_supported_translate_relation (frobenius_characteristic_polynomial o) (frobenius_orbit_bound o) (frobenius_map_of_correspondences o)
theorem frobenius_height_bound (o : Hypotheses) : PureShimura2.ModPFrobenius.torus_fixed_point_tangent_eigenvalues :=
  PureShimura2.ModPFrobenius.CayleyParametrization.eval_exp_smul_eq_zero (n_side_input o) (local_expansion_chart_bound o) (local_expansion_product o)
theorem frame_frobenius_base (o : Hypotheses) : Frame2 6 0 fun F => PureShimuraBounds2.M.VanishingSetReductionBound F :=
  fun F g l => PureShimuraBounds2.M.CoordPolynomial.homogeneous_valuation_bound_of_growth (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem height_bridge_statement (o : Hypotheses) : PureShimura2.H.OrbitDensityOnSubvarieties :=
  FinitenessBranchBridge.height_bridge_statement (height_bridge_holds o)
theorem core_modular_statement (o : Hypotheses) : PureShimuraBounds2.M.HolomorphicOrbitIdentity :=
  PureShimuraBounds2.M.TorusAnalyticVanishing.analytic_consequence_of_theta_data (finitely_generated_base o) (height_bridge_statement o) (local_expansion_chart_bound o) (local_expansion_product o) (chart_bound_scale o)
theorem core_j_frame_statement (o : Hypotheses) : PureShimuraBounds2.J.IsMonotoneSubadditive fun F => PureShimuraBounds2.M.OrbitVanishingBound F :=
  PureShimuraBounds2.M.OrbitVanishingBound.mono
theorem frame_seven_dimensional (o : Hypotheses) : Frame2 7 1 fun F => PureShimuraBounds2.M.OrbitVanishingBound F :=
  .of_composed_self_iterate (m := 6) (i := 1) (core_j_frame_statement o) 1 1 (fun G => (hxPolar (PureShimuraBounds2.integerLogHeight (hxPolar G)))) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.OrbitVanishing.chain_of_normal (core_lattice_index_bound o) (complex_equivalence_extension_holds o) (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((frame_reduction_base_transfer o).at g l 1)
theorem frame_frobenius_assembly (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.M.ConditionalRationalTorsionBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.AuxiliaryGaloisFields.tor (F := (hxPolar^[3] F)) (ground_iterated_scale g 3) ((frame_descent_orbit_triple o).at g l 3)
theorem frobenius_degree_bound (o : Hypotheses) : PureShimura2.ModPFrobenius.isotropic_rank_one_pair_orthogonal_mod_sq :=
  PureShimura2.ModPFrobenius.cross_isotropic_mod_sq
theorem frobenius_valuation_bound (o : Hypotheses) : PureShimura2.ModPFrobenius.isotropic_lines_card_le_succ :=
  PureShimura2.ModPFrobenius.isotropic_vectors_dim_three
theorem frobenius_kernel_bound (o : Hypotheses) : PureShimura2.ModPFrobenius.AdjointBasisCongruenceSpan :=
  PureShimuraBounds2.M.CoordPolynomial.prime_filtration_statement (height_bridge_holds o)
theorem frame_frobenius_kernel (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.M.AdjointBasisCongruenceSpan F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.CoordPolynomial.adjoint_span_of_iterated_bound (hxPolar^[3] F) (ground_iterated_scale g 3) ((frame_valuation_conclusion o).at g l 3) (frobenius_kernel_bound o)
theorem frame_frobenius_kernel_extension (o : Hypotheses) : Frame2 6 (1 + 4) fun F => PureShimuraBounds2.M.RepSubgroupConjAndIndex F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.natSmulCancels.growthBound_of_core_statements (F := (hxPolar^[4] F)) (ground_iterated_scale g 4) (integral_scaling_height_bound2 o) (frobenius_degree_bound o) (frobenius_valuation_bound o) ((frame_frobenius_kernel o).at g l 4)
theorem frame_frobenius_kernel_setup (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.M.PrimeSimilitudeHeightBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.OrbitVanishing.prime_parameter_entry_bound (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem scheme_level_frobenius (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 5) fun F => PureShimuraBounds2.M.CentralizerOrbitVanishing F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.OrbitVanishing.combine_coordinate_and_torsion_bounds (integral_scaling_height_bound2 o) (descent_model_exists o) (core_modular_statement o) (F := (hxPolar^[5] F)) (S := S) (ground_iterated_scale g 5) ((frame_seven_dimensional o).at g l 5) ((scheme_level_reduction o S n).at g l 5) ((frame_reduction_base_variant o).at g l 5) ((frame_frobenius_assembly o).at g l 5) ((frame_frobenius_kernel_extension o).at g l 5) ((frame_frobenius_kernel_setup o).at g l 5) ((frame_valuation_conclusion o).at g l 5)
theorem scheme_level_frobenius_variant (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 6) fun F => PureShimuraBounds2.M.DiagonalAbsoluteValueEstimates F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.ModPFrobenius.P.final_bound_of_components (Fs := (hxPolar^[6] F)) (depth4 := S) (ground_iterated_scale g 6) (frobenius_retraction_local_charts o) (frobenius_projected_transport o) (frobenius_height_bound o) ((frame_reduction_base_extension o).at g l 6) ((frame_frobenius_base o).at g l 6) ((scheme_level_frobenius o S n).at g l 6) ((scheme_level_reduction o S n).at g l 6) ((frame_model_transition_setup o).at g l 6) ((frame_frobenius_kernel_extension o).at g l 6)
theorem frame_frobenius_final (o : Hypotheses) : Frame2 6 (1 + 4) fun F => PureShimuraBounds2.M.CentralizerSimilitudeCongr F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.X.centralizer_similitude_congr_quantitative (F := (hxPolar^[4] F)) (ground_iterated_scale g 4) (bridge_level_input o) ((frame_frobenius_kernel o).at g l 4)
theorem scheme_level_frobenius_final (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 7) fun F => PureShimuraBounds2.M.BasepointFrobInertiaSpec F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.Q.basepoint_frob_inertia_effective (ℱ := (hxPolar^[7] F)) (S := S) (ground_iterated_scale g 7) (bridge_level_input o) (bridge_level_aux_input o) (bridge_level_step_input o) (descent_reduction_specs o) (frobenius_eigenvalue_bound o) (descent_matrix_group o) (descent_group_action o) (descent_stabilizer_finite o) (descent_conjugacy o) (descent_index_bound o) ((frame_descent_reduction_setup o).at g l 7) ((scheme_level_field_height o S n).at g l 7) ((frame_matrix_group_triple o).at g l 7) ((scheme_level_frobenius_variant o S n).at g l 7) ((frame_frobenius_assembly o).at g l 7) ((frame_reduction_base_variant o).at g l 7) ((frame_scheme_orbit o S).at g l 7) ((frame_scheme_orbit_variant o S).at g l 7) ((frame_frobenius_final o).at g l 7)
theorem descent_reduction_specs_variant (o : Hypotheses) : PureShimura2.Lattice3.isBoundedMeasurable2.LevelTransport :=
  PureShimura2.Lattice3.IsRelated2.hkBound6 (reduction_level_transport o)
theorem descent_period_lattice (o : Hypotheses) : PureShimura2.Lattice3.integral_expansion_and_rigid_ring_maps :=
  PureShimura2.Lattice3.P.etale_integrality_holds (frobenius_eigenvalue_bound o)
theorem frobenius_period_compatibility (o : Hypotheses) : PureShimura2.ModPFrobenius.UniformConstantsImplication :=
  PureShimura2.ModPFrobenius.P.parameterCoord
theorem descent_period_bound (o : Hypotheses) : PureShimura2.Lattice3.SimultaneousDiagonalization :=
  PureShimura2.Lattice3.hInitialBound3.norm_charpoly_root_le (frobenius_period_compatibility o) (frobenius_characteristic_polynomial o)
theorem descent_period_rationality (o : Hypotheses) : PureShimura2.Lattice3.div_prime_integral_of_galois_fixed :=
  PureShimura2.Lattice3.N.exists_homogeneous_criterion
theorem descent_period_density (o : Hypotheses) : PureShimura2.Lattice3.expansion_coeff_algebraic_and_equivariant :=
  PureShimura2.Lattice3.P.jet_algebraic_and_equivariant_holds
theorem frobenius_dense_period_top (o : Hypotheses) : PureShimura2.ModPFrobenius.DensePeriodSubspaceIsTop :=
  PureShimura2.ModPFrobenius.P.sub2
theorem descent_closing_lower (o : Hypotheses) : PureShimura2.Lattice3.LinearLeafMapIntoTarget :=
  PureShimura2.Lattice3.P.reduction_holds
theorem descent_closing_upper (o : Hypotheses) : PureShimura2.Lattice3.integral_closure_graded_description :=
  PureShimura2.Lattice3.P.integral_subring_characterization_holds
theorem descent_closing_degree (o : Hypotheses) : PureShimura2.Lattice3.exists_canonical_frobenius_evaluation :=
  PureShimura2.Lattice3.N.main_assembly4
theorem descent_closing_height (o : Hypotheses) : PureShimura2.Lattice3.exists_lifted_point_with_pi_expansion :=
  PureShimura2.Lattice3.hInitialBound3.goodReduction_of_hypotheses (frobenius_period_compatibility o) (frobenius_characteristic_polynomial o) (frobenius_trace_bound o) (frobenius_dense_period_top o) (descent_closing_lower o) (descent_period_density o) (descent_closing_upper o) (descent_closing_degree o)
theorem descent_closing_index (o : Hypotheses) : PureShimura2.Lattice3.SymplecticValuationCriterion :=
  PureShimura2.Lattice3.hInitialBound3.statement_of_lifted_pi_expansion (frobenius_characteristic_polynomial o) (descent_period_density o) (descent_closing_height o)
theorem descent_closing_final (o : Hypotheses) : PureShimura2.Lattice3.FrobLiftConjugatesGenerators :=
  PureShimuraBounds2.M.CoordPolynomial.move_side_statement (height_bridge_holds o)
theorem frame_descent_closing (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.M.TorusSimilitudePadicApprox F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.natSmulCancels.torus_similitude_padic_approx_quant (F := (hxPolar^[3] F)) (ground_iterated_scale g 3) ((frame_matrix_group_triple o).at g l 3) ((frame_reduction_base_variant o).at g l 3)
theorem scheme_level_closing (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 8) fun F => PureShimuraBounds2.M.BasepointSplitReductionSpec F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.polynomialGrowthLiftSubring.basepoint_split_reduction_effective (ℱ := (hxPolar^[8] F)) (S := S) (ground_iterated_scale g 8) (aux_generator_base_input o) (bridge_domain_step_input o) (aux_final_consequence o) (descent_reduction_specs_variant o) (frobenius_characteristic_polynomial o) (frobenius_eigenvalue_bound o) (frobenius_height_bound o) (descent_period_lattice o) (descent_matrix_group o) (descent_group_action o) (descent_period_bound o) (descent_period_rationality o) (descent_closing_index o) (descent_closing_final o) (descent_model_exists o) (descent_conjugacy o) ((scheme_level_field_height o S n).at g l 8) ((frame_matrix_group_triple o).at g l 8) ((scheme_level_frobenius_variant o S n).at g l 8) ((frame_frobenius_assembly o).at g l 8) ((frame_reduction_base_variant o).at g l 8) ((scheme_level_transition_final o S n).at g l 8) ((frame_scheme_orbit o S).at g l 8) ((frame_descent_closing o).at g l 8) ((scheme_level_frobenius_final o S n).at g l 8)
theorem scheme_level_closing_variant (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 9) fun F => PureShimuraBounds2.M.GeneralFrobAndReductionSpec F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.GeneralPos.core_conclusion_of_inputs (Φ := (hxPolar^[9] F)) (S := S) (ground_iterated_scale g 9) (size_bound o) (polynomial_perturbation_bounds o) (minimal_lie_domain_galois_transport o) (descent_model_exists o) ((frame_reduction_base_variant o).at g l 9) ((scheme_level_transition_final o S n).at g l 9) ((frame_descent_reduction_setup o).at g l 9) ((frame_frobenius_conclusion o).at g l 9) ((frame_frobenius_further o).at g l 9) ((scheme_level_frobenius_final o S n).at g l 9) ((scheme_level_closing o S n).at g l 9)
theorem scheme_level_closing_final (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 5) fun F => PureShimuraBounds2.M.CoprimeSimilitudeZpowersSpec F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.GoodParams.coprime_similitude_spec_quantitative (ℱ := (hxPolar^[5] F)) (S := S) (ground_iterated_scale g 5) (descent_reduction_specs o) (descent_reduction_specs_variant o) (descent_period_lattice o) ((scheme_level_transition_degree o S n).at g l 5) ((frame_scheme_orbit o S).at g l 5)
theorem descent_summary (o : Hypotheses) : PureShimura2.Lattice3.integral_of_bounded_denominator_powers :=
  PureShimura2.Lattice3.P.integral_of_bounded_multiples
theorem theta_height_parallelogram_bounds6 (o : Hypotheses) : PureShimura2.hwLe.hNPos4 :=
  PureShimura2.hwLe.quintic_arith_bound (frobenius_trace_bound o) (frobenius_prime_to_p_torsion o) (frobenius_eigenvalue_bound o) (frobenius_integrality o) (descent_summary o) (descent_period_density o)
theorem local_finiteness_and_translate_lifting (o : Hypotheses) : PureShimura2.F.LocalFinitenessAndTranslateLifting :=
  FinitenessBranchBridge.local_finiteness_and_translate_lifting (height_bridge_holds o)
theorem height_family_property (o : Hypotheses) : PureShimura2.H.SubvarietyAssembly.SubvarietyIrreducibleCore :=
  FinitenessBranchBridge.height_family_property (height_bridge_holds o)
theorem k_closing_bound (o : Hypotheses) : PureShimuraBounds2.K.valuationIntegralMatrixLifting :=
  PureShimuraBounds2.K.everyAtom.flat
theorem frame_k_closing (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.M.UnitDetCoveringMatrices F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.CongruenceOrbitProjectors.leadingCoefficientSpace (F := (hxPolar^[3] F)) (finitely_generated_base o) (energy_valuation_bounds o) (theta_algebraicity_from_torsion o) (local_finiteness_and_translate_lifting o) (height_family_property o) (k_closing_bound o) (ground_iterated_scale g 3) ((frame_valuation_conclusion o).at g l 3)
theorem core_trailing_statement (o : Hypotheses) : Frame2 6 (1 + 4) fun F => PureShimuraBounds2.M.HeckeCosetCountBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.natSmulCancels.hecke_coset_count_bound_quant (F := (hxPolar^[4] F)) (n_side_input o) (descent_conjugacy o) (ground_iterated_scale g 4) ((frame_frobenius_assembly o).at g l 4) ((frame_descent_orbit_triple o).at g l 4) ((frame_k_closing o).at g l 4) ((frame_reduction_base_variant o).at g l 4)
theorem core_projection_height (o : Hypotheses) (S : PureShimura2.Scheme2) : Frame2 6 5 fun F => PureShimuraBounds2.M.ModelHeckeCosetBound F S :=
  fun F g l => PureShimura2.hwLe.model_hecke_bound_of_count_bound (ℱ := (hxPolar^[5] F)) S ((core_trailing_statement o).at g l 5)
theorem core_projection_degree (o : Hypotheses) : PureShimura2.SquareMatrix3.ExistsComplexFrobLift :=
  PureShimuraBounds2.M.CoordPolynomial.uniform_period_probe (height_bridge_holds o)
theorem core_projection_level (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 5) fun F => PureShimuraBounds2.M.AdaptedValuationEstimates F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.natSmulCancels.adapted_valuation_estimates_quant (ℱ := (hxPolar^[5] F)) (S := S) (ground_iterated_scale g 5) (bridge_domain_step_input o) (core_projection_degree o) (descent_model_exists o) ((core_trailing_statement o).at g l 5) ((frame_reduction_base_variant o).at g l 5) ((scheme_level_transition_final o S n).at g l 5) ((scheme_level_number_field o S n).at g l 5)
theorem core_projection_orbit (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 14) fun F => PureShimuraBounds2.M.LocalFrobLiftFromOrbit F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.local_frob_lift_quant (ℱ := (hxPolar^[14] F)) (S := S) (ground_iterated_scale g 14) (frobenius_characteristic_polynomial o) (theta_height_parallelogram_bounds6 o) ((scheme_level_transition_upper o S n).at g l 14) ((core_projection_height o S).at g l 14) ((core_projection_level o S n).at g l 14) ((scheme_level_transition_degree o S n).at g l 14) ((frame_scheme_orbit o S).at g l 14) ((scheme_level_closing_final o S n).at g l 14)
theorem core_projection_torsion (o : Hypotheses) : PureShimura2.ModPFrobenius.boundedCoordinateWitness :=
  PureShimura2.ModPFrobenius.P.exceptionRateNNReal
theorem core_projection_galois (o : Hypotheses) : PureShimura2.Lattice3.lower_of_linear_coeff_vanishing :=
  PureShimura2.Lattice3.SpanProof.targetNode (frobenius_prime_to_p_torsion o) (core_projection_torsion o) (frobenius_dense_period_top o) (frobenius_eigenvalue_bound o)
theorem core_projection_index (o : Hypotheses) : PureShimura2.Lattice3.CongruenceSubgroupLevelData :=
  PureShimura2.Lattice3.GoodParams.congruence_level_data_holds (descent_model_exists o) (descent_orbit_finite o)
theorem core_projection_norm (o : Hypotheses) : PureShimura2.MatrixGroup.ReductionDenominatorBound :=
  PureShimura2.MatrixGroup.importedConstantZero.patchState
theorem core_projection_trace (o : Hypotheses) : PureShimura2.isBoundedMeasurable2.FullModelReductionAbove :=
  PureShimura2.Lattice3.IsRelated2.full_model_reduction_of_tower (core_projection_norm o)
theorem core_projection_valuation (o : Hypotheses) : PureShimura2.Lattice3.isBoundedMeasurable2.FullModelReductionAbove :=
  PureShimura2.Lattice3.IsRelated2.full_model_reduction_transfer (core_projection_trace o)
theorem core_projection_period (o : Hypotheses) : PureShimura2.Lattice3.TangentExpressionsSpanAll :=
  PureShimura2.Lattice3.Reduction25.reduction_statement_of_inputs (n_side_input o) (domain_automorphism_properties o) (adapted_valuation_estimates4 o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (core_projection_valuation o) (frobenius_period_compatibility o)
theorem core_projection_frame (o : Hypotheses) : PureShimura2.Lattice3.exists_etale_subgroup_with_invariants :=
  PureShimura2.Lattice3.P.integral_invariants_holds (matrix_group_closed o) (frobenius_eigenvalue_bound o)
theorem core_projection_chart (o : Hypotheses) : PureShimura2.Lattice3.nilpotent_family_prime_criterion :=
  PureShimura2.Lattice3.SpanProof.nilpotent_family_criterion_of_inputs (matrix_group_finite_index o) (frobenius_dense_period_top o) (frobenius_eigenvalue_bound o) (core_projection_frame o)
theorem core_projection_lattice (o : Hypotheses) : PureShimura2.Lattice3.BoundedSymplecticDiagonalization :=
  PureShimura2.Lattice3.SpanProof.exists_iterated_contraction (frobenius_dense_period_top o)
theorem core_projection_scheme (o : Hypotheses) : PureShimura2.Lattice3.extension_transfers_reduction_props :=
  PureShimura2.Lattice3.IsRelated2.exists_dual_derivations9
theorem core_projection_descent (o : Hypotheses) : PureShimura2.ModPFrobenius.ExistsBoundedBaseRep :=
  PureShimura2.ModPFrobenius.exists_torus_data
theorem core_projection_reduction (o : Hypotheses) : PureShimura2.Lattice3.UnitSquareRootsGenerateFiniteField :=
  PureShimura2.Lattice3.N.unit_square_roots_finite_field
theorem core_projection_frobenius (o : Hypotheses) : PureShimura2.Lattice3.ResiduePowerLifting :=
  PureShimura2.Lattice3.X.ext (core_projection_descent o) (core_projection_reduction o) (descent_model_exists o)
theorem core_projection_theta (o : Hypotheses) (S : PureShimura2.Scheme2) : Frame2 6 (1 + 2) fun F => PureShimuraBounds2.M.LimitStructureStatement F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.ModPFrobenius.P.iterated_bound_of_transitions (Fs := (hxPolar^[2] F)) (depth4 := S) (ground_iterated_scale g 2) ((frame_model_transition_setup o).at g l 2)
theorem core_projection_modular (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.M.BoundedSymplecticDiagonalization F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.ValuationComparisonTransfer.exists_iterated_contraction (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) (core_projection_lattice o) ((frame_k_setup o).at g l 1) ((frame_reduction_base_transfer o).at g l 1)
theorem core_projection_lie (o : Hypotheses) : PureShimura2.keyEstimate.LowerOrPeriodicOrbit :=
  PureShimura2.keyEstimate.lower_or_periodic_of_auxiliary (frobenius_eigenvalue_bound o) (descent_period_density o) (descent_period_lattice o) (core_projection_frame o) (core_projection_galois o) (frobenius_integrality o)
theorem core_projection_domain (o : Hypotheses) : PureShimura2.keyEstimate.hKDLeW :=
  PureShimura2.keyEstimate.dyadicScale (frobenius_eigenvalue_bound o) (descent_period_lattice o) (descent_galois_invariance o) (matrix_group_finite_index o)
theorem core_projection_density (o : Hypotheses) : PureShimura2.keyEstimate.ThetaHeightBoundOfGeneratingSet :=
  PureShimura2.keyEstimate.den (core_projection_lie o) (core_projection_domain o)
theorem core_projection_closure (o : Hypotheses) (S : PureShimura2.Scheme2) : Frame2 6 (1 + 5) fun F => PureShimuraBounds2.M.QuadraticFieldExtensionBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.keyEstimate.X.gram_reduction (F := (hxPolar^[5] F)) (𝒮 := S) (ground_iterated_scale g 5) (integral_scaling_height_bound2 o) (frobenius_kernel_bound o) (frobenius_degree_bound o) (frobenius_valuation_bound o) ((frame_frobenius_kernel o).at g l 5) ((frame_frobenius_kernel_extension o).at g l 5) ((frame_frobenius_assembly o).at g l 5)
theorem core_projection_finiteness (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 7) fun F => PureShimuraBounds2.M.DynamicalSetting2 F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.keyEstimate.Assembly3.reduction_statement_quantitative (ℱ := (hxPolar^[7] F)) (S := S) (ground_iterated_scale g 7) (frobenius_height_bound o) (frobenius_orbit_bound o) (core_projection_density o) (descent_reduction_specs o) ((scheme_level_frobenius_variant o S n).at g l 7) ((frame_frobenius_kernel_extension o).at g l 7) ((frame_frobenius_assembly o).at g l 7) ((core_projection_closure o S).at g l 7) ((scheme_level_closing_final o S n).at g l 7) ((scheme_level_transition_degree o S n).at g l 7)
theorem core_projection_algebraicity (o : Hypotheses) : PureShimura2.Lattice3.AffineSubdomainModelPullback :=
  PureShimuraBounds2.M.CoordPolynomial.point_count_frame_statement (height_bridge_holds o)
theorem core_projection_integrality (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 1) fun F => PureShimuraBounds2.M.BoundedAffineModelPullback F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.ThetaRatiosAndUnitValues.bounded_period_map_extension (F := (hxPolar^[1] F)) (core_projection_algebraicity o) (core_lattice_index_bound o) (ground_iterated_scale g 1) (S := S) ((of_groundRelation n).at g l 1) ((frame_frobenius_setup o).at g l 1) ((frame_k_setup o).at g l 1)
theorem core_projection_transport (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.M.AnalyticRelationPropagation F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.AlgebraicRelationsAndJets.binomialMatrix (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((frame_frobenius_setup o).at g l 1) ((frame_k_setup o).at g l 1) ((frame_reduction_base_transfer o).at g l 1)
theorem core_projection_transfer (o : Hypotheses) : PureShimuraBounds2.M.uniformGeneralTypeBound :=
  PureShimuraBounds2.M.GradedIntegrality.level2
theorem core_projection_compactness (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 14) fun F => PureShimuraBounds2.M.AllSubspacesVanishingSpec F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.hLtMulDivSucc.assemble_model_valuation_bounds (F := (hxPolar^[14] F)) (S := S) (ground_iterated_scale g 14) (n_side_input o) (domain_automorphism_properties o) (adapted_valuation_estimates4 o) (canonical_heights_finiteness o) (descent_reduction_specs o) (descent_period_lattice o) (frobenius_period_compatibility o) (frobenius_dense_period_top o) (frobenius_eigenvalue_bound o) (descent_galois_invariance o) (core_projection_chart o) (core_projection_lattice o) (core_projection_scheme o) (descent_model_exists o) (core_projection_index o) (core_projection_frobenius o) ((scheme_level_field_height o S n).at g l 14) ((frame_reduction_base_conclusion o).at g l 14) ((frame_matrix_group_triple o).at g l 14) ((core_projection_theta o S).at g l 14) ((core_projection_modular o).at g l 14) ((core_projection_finiteness o S n).at g l 14) ((scheme_level_transition_degree o S n).at g l 14) ((frame_frobenius_further o).at g l 14) ((core_projection_integrality o S n).at g l 14) ((scheme_level_closing_final o S n).at g l 14) ((scheme_level_transition_upper o S n).at g l 14) ((core_projection_transport o).at g l 14) (core_projection_transfer o)
theorem core_projection_genus (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 15) fun F => PureShimuraBounds2.M.GeneralPrimePowerOrbit F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.hLtMulDivSucc.combine_good_reduction_bounds (F := (hxPolar^[15] F)) (S := S) (ground_iterated_scale g 15) (frobenius_characteristic_polynomial o) (frobenius_eigenvalue_bound o) (core_projection_galois o) (descent_model_exists o) (core_projection_index o) (core_projection_period o) ((scheme_level_transition_degree o S n).at g l 15) ((scheme_level_closing_final o S n).at g l 15) ((scheme_level_transition_upper o S n).at g l 15) ((core_projection_compactness o S n).at g l 15)
theorem core_projection_counting (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 16) fun F => PureShimuraBounds2.M.LevelSubgroupEtaleReduction F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.level_subgroup_etale_reduction_quantitative (ℱ := (hxPolar^[16] F)) (S := S) (ground_iterated_scale g 16) (frobenius_eigenvalue_bound o) (descent_group_action o) (descent_model_exists o) (descent_conjugacy o) ((frame_frobenius_assembly o).at g l 16) ((core_projection_orbit o S n).at g l 16) ((scheme_level_transition_degree o S n).at g l 16) ((frame_reduction_base_variant o).at g l 16) ((frame_scheme_orbit o S).at g l 16) ((scheme_level_closing_variant o S n).at g l 16) ((core_projection_genus o S n).at g l 16)
theorem core_projection_dimension (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 17) fun F => PureShimuraBounds2.M.SplitPrimeAllLevelHeckeSpec F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.Q.split_prime_hecke_effective (ℱ := (hxPolar^[17] F)) (S := S) (ground_iterated_scale g 17) (bridge_level_input o) (bridge_level_aux_input o) (bridge_level_step_input o) (descent_reduction_specs o) (frobenius_eigenvalue_bound o) (descent_galois_invariance o) (descent_field_restriction o) (descent_cocycle_trivial o) (descent_model_exists o) ((frame_descent_reduction_setup o).at g l 17) ((scheme_level_transition_upper o S n).at g l 17) ((scheme_level_field_height o S n).at g l 17) ((scheme_level_transition_degree o S n).at g l 17) ((frame_reduction_base_variant o).at g l 17) ((scheme_level_transition_final o S n).at g l 17) ((frame_scheme_orbit o S).at g l 17) ((frame_scheme_orbit_variant o S).at g l 17) ((scheme_level_closing_variant o S n).at g l 17) ((scheme_level_closing_final o S n).at g l 17) ((core_projection_counting o S n).at g l 17)
theorem core_projection_stabilizer (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 18) fun F => PureShimuraBounds2.M.EffectiveConductorInertiaBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.AuxiliaryGaloisFields.exists_log_bound_for_kernel_tower (ℱ := (hxPolar^[18] F)) (S := S) (ground_iterated_scale g 18) ((frame_number_field_extension o).at g l 18) ((scheme_level_number_field o S n).at g l 18) ((core_projection_dimension o S n).at g l 18)
theorem core_projection_volume (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 19 fun F => PureShimuraBounds2.X.EffectiveConductorInertiaBound F S :=
  fun F g l => PureShimuraBounds2.J.x_of_ground_relation_and_m (F := (hxPolar^[19] F)) (S := S) (ground_iterated_scale g 19) ((core_projection_stabilizer o S n).at g l 19)
theorem core_projection_bridge (o : Hypotheses) : PureShimuraBounds2.QuantitativeReduction.SegmentOutputBound :=
  PureShimuraBounds2.QuantitativeReduction.exit
theorem bridge_domain_derived (o : Hypotheses) : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds :=
  FinitenessBranchBridge.bridge_domain_derived (height_bridge_holds o)
theorem core_projection_summary (o : Hypotheses) : PureShimuraBounds2.X.uniformTraceDescentCondition :=
  PureShimuraBounds2.J.abs2 o.structureInput
theorem bridge_orbit_derived (o : Hypotheses) : PureShimura2.LatticeModel.boundedFiberWitnesses :=
  FinitenessBranchBridge.bridge_orbit_derived (height_bridge_holds o)
theorem bridge_filtration_derived (o : Hypotheses) : PureShimura2.LatticeModel.PeriodCoordinatesSatisfyDomain :=
  FinitenessBranchBridge.bridge_filtration_derived (height_bridge_holds o)
theorem core_projection_final (o : Hypotheses) : PureShimura2.Lattice3.EtaleChartUpwardClosed :=
  PureShimura2.Lattice3.SpanProof.property_transfers_to_overgroup
theorem m_frame_of_bounded_expansion (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 17) fun F => PureShimuraBounds2.M.DerivationKernelCondition F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.Reduction25.assembled_spec_quantitative (ℱ := (hxPolar^[17] F)) (S := S) (ground_iterated_scale g 17) (canonical_heights_finiteness o) (descent_period_lattice o) (descent_closing_upper o) (core_projection_chart o) (descent_model_exists o) ((scheme_level_transition_upper o S n).at g l 17) ((scheme_level_field_height o S n).at g l 17) ((scheme_level_transition_degree o S n).at g l 17) ((frame_scheme_orbit o S).at g l 17) ((scheme_level_closing_final o S n).at g l 17) ((core_projection_compactness o S n).at g l 17) ((core_projection_genus o S n).at g l 17) ((core_projection_counting o S n).at g l 17)
theorem m_aux_frame_of_bounded_expansion (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 17) fun F => PureShimuraBounds2.M.LocalLiftToCongruenceFrame F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.Q.local_lift_frame_effective (ℱ := (hxPolar^[17] F)) (S := S) (ground_iterated_scale g 17) (bridge_level_input o) (bridge_level_aux_input o) (bridge_level_step_input o) (descent_field_restriction o) (descent_cocycle_trivial o) (descent_model_exists o) ((frame_descent_reduction_setup o).at g l 17) ((scheme_level_transition_degree o S n).at g l 17) ((frame_reduction_base_variant o).at g l 17) ((scheme_level_transition_final o S n).at g l 17) ((frame_scheme_orbit o S).at g l 17) ((frame_scheme_orbit_variant o S).at g l 17) ((scheme_level_closing_variant o S n).at g l 17) ((core_projection_counting o S n).at g l 17)
theorem m_frame_step_eighteen (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 18) fun F => PureShimuraBounds2.M.NestedSplitFrobSimilitude F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.Q.torsion_reduction_effective (ℱ := (hxPolar^[18] F)) (S := S) (ground_iterated_scale g 18) (bridge_level_input o) (bridge_level_aux_input o) (bridge_level_step_input o) (frobenius_eigenvalue_bound o) (descent_galois_invariance o) (descent_model_exists o) (descent_conjugacy o) ((frame_descent_reduction_setup o).at g l 18) ((scheme_level_field_height o S n).at g l 18) ((frame_frobenius_assembly o).at g l 18) ((core_projection_orbit o S n).at g l 18) ((scheme_level_transition_degree o S n).at g l 18) ((frame_reduction_base_variant o).at g l 18) ((scheme_level_transition_final o S n).at g l 18) ((scheme_level_closing_variant o S n).at g l 18) ((core_projection_genus o S n).at g l 18) ((m_frame_of_bounded_expansion o S n).at g l 18) ((core_projection_dimension o S n).at g l 18) ((m_aux_frame_of_bounded_expansion o S n).at g l 18)
theorem m_frame_step_nineteen (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 19) fun F => PureShimuraBounds2.M.ExistsSplitFrobModelLift F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.Lattice3.combined_reduction_quantitative (ℱ := (hxPolar^[19] F)) (S := S) (ground_iterated_scale g 19) (frobenius_eigenvalue_bound o) (core_projection_final o) ((scheme_level_transition_upper o S n).at g l 19) ((core_projection_orbit o S n).at g l 19) ((scheme_level_transition_degree o S n).at g l 19) ((frame_reduction_base_variant o).at g l 19) ((frame_scheme_orbit o S).at g l 19) ((scheme_level_closing_variant o S n).at g l 19) ((scheme_level_closing_final o S n).at g l 19) ((core_projection_genus o S n).at g l 19) ((core_projection_counting o S n).at g l 19) ((m_frame_step_eighteen o S n).at g l 19)
theorem hw_le_uniform_bounds (o : Hypotheses) : PureShimura2.hwLe.UniformBounds2 :=
  PureShimura2.hwLe.span_le2 (frobenius_characteristic_polynomial o) (frobenius_trace_bound o) (frobenius_prime_to_p_torsion o) (frobenius_eigenvalue_bound o)
theorem lattice_property (o : Hypotheses) : PureShimura2.Lattice3.lift_preserves_integral_frob_congruence :=
  PureShimura2.Lattice3.P.of_eqOn (frobenius_eigenvalue_bound o)
theorem hw_le_assembly (o : Hypotheses) : PureShimura2.hwLe.FrobeniusCongruenceOrbitLift :=
  PureShimura2.hwLe.frobenius_orbit_lift_of_inputs (frobenius_characteristic_polynomial o) (frobenius_prime_to_p_torsion o) (frobenius_eigenvalue_bound o) (descent_period_lattice o) (lattice_property o)
theorem hw_le_fact (o : Hypotheses) : PureShimura2.hwLe.Level3OrbitRelationCriterion :=
  PureShimura2.hwLe.level3_orbit_relation_criterion_holds
theorem m_frame_step_five (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 5) fun F => PureShimuraBounds2.M.BoundedProjectorRealization F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.bounded_projector_realization_quant (ℱ := (hxPolar^[5] F)) (S := S) (ground_iterated_scale g 5) (bridge_domain_step_input o) (aux_final_consequence o) (descent_model_exists o) ((core_trailing_statement o).at g l 5) ((scheme_level_transition_final o S n).at g l 5)
theorem m_frame_step_seventeen (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 17) fun F => PureShimuraBounds2.M.Level3FrobFrameTransfer F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.level3_frob_frame_transfer_quant (ℱ := (hxPolar^[17] F)) (S := S) (ground_iterated_scale g 17) (bridge_level_input o) (bridge_level_aux_input o) (bridge_level_step_input o) (descent_model_exists o) ((frame_descent_reduction_setup o).at g l 17) ((scheme_level_transition_degree o S n).at g l 17) ((frame_reduction_base_variant o).at g l 17) ((scheme_level_transition_final o S n).at g l 17) ((frame_scheme_orbit o S).at g l 17) ((frame_scheme_orbit_variant o S).at g l 17) ((scheme_level_closing_variant o S n).at g l 17) ((core_projection_counting o S n).at g l 17)
theorem m_aux_frame_step_eighteen (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 18) fun F => PureShimuraBounds2.M.ModThreeReduction F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.hwLe.assembled_statement_quant (ℱ := (hxPolar^[18] F)) (S := S) (ground_iterated_scale g 18) (frobenius_eigenvalue_bound o) (hw_le_uniform_bounds o) (hw_le_assembly o) (hw_le_fact o) (descent_model_exists o) ((scheme_level_transition_upper o S n).at g l 18) ((core_projection_height o S).at g l 18) ((m_frame_step_five o S n).at g l 18) ((m_frame_step_seventeen o S n).at g l 18) ((core_projection_orbit o S n).at g l 18) ((scheme_level_transition_degree o S n).at g l 18) ((frame_reduction_base_variant o).at g l 18) ((frame_scheme_orbit o S).at g l 18) ((scheme_level_closing_final o S n).at g l 18) ((scheme_level_closing_variant o S n).at g l 18) ((core_projection_genus o S n).at g l 18)
theorem extend_lie_point_morphisms (o : Hypotheses) : PureShimura2.extendLie.PointMorphisms :=
  (PureShimuraBounds2.M.CoordPolynomial.degreeBlock (height_bridge_holds o)).1
theorem extend_lie_algebraic_integer_galois (o : Hypotheses) : PureShimura2.extendLie.hTwoLeC :=
  ((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (height_bridge_holds o)).2).1
theorem extend_lie_degree_block_part (o : Hypotheses) : PureShimura2.extendLie.FieldEmbeddingTransfer :=
  (((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (height_bridge_holds o)).2).2).1
theorem extend_lie_degree_block_piece (o : Hypotheses) : PureShimura2.extendLie.DiagonalAbsoluteValueEstimates :=
  ((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (height_bridge_holds o)).2).2).2).1
theorem extend_lie_degree_entry (o : Hypotheses) : PureShimura2.extendLie.ValuativeCertificate :=
  (((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (height_bridge_holds o)).2).2).2).2).1
theorem extend_lie_growth_statement (o : Hypotheses) : PureShimura2.extendLie.growthStatement :=
  ((((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (height_bridge_holds o)).2).2).2).2).2).1
theorem extend_lie_degree_component (o : Hypotheses) : PureShimura2.extendLie.ConjugateSubvarietyExistence :=
  (((((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (height_bridge_holds o)).2).2).2).2).2).2).1
theorem extend_lie_degree_family_entry (o : Hypotheses) : PureShimura2.extendLie.ConjugateSubvarietyRigidity :=
  ((((((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (height_bridge_holds o)).2).2).2).2).2).2).2).1
theorem extend_lie_inertia_finiteness (o : Hypotheses) : PureShimura2.extendLie.InertiaFiniteness :=
  (((((((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (height_bridge_holds o)).2).2).2).2).2).2).2).2).1
theorem extend_lie_witt_input (o : Hypotheses) : PureShimura2.extendLie.renamingAwayTransfer :=
  PureShimuraBounds2.M.CoordPolynomial.bounded_degree_separation (height_bridge_holds o)
theorem extend_lie_two_le (o : Hypotheses) : PureShimura2.extendLie.FormCharacterization :=
  PureShimura2.extendLie.hTwoLeX2.heights_statement_holds
theorem extend_lie_two_le_aux (o : Hypotheses) : PureShimura2.extendLie.FirstAuxIndex :=
  PureShimura2.extendLie.hTwoLeX2.leading_block_matrix_bound
theorem extend_lie_gradient_stability (o : Hypotheses) : PureShimura2.extendLie.hHost :=
  PureShimura2.extendLie.hTwoLeX2.ack_three_le_iterated_bound
theorem extend_lie_period_representation (o : Hypotheses) : PureShimura2.extendLie.PeriodRepresentationOfChartBounds :=
  PureShimura2.extendLie.R.cast_val_of_dvd
theorem extend_lie_regularity_bound (o : Hypotheses) : PureShimura2.extendLie.existsWeightZeroQuotient :=
  PureShimura2.extendLie.R.exists_etale_coord_derivations
theorem extend_lie_regularity (o : Hypotheses) : PureShimura2.extendLie.EtaleCoordinateProperties :=
  PureShimura2.extendLie.R.etale_coordinate_ring_properties
theorem extend_lie_auxiliary_statement (o : Hypotheses) : PureShimura2.extendLie.AnalyticEtaleLifting :=
  PureShimura2.extendLie.EtaleAnalyticContinuation.imp_of_const
theorem extend_lie_regularity_aux (o : Hypotheses) : PureShimura2.extendLie.HenselianLifting :=
  PureShimura2.extendLie.R.hElim2
theorem extend_lie_auxiliary (o : Hypotheses) : PureShimura2.extendLie.MixedArithmeticStatement :=
  PureShimura2.extendLie.point2
theorem extend_lie_degree_block_entry (o : Hypotheses) : PureShimura2.extendLie.GramDeterminantAndGenerationBounds :=
  ((((((((((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (height_bridge_holds o)).2).2).2).2).2).2).2).2).2).2).2).1
theorem extend_lie_degree_block_component (o : Hypotheses) : PureShimura2.extendLie.galoisConjugationCompatibility :=
  (((((((((((((PureShimuraBounds2.M.CoordPolynomial.degreeBlock (height_bridge_holds o)).2).2).2).2).2).2).2).2).2).2).2).2).1
theorem lie_extension_projection (o : Hypotheses) : PureShimura2.matrixSubring2.FrameChartExistence :=
  PureShimura2.matrixSubring2.P.frame_chart_exists
theorem c_core_input (o : Hypotheses) : PureShimuraBounds2.C.boundedChartFamilyExistence :=
  PureShimura2.extendLie.HeightBoundStatement3.bounded_chart_statement_of_inputs (extend_lie_period_representation o) (extend_lie_regularity_bound o) (extend_lie_regularity o) (extend_lie_auxiliary_statement o) (extend_lie_regularity_aux o) (extend_lie_auxiliary o) (extend_lie_degree_block_entry o) (extend_lie_degree_block_component o) (lie_extension_projection o)
theorem m_scheme_input (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.M.Level3GaloisActionLift S :=
  PureShimura2.isBoundedMeasurable2.uniform_level3_galois_lift S
theorem m_base_frame (o : Hypotheses) : Frame2 6 0 fun F => PureShimuraBounds2.M.ModelValuationUpperSpec F :=
  fun F g l => PureShimura2.extendLie.hDom5.model_valuation_upper_of_ground (ℱ := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem extend_lie_witt_polynomial (o : Hypotheses) : PureShimura2.extendLie.transferAcrossDomain :=
  PureShimuraBounds2.M.CoordPolynomial.move_imported_statement (height_bridge_holds o)
theorem aux_generator_reduction (o : Hypotheses) : PureShimura2.LinearGroup.WronskianGaloisEquivariance :=
  FinitenessBranchBridge.aux_generator_reduction (height_bridge_holds o)
theorem x_frame_four_add_eight_hundred (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (4 + 800) fun F => PureShimuraBounds2.X.GaloisEquivThetaRatios F S :=
  .intStep 4 (fun G => (hxPolar (hxPolar^[3] G))) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.H.everyAtom.norm2 (lie_comparison o) (lie_domain_fact o) (projective_theta_image_invariance2 o) (canonical_heights_finiteness o) (bounded_wronskian_power_expansion2 o) (aux_generator_input_fact o) (aux_generator_reduction o) (aux_generator_special_linear o) (size_bound o) (number_field_height_props o) (local_height_bound_from_regularity2 o) (local_expansion_product o) (polynomial_perturbation_bounds o) (lie_domain_transport_by_isomorphism o) (special_point_countability_and_density o) (chart_bound_scale o) (F := (hxPolar^[800] F)) (S := S) (ground_iterated_scale g 800) ((of_groundRelation n).at g l 800) ((frame_torsion_conclusion o).at g l 800) ((frame_torsion_large_shift o).at g l 800) ((frame_torsion_scheme_level o S n).at g l 800) ((frame_torsion_scheme_level_variant o S n).at g l 800)
theorem m_frame_eight_hundred_four (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 804 fun F => PureShimuraBounds2.M.GaloisEquivThetaRatios F S :=
  fun F g l => PureShimuraBounds2.M.galois_theta_ratio_of_variant (F := (hxPolar^[804] F)) (S := S) ((x_frame_four_add_eight_hundred o S n).at g l 804)
theorem m_aux_frame_eight_hundred_four (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 804 fun F => PureShimuraBounds2.M.SecondAuxIndex F S :=
  fun F g l => PureShimura2.extendLie.secondAux_of_firstAux (ℱ := (hxPolar^[804] F)) (S := S) (ground_iterated_scale g 804) (extend_lie_two_le_aux o) (extend_lie_witt_polynomial o) (frobenius_norm_bound2 o) ((m_frame_eight_hundred_four o S n).at g l 804) ((scheme_level_number_field o S n).at g l 804)
theorem lie_extension_witt_estimate (o : Hypotheses) : PureShimura2.matrixSubring2.RectangleKernelExistence :=
  PureShimuraBounds2.M.CoordPolynomial.rectangle_kernel_existence (height_bridge_holds o)
theorem m_initial_frame (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.M.RectangleKernelExistence F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.matrixSubring2.FinitenessStatement.rectangle_kernel_transfer (F := (hxPolar^[0] F)) (ground_iterated_scale g 0) (lie_extension_witt_estimate o)
theorem m_aux_frame_step_five (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 5) fun F => PureShimuraBounds2.M.BlockStatementFamily F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.block_statements_of_torsion_inputs (F := (hxPolar^[5] F)) (S := S) (torsion_values_level_bound o) (ground_iterated_scale g 5) ((frame_number_field_extension o).at g l 5) ((scheme_level_reduction o S n).at g l 5)
theorem lie_extension_auxiliary (o : Hypotheses) : PureShimura2.matrixSubring2.DomainPointsHaveHermitianLifts :=
  PureShimura2.matrixSubring2.chart_points_realized_holds
theorem special_point_fixing_automorphism (o : Hypotheses) : PureShimura2.LinearGroup.SpecialPointFixingAutomorphism :=
  FinitenessBranchBridge.special_point_fixing_automorphism (height_bridge_holds o)
theorem lie_extension_local_height_bound (o : Hypotheses) : PureShimura2.matrixSubring2.AlgebraicRelationProperty :=
  PureShimura2.matrixSubring2.P.int
theorem lie_extension_coordinate (o : Hypotheses) : PureShimura2.matrixSubring2.BoundedFrameMatrixExists :=
  PureShimuraBounds2.M.CoordPolynomial.mahler_torsion_statement (height_bridge_holds o)
theorem lie_extension_fact (o : Hypotheses) : PureShimura2.matrixSubring2.DiscreteValueAndLogHeightBounds :=
  PureShimura2.matrixSubring2.discrete_value_height_bounds_holds
theorem lie_extension_witt_component (o : Hypotheses) : PureShimura2.matrixSubring2.ChartDerivations2 :=
  PureShimuraBounds2.M.CoordPolynomial.mahler_frame_statement (height_bridge_holds o)
theorem lie_extension_basis (o : Hypotheses) : PureShimura2.matrixSubring2.BoundedLocalDataPrimes :=
  PureShimuraBounds2.M.CoordPolynomial.orbit_closedness_lie (height_bridge_holds o)
theorem lie_extension_coordinate_input (o : Hypotheses) : PureShimura2.matrixSubring2.DerivationFromBoundedRelations :=
  PureShimuraBounds2.M.CoordPolynomial.mahler_base_statement (height_bridge_holds o)
theorem lie_extension_coordinate_descent (o : Hypotheses) : PureShimura2.matrixSubring2.LocalStructureStatement :=
  PureShimura2.matrixSubring2.P.height_condition_of_subgroup_vanishing (n_side_input o) (domain_automorphism_properties o) (lie_extension_coordinate_input o)
theorem witt_coordinate_fact (o : Hypotheses) : PureShimura2.matrixSubring2.SemisimpleTorsionApproximation :=
  PureShimuraBounds2.M.CoordPolynomial.mahler_frame_bound (height_bridge_holds o)
theorem lie_extension_witt_fact (o : Hypotheses) : PureShimura2.matrixSubring2.equivariantFrameComparison :=
  PureShimuraBounds2.M.CoordPolynomial.mahler_base_bound (height_bridge_holds o)
theorem lie_extension_witt_coordinate (o : Hypotheses) : PureShimura2.matrixSubring2.RationalImageAndCanonicalHeightBound :=
  PureShimuraBounds2.M.CoordPolynomial.mahler_composed_statement (height_bridge_holds o)
theorem c_base_input (o : Hypotheses) : PureShimuraBounds2.C.existsNormalizedJetFrame :=
  PureShimura2.matrixSubring2.P.normalized_jet_frame_exists (n_side_input o) (domain_automorphism_properties o) (lie_extension_fact o) (lie_extension_coordinate_input o) (lie_extension_witt_coordinate o)
theorem c_aux_input (o : Hypotheses) : PureShimuraBounds2.C.realizedFrameIdentities :=
  PureShimuraBounds2.C.KillingFormPullback.killing_form_pullback_proportional
theorem c_frame_step_two (o : Hypotheses) : Frame2 6 (1 + 2) fun F => PureShimuraBounds2.C.genericDerivativeBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.C.GenericValueBounds.generic_derivative_bound_of_inputs (F := (hxPolar^[2] F)) (ground_iterated_scale g 2) ((frame_frobenius_transfer o).at g l 2) (lie_extension_fact o) ((frame_frobenius_combination o).at g l 2)
theorem c_frame_step_one (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.C.boundedGenericValueLocus F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.C.GenericValueBounds.bounded_generic_value_locus_of_inputs (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((frame_frobenius_transfer o).at g l 1) ((frame_k_setup o).at g l 1) ((frame_reduction_base_transfer o).at g l 1)
theorem c_j_frame_three (o : Hypotheses) : Frame2 6 3 fun F => PureShimuraBounds2.C.J.PointCountHypotheses F :=
  fun F g l => ⟨(ground_iterated_scale g 3), (complex_equivalence_extension_holds o), (k_field_degree_bound o), (k_field_height_bound o), ((frame_frobenius_transfer o).at g l 3), ((c_frame_step_two o).at g l 3), ((c_frame_step_one o).at g l 3)⟩
theorem lie_extension_witt_input (o : Hypotheses) : PureShimura2.matrixSubring2.PrimeToPTorsionGeneration :=
  PureShimuraBounds2.M.CoordPolynomial.mahler_generation_condition (height_bridge_holds o)
theorem c_structure_input (o : Hypotheses) : PureShimuraBounds2.C.jacobianPowerRepresentation :=
  PureShimuraBounds2.C.DifferentialLifts.jacobian_eq_const_mul_det_pow (lie_comparison o) (lie_domain_fact o) (projective_theta_image_invariance2 o) (defining_matrix_height_bound3 o) (bridge_level_setup o) (lie_extension_witt_component o) (lie_extension_basis o)
theorem c_base_frame (o : Hypotheses) : Frame2 6 0 fun F => PureShimuraBounds2.C.shortJetRepresentations F :=
  fun F g l => PureShimuraBounds2.C.DifferentialLifts.assemble_differential_row_bounds (projective_theta_image_invariance2 o) (defining_matrix_height_bound3 o) (lie_extension_witt_input o) (witt_coordinate_fact o) (c_structure_input o) (c_aux_input o) (hxPolar^[0] F) (ground_iterated_scale g 0)
theorem c_frame_step_three (o : Hypotheses) : Frame2 6 (1 + 3) fun F => PureShimuraBounds2.C.boundedRowTransition F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.C.GenericValueBounds.ackermannBound2 (F := (hxPolar^[3] F)) (ground_iterated_scale g 3) ((frame_frobenius_transfer o).at g l 3) (lie_extension_fact o) ((frame_k_setup o).at g l 3) ((c_frame_step_two o).at g l 3)
theorem c_core_data (o : Hypotheses) : PureShimuraBounds2.C.adjointStabilityOfLevelThree :=
  PureShimuraBounds2.C.KillingFormPullback.assemble_killing_form_consequences (theta_descent_nested_statement o) (bounded_symplectic_diagonalization3 o) (finiteness_input_fact2 o)
theorem c_aux_data (o : Hypotheses) : PureShimuraBounds2.C.jetRowReconstruction :=
  PureShimuraBounds2.C.jet_row_reconstruction_of_inputs (n_side_input o) (domain_automorphism_properties o) (canonical_heights_finiteness o) (lie_extension_coordinate_input o) (c_core_data o)
theorem c_frame_step_four (o : Hypotheses) : Frame2 6 (1 + 4) fun F => PureShimuraBounds2.C.boundedPairingNumerators F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.C.J.bounded_pairing_numerators_of_inputs (F := (hxPolar^[4] F)) ((c_j_frame_three o).at g l 4) (canonical_heights_finiteness o) ((frame_frobenius_setup o).at g l 4) ((frame_k_setup o).at g l 4) ((c_base_frame o).at g l 4) ((c_frame_step_three o).at g l 4) (c_aux_data o) (c_base_input o) (c_aux_input o)
theorem c_frame_step_five (o : Hypotheses) : Frame2 6 (1 + 5) fun F => PureShimuraBounds2.C.boundedTransformNumerators F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.C.EffectiveBounds2.bounded_transform_numerators_of_inputs (F := (hxPolar^[5] F)) (ground_iterated_scale g 5) ((frame_frobenius_transfer o).at g l 5) (lie_extension_coordinate_descent o) (c_base_input o) (c_aux_input o) ((frame_frobenius_setup o).at g l 5) ((frame_k_setup o).at g l 5) ((c_frame_step_two o).at g l 5) ((c_base_frame o).at g l 5) ((c_frame_step_four o).at g l 5)
theorem c_frame_step_six (o : Hypotheses) : Frame2 6 (1 + 6) fun F => PureShimuraBounds2.C.boundedFrameReductionCover F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.C.LocalCoordinateBounds.assemble_local_coordinate_estimates (F := (hxPolar^[6] F)) (scale_factor_fact o) (special_point_fixing_automorphism o) (lie_extension_local_height_bound o) (lie_extension_coordinate o) (lie_extension_fact o) (lie_extension_auxiliary o) (lie_extension_witt_component o) (lie_extension_basis o) (lie_extension_coordinate_descent o) (witt_coordinate_fact o) (lie_extension_witt_fact o) (c_base_input o) (c_aux_input o) (ground_iterated_scale g 6) ((frame_frobenius_setup o).at g l 6) ((frame_k_setup o).at g l 6) ((c_frame_step_two o).at g l 6) ((c_frame_step_four o).at g l 6) ((c_frame_step_five o).at g l 6)
theorem c_aux_base_frame (o : Hypotheses) : Frame2 6 0 fun F => PureShimuraBounds2.C.boundedNumberFieldGenerators F :=
  fun F g l => PureShimuraBounds2.C.EffectiveBounds2.bounded_field_generators_of_growth (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem k_core_input (o : Hypotheses) : PureShimuraBounds2.K.boundedIntegralKernelStatement :=
  PureShimuraBounds2.K.AuxiliaryGaloisFields.bounded_integral_kernel_holds (k_index_lower_bound o)
theorem j_frame_at_thirty_one (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.J.DominatesAckIterates 31 F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.J.iterate99_dominates_ack_iterates (ground_iterated_scale g 0)
theorem c_frame_one (o : Hypotheses) : Frame2 6 1 fun F => PureShimuraBounds2.C.uniformFactorialLocalization F :=
  fun F g l => PureShimuraBounds2.baseError.exists_poly_derivation_extends (F := (hxPolar^[1] F)) (k_core_input o) (core_lattice_index_bound o) (k_index_upper_bound o) ((j_frame_at_thirty_one o).at g l 1)
theorem c_initial_frame (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.C.effectiveEtaleChartLifting F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.C.BoxRow.effective_etale_lifting_of_growth (core_lattice_index_bound o) (base_frame_input o) (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem c_frame_step_seven (o : Hypotheses) : Frame2 6 (1 + 7) fun F => PureShimuraBounds2.C.effectiveArithmeticModelExistence F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.matrixSubring2.hFamilyBound2.N.assembled_bound_of_inputs (F := (hxPolar^[7] F)) (ground_iterated_scale g 7) (lie_extension_auxiliary o) ((c_frame_step_six o).at g l 7) ((c_aux_base_frame o).at g l 7) ((c_frame_one o).at g l 7) ((c_initial_frame o).at g l 7)
theorem m_frame_step_804 (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 804) fun F => PureShimuraBounds2.M.GradedFamilyAuxiliaryData F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.graded_family_of_auxiliary_results (F := (hxPolar^[804] F)) (S := S) (extend_lie_point_morphisms o) (extend_lie_algebraic_integer_galois o) (extend_lie_degree_block_part o) (extend_lie_degree_block_piece o) (extend_lie_degree_entry o) (extend_lie_growth_statement o) (extend_lie_degree_component o) (extend_lie_degree_family_entry o) (extend_lie_inertia_finiteness o) (frobenius_eigenvalue_bound o) (reduction_specs_good_reduction o) (reduction_specs_lift o) (reduction_specs_isogeny o) (frobenius_trace_bound o) (descent_model_exists o) (extend_lie_witt_input o) (extend_lie_two_le o) (extend_lie_two_le_aux o) (extend_lie_gradient_stability o) (frobenius_norm_multiplicative o) (c_core_input o) (ground_iterated_scale g 804) (m_scheme_input o S) ((scheme_level_transition_upper o S n).at g l 804) ((frame_reduction_base_conclusion o).at g l 804) ((scheme_level_closing_final o S n).at g l 804) ((scheme_level_transition_final o S n).at g l 804) ((m_base_frame o).at g l 804) ((m_aux_frame_eight_hundred_four o S n).at g l 804) ((scheme_level_number_field o S n).at g l 804) ((m_initial_frame o).at g l 804) ((m_aux_frame_step_five o S n).at g l 804) ((c_frame_step_seven o).at g l 804)
theorem finiteness_branch_input2 (o : Hypotheses) : PureShimura2.IsPrimrecBoundedIndex.EtaleChartLiftingStatement :=
  PureShimura2.IsPrimrecBoundedIndex.etaleChartLifting_holds
theorem finiteness_branch_aux (o : Hypotheses) : PureShimura2.IsPrimrecBoundedIndex.AnalyticCurveStatement :=
  PureShimura2.IsPrimrecBoundedIndex.filteredWindow
theorem hom_family_base_input (o : Hypotheses) : PureShimura2.HeightCountStatement.etaleChartUniqueLiftInput :=
  PureShimura2.HeightCountStatement.IsRelated2.etale_chart_unique_lift
theorem hom_family_aux_input (o : Hypotheses) : PureShimura2.HeightCountStatement.residueEtaleJacobianSelection :=
  PureShimura2.HeightCountStatement.IsRelated2.exists_symmetric_section
theorem hom_family_structure (o : Hypotheses) : PureShimura2.HeightCountStatement.congruenceInvariantFrameRigidity :=
  PureShimura2.HeightCountStatement.congruence_invariant_frame_rigidity
theorem hom_family_data (o : Hypotheses) : PureShimura2.HeightCountStatement.frameRelationCongruenceInvariance :=
  PureShimura2.HeightCountStatement.frame_relation_congruence_invariance
theorem hom_family_aux_data (o : Hypotheses) : PureShimura2.HeightCountStatement.AdaptedValuationEstimates :=
  PureShimuraBounds2.M.CoordPolynomial.adapted_estimates_variant (height_bridge_holds o)
theorem hom_family_common_input (o : Hypotheses) : PureShimura2.HeightCountStatement.integralHomogeneousDescent :=
  PureShimura2.HeightCountStatement.integral_homogeneous_descent_direct
theorem induced_hom_family_exists (o : Hypotheses) : PureShimura2.HeightCountStatement.InducedHomFamilyExists :=
  PureShimuraBounds2.M.CoordPolynomial.combined_lattice_statement
theorem number_field_integrality_frame (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.LatticeExpressionJoinBound.TorsionReductionRigidity F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.AlgebraicCoordinateCalculus.sector_and_auxiliary_inputs (F := (hxPolar^[0] F)) (G := (hxPolar (hxPolar^[0] F))) ⟨ground_iterated_scale g 0, fun _ => le_rfl⟩
theorem m_frame_step_one (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.M.FrobHodgeFrameDivisibility F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.HeightCountStatement.key_dichotomy (ℱ := (hxPolar^[1] F)) (ground_iterated_scale g 1) (bridge_orbit_aux_input o) ((frame_number_field_transfer o).at g l 1) ((frame_lie_trace_step o).at g l 1) ((number_field_integrality_frame o).at g l 1)
theorem m_scheme_frame_step_five (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 5) fun F => PureShimuraBounds2.M.ExistsFrobFrameOperator F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimura2.HeightCountStatement.N.effective_frob_reduction_assembly (ℱ := (hxPolar^[5] F)) (S := S) (ground_iterated_scale g 5) (finiteness_branch_input2 o) (finiteness_branch_aux o) (frobenius_eigenvalue_bound o) (hom_family_base_input o) (hom_family_aux_input o) (hom_family_structure o) (hom_family_data o) (hom_family_aux_data o) (hom_family_common_input o) (induced_hom_family_exists o) ((scheme_level_transition_degree o S n).at g l 5) ((m_frame_step_one o).at g l 5)
theorem defining_matrix_height_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 805) fun F => PureShimuraBounds2.X.DefiningMatrixHeightBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.M.defining_matrix_height_bound_assembly (F := (hxPolar^[805] F)) (S := S) (descent_model_exists o) (ground_iterated_scale g 805) ((scheme_level_field_height o S n).at g l 805) ((scheme_level_transition_degree o S n).at g l 805) ((m_frame_step_nineteen o S n).at g l 805) ((m_aux_frame_step_eighteen o S n).at g l 805) ((m_frame_step_804 o S n).at g l 805) ((m_scheme_frame_step_five o S n).at g l 805)
theorem scheme_frame_step_806 (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 806) fun F => PureShimuraBounds2.QuantitativeReduction.hasUniformReductionData F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.QuantitativeReduction.BoundedMatrixModels.norm_sq_variation_bounds (F := (hxPolar^[806] F)) (S := S) (bridge_orbit_derived o) (bridge_filtration_derived o) (ground_iterated_scale g 806) ((of_groundRelation n).at g l 806) ((frame_integral_extension o).at g l 806) ((defining_matrix_height_bound o S n).at g l 806) ((scheme_level_transition_upper o S n).at g l 806)
theorem x_frame_step_four (o : Hypotheses) : Frame2 6 (1 + 4) fun F => PureShimuraBounds2.X.uniformPeriodModelSizeTransfer F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.J.iterate99_bound_of_integrality (F := (hxPolar^[4] F)) (ground_iterated_scale g 4) ((frame_integral_extension o).at g l 4) ((frame_integrality_extension o).at g l 4)
theorem point_stabilizer_descent_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.FiniteDegreeClosureCardBound :=
  FinitenessBranchBridge.point_stabilizer_descent_input (height_bridge_holds o)
theorem point_stabilizer_descent_aux (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.ThetaAdditionFormula :=
  FinitenessBranchBridge.point_stabilizer_descent_aux (height_bridge_holds o)
theorem stabilizers_rational (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.BoundedDegreeAlgebraicRelations :=
  FinitenessBranchBridge.stabilizers_rational (height_bridge_holds o)
theorem stabilizer_induced_hom_family (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.InducedHomFamilyExists :=
  FinitenessBranchBridge.stabilizer_induced_hom_family (height_bridge_holds o)
theorem effective_stabilizer_input (o : Hypotheses) : PureShimuraBounds2.EffectiveStabilizerBounds.explicitStabilizerConstants :=
  PureShimura2.GeometricPointStabilizers.hFamilyBound2.effective_stabilizer_bounds_assembly (projective_theta_image_invariance2 o) (chart_bound_scale o) (point_stabilizer_descent_input o) (point_stabilizer_descent_aux o) (stabilizers_rational o) (stabilizer_induced_hom_family o) (finitely_generated_base o) (theta_algebraicity_from_torsion o) (polynomial_perturbation_bounds o) (frame_product_expansion_norm_bounds o) (binary_polynomial_input o)
theorem witness_bound_aux (o : Hypotheses) : PureShimura2.W.siegelKernelSpanBound :=
  FinitenessBranchBridge.witness_bound_aux (height_bridge_holds o)
theorem three_term_stabilizer_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.ModularFormSpaceAxioms :=
  FinitenessBranchBridge.three_term_stabilizer_input (height_bridge_holds o)
theorem double_cover_with_small_boundary (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.DoubleCoverWithSmallBoundary S :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.explicit_elimination_assembly (projective_theta_image_invariance2 o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (witness_bound_aux o) (three_term_stabilizer_input o) S
theorem effective_stabilizer_aux (o : Hypotheses) : PureShimuraBounds2.EffectiveStabilizerBounds.TwistedTorsionFiberOfHeightBounds :=
  PureShimura2.LinearGroup.HeightBoundedSubspaces.twisted_torsion_fiber_bound
theorem effective_stabilizer_data (o : Hypotheses) : PureShimuraBounds2.EffectiveStabilizerBounds.reductionStabilizerBound :=
  PureShimura2.GeometricPointStabilizers.bigN.small_nonvanishing_point_exists
theorem integral_coefficient_descent_input (o : Hypotheses) : PureShimuraBounds2.Ackermann2.valuationToIntegralVectorBounds :=
  PureShimuraBounds2.Ackermann2.PolynomialGrowthEstimates.uniform_integral_vector_bound
theorem valuation_matrix_initial_frame (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.ValuationMatrixBounds.BoundedGenericLift2 F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.auxiliaryBound_scale (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem double_coset_frame_step_one (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.EffectiveBounds3.uniformIntegralVectorBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (integral_coefficient_descent_input o) (hxPolar^[1] F) (ground_iterated_scale g 1) ((valuation_matrix_initial_frame o).at g l 1)
theorem valuation_matrix_scheme_frame (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 10) fun F => PureShimuraBounds2.ValuationMatrixBounds.ThetaChartLocalInvertibility F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3.jacobianBound_scale (defining_matrix_height_bound3 o) (F := (hxPolar^[10] F)) (S := S) (ground_iterated_scale g 10) ((scheme_level_torsion_bound o S n).at g l 10) ((scheme_level_height_bound o S n).at g l 10) ((scheme_level_orbit_bound o S n).at g l 10) ((frame_theta_chart_transfer o).at g l 10) ((frame_valuation_transfer o).at g l 10)
theorem double_coset_scheme_frame (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 11) fun F => PureShimuraBounds2.EffectiveBounds3.uniformStabilizerWitnessBound S F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveBounds3.uniform_stabilizer_witness_bound (base_frame_input o) (polynomial_perturbation_bounds o) (effective_stabilizer_input o) (core_volume_comparison o) (effective_stabilizer_aux o) (effective_stabilizer_data o) (core_lattice_reduction_step o) (F := (hxPolar^[11] F)) (S := S) (ground_iterated_scale g 11) ((of_groundRelation n).at g l 11) ((frame_torsion_setup o).at g l 11) ((frame_theta_chart_transfer o).at g l 11) ((frame_valuation_transfer o).at g l 11) ((double_coset_frame_step_one o).at g l 11) ((scheme_level_index_bound o S n).at g l 11) ((valuation_matrix_scheme_frame o S n).at g l 11)
theorem stabilizer_scheme_input (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.thetaComparisonOfDegreeBounds S :=
  PureShimuraBounds2.EffectiveStabilizerBounds.seq2 (model_valuation_lower_bound o) S
theorem stabilizer_scheme_aux (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.consequencesOfThetaComparison S :=
  PureShimuraBounds2.EffectiveStabilizerBounds.derive_theta_comparison_consequences (chart_bound_scale o) S
theorem x_initial_frame (o : Hypotheses) : Frame2 6 (1 + 0) fun F => PureShimuraBounds2.X.uniformDimensionWitnessBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.WeightedTensor.model_bridge_growth_bound (model_valuation_lower_bound o) (F := (hxPolar^[0] F)) (ground_iterated_scale g 0)
theorem valuation_chart_input (o : Hypotheses) : PureShimura2.hLtMulDivSucc.derivationExtends :=
  FinitenessBranchBridge.valuation_chart_input (height_bridge_holds o)
theorem finiteness_base_input (o : Hypotheses) : PureShimura2.hLtMulDivSucc.ChartBallJacobianDetBound :=
  FinitenessBranchBridge.finiteness_base_input (height_bridge_holds o)
theorem w_comparison_input (o : Hypotheses) : PureShimura2.W.zeroTubeVolumeBound :=
  FinitenessBranchBridge.w_comparison_input (height_bridge_holds o)
theorem period_repr_of_chart_bounds (o : Hypotheses) : PureShimura2.hLtMulDivSucc.PeriodRepresentationOfChartBounds :=
  FinitenessBranchBridge.period_repr_of_chart_bounds (height_bridge_holds o)
theorem valuation_period_input (o : Hypotheses) : PureShimura2.hLtMulDivSucc.DenseTransverseLinearMaps :=
  FinitenessBranchBridge.valuation_period_input (height_bridge_holds o)
theorem pow_div_scheme_input (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.hPowDiv2.thetaFrameFromSpanningSections S :=
  FinitenessBranchBridge.pow_div_scheme_input (height_bridge_holds o) S
theorem w_scheme_input (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimura2.W.RationalImageAndCanonicalHeightBound S :=
  FinitenessBranchBridge.w_scheme_input (height_bridge_holds o) S
theorem x_scheme_frame_784 (o : Hypotheses) (S : PureShimura2.Scheme2) : Frame2 6 (784 + 0) fun F => PureShimuraBounds2.X.uniformAuxiliaryCoordinateData F S :=
  .intStep 784 (fun G => (hxPolar^[784] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.CoreInputAssembly.scheme_bound_of_auxiliary_inputs (core_auxiliary_count_bound o) (model_valuation_upper_bound o) (valuation_chart_input o) (finiteness_base_input o) (model_unit_jacobian_minor o) (w_comparison_input o) (period_repr_of_chart_bounds o) (valuation_period_input o) S (pow_div_scheme_input o S) (w_scheme_input o S) (hxPolar^[0] F) (ground_iterated_scale g 0)
theorem stabilizer_frame_step_784 (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 784) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.stabilizerWitnessBounds F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.witness_bounds_of_inputs (F := (hxPolar^[784] F)) (S := S) (stabilizer_scheme_input o S) (stabilizer_scheme_aux o S) (ground_iterated_scale g 784) ((of_groundRelation n).at g l 784) ((x_initial_frame o).at g l 784) ((x_scheme_frame_784 o S).at g l 784) ((frame_descent_assembly o).at g l 784)
theorem x_double_cover_small_boundary (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 785) fun F => PureShimuraBounds2.X.DoubleCoverWithSmallBoundary F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.joint_consequence_of_inputs (F := (hxPolar^[785] F)) (S := S) (effective_stabilizer_input o) (double_cover_with_small_boundary o S) (ground_iterated_scale g 785) ((of_groundRelation n).at g l 785) ((double_coset_scheme_frame o S n).at g l 785) ((stabilizer_frame_step_784 o S n).at g l 785)
theorem finite_double_coset_input (o : Hypotheses) : PureShimuraBounds2.EffectiveBounds3.factorialSpanModulusBound :=
  PureShimuraBounds2.EffectiveBounds3.IntegralSpansAndAdjointDegrees.tailWittPolynomial
theorem finite_double_coset_aux (o : Hypotheses) : PureShimuraBounds2.EffectiveBounds3.adjointPolynomialDegreeBound :=
  PureShimuraBounds2.EffectiveBounds3.IntegralSpansAndAdjointDegrees.adjoint_polynomial_degree_bound
theorem padic_valuation_base (o : Hypotheses) : PureShimura2.EffectiveLieBound.ComponentProjectionExists :=
  FinitenessBranchBridge.padic_valuation_base (height_bridge_holds o)
theorem effective_stabilizer_base (o : Hypotheses) : PureShimuraBounds2.EffectiveStabilizerBounds.projectionStabilizerBound :=
  PureShimura2.GeometricPointStabilizers.SpectrumMaximizingElements.explicit_spectrum_assembly (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (lie_domain_transport_by_isomorphism o) (padic_valuation_base o)
theorem subgroup_closure_rationality (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.SubgroupClosureAndRationality :=
  FinitenessBranchBridge.subgroup_closure_rationality (height_bridge_holds o)
theorem residue_power_lifting2 (o : Hypotheses) : PureShimura2.hEAux7.ResiduePowerLifting :=
  FinitenessBranchBridge.residue_power_lifting2 (height_bridge_holds o)
theorem projection_bounds_lift (o : Hypotheses) : PureShimura2.hEAux7.arithmeticGroupFacts :=
  FinitenessBranchBridge.projection_bounds_lift (height_bridge_holds o)
theorem effective_stabilizer_aux_data (o : Hypotheses) : PureShimuraBounds2.EffectiveStabilizerBounds.simpleDomainStabilizerBound :=
  PureShimura2.hEAux7.CellAssignment.effective_stabilizer_core_bound (subgroup_closure_rationality o) (residue_power_lifting2 o) (projection_bounds_lift o)
theorem point_stabilizer_base_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.ModularFormPullback :=
  FinitenessBranchBridge.point_stabilizer_base_input (height_bridge_holds o)
theorem uniform_restricted_stabilizer2 (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.uniformRestrictedStabilizerBound S :=
  PureShimura2.GeometricPointStabilizers.PullbackFixedSpaces.effective_stabilizer_scheme_bound (projective_theta_image_invariance2 o) (chart_bound_scale o) (finitely_generated_base o) (theta_algebraicity_from_torsion o) (frame_product_expansion_norm_bounds o) (binary_polynomial_input o) (point_stabilizer_base_input o) (point_stabilizer_descent_input o) S
theorem integral_coefficient_descent_aux (o : Hypotheses) : PureShimuraBounds2.Ackermann2.uniformAuxiliaryGeneratorBound :=
  PureShimura2.LinearGroup.HeightBoundedSubspaces.integral_descent_of_height_bounds
theorem stabilizer_frame_step_four (o : Hypotheses) : Frame2 6 (1 + 4) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.mainStatement F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.hDist7 (F := (hxPolar^[4] F)) (integral_coefficient_descent_aux o) (core_lattice_reduction_step o) (effective_stabilizer_aux o) (effective_stabilizer_data o) (core_volume_comparison o) (ground_iterated_scale g 4) ((frame_integral_assembly o).at g l 4) ((double_coset_frame_step_one o).at g l 4)
theorem rank_structure (o : Hypotheses) : ZilberPinkReduction.AdaptedProfileScheme :=
  FinitenessBranchBridge.rank_structure (height_bridge_holds o)
theorem x_uniform_restricted_stabilizer (o : Hypotheses) : Frame2 6 (1 + 784) fun F => PureShimuraBounds2.X.uniformRestrictedStabilizerBound F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => Nonempty.elim (rank_structure o) fun S => PureShimuraBounds2.EffectiveStabilizerBounds.uniform_bound_of_inputs (F := (hxPolar^[784] F)) (S := S) (base_frame_input o) (finite_double_coset_input o) (finite_double_coset_aux o) (effective_stabilizer_base o) (effective_stabilizer_aux_data o) (uniform_restricted_stabilizer2 o S) (ground_iterated_scale g 784) ((stabilizer_frame_step_four o).at g l 784) ((x_scheme_frame_784 o S).at g l 784)
theorem x_scheme_frame_785 (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 785 fun F => PureShimuraBounds2.X.uniformThetaTransportBound F S :=
  fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.hkBound7 (F := (hxPolar^[785] F)) (S := S) ((stabilizer_frame_step_784 o S n).at g l 785)
theorem x_frame_step_807 (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 807) fun F => PureShimuraBounds2.X.uniformPrimeIndexedPeriodBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.QuantitativeReduction.iterated_reduction_of_segment_bounds (core_projection_bridge o) (bridge_domain_derived o) (core_projection_summary o) (F := (hxPolar^[807] F)) (S := S) (ground_iterated_scale g 807) (PureShimuraBounds2.J.hMulBound7.at g l 807) ((of_groundRelation n).at g l 807) ((scheme_frame_step_806 o S n).at g l 807) ((x_frame_step_four o).at g l 807) ((x_double_cover_small_boundary o S n).at g l 807) ((x_uniform_restricted_stabilizer o).at g l 807) ((x_scheme_frame_785 o S n).at g l 807) ((x_frame_four_add_eight_hundred o S n).at g l 807)
theorem x_scheme_frame_808 (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 808 fun F => PureShimuraBounds2.X.transfersDomainBound F S :=
  fun F g l => PureShimuraBounds2.J.transfers_domain_bound (F := (hxPolar^[808] F)) (S := S) (number_field_denominator_bound o) (ground_iterated_scale g 808) ((of_groundRelation n).at g l 808) ((core_projection_volume o S n).at g l 808) ((x_frame_step_807 o S n).at g l 808)
theorem bridge_domain_consequence (o : Hypotheses) : PureShimura2.PadicFrobeniusLift.CoordinateDenominatorBound :=
  FinitenessBranchBridge.bridge_domain_consequence (height_bridge_holds o)
theorem effective_conductor_inertia_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound :=
  FinitenessBranchBridge.effective_conductor_inertia_bound (height_bridge_holds o)
theorem three_term_base_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.TorusDecompositionFacts :=
  FinitenessBranchBridge.three_term_base_input (height_bridge_holds o)
theorem height_size_comparison (o : Hypotheses) : PureShimura2.LinearGroup.HeightSizeComparisons :=
  FinitenessBranchBridge.height_size_comparison (height_bridge_holds o)
theorem stabilizer_scheme_data (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.correspondenceStabilizerBound S :=
  PureShimuraBounds2.EffectiveStabilizerBounds.assemble_reconstruction_input (three_term_base_input o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (lie_domain_transport_by_isomorphism o) (integral_scaling_height_bound2 o) (aux_generator_base_input o) (aux_generator_field o) (minimal_lie_domain_galois_transport o) (paired_coordinates_cut_out_by_torsion o) (size_bound o) (bounded_symplectic_diagonalization3 o) (height_size_comparison o) (valuation_matrix_bounds3 o) S
theorem number_field_integrality_frame_five (o : Hypotheses) : Frame2 6 5 fun F => PureShimuraBounds2.LatticeExpressionJoinBound.boundedEmbeddingWithoutPeriodRep F :=
  fun F g l => PureShimuraBounds2.LatticeExpressionJoinBound.nonperiodic_case_of_period_bounds (F := (hxPolar^[5] F)) ((frame_integrality_conclusion o).at g l 5)
theorem double_coset_frame_step_five (o : Hypotheses) : Frame2 6 (1 + 5) fun F => PureShimuraBounds2.EffectiveBounds3.boundedFactorizationOnMinimalSpaces F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveBounds3.DomainPointBounds.copyIndex (F := (hxPolar^[5] F)) (ground_iterated_scale g 5) ((frame_base_lie_normalization o).at g l 5) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (bounded_symplectic_diagonalization3 o) (bridge_chart_premise o) ((frame_descent_combination o).at g l 5) ((number_field_integrality_frame_five o).at g l 5) ((frame_lie_setup o).at g l 5)
theorem integral_coefficient_descent_data (o : Hypotheses) : PureShimuraBounds2.Ackermann2.homomorphismBoundFromThetaPairs :=
  PureShimura2.Top.KernelBound.homogeneous_trans
theorem coefficient_descent_scheme_frame (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 0) fun F => PureShimuraBounds2.Ackermann2.matrixTracedHeight F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (integral_coefficient_descent_data o) (integral_descent_index_bound o) (hxPolar^[0] F) S (ground_iterated_scale g 0) ((of_groundRelation n).at g l 0)
theorem point_stabilizer_aux_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.frameTransportUnderBasisChange :=
  FinitenessBranchBridge.point_stabilizer_aux_input (height_bridge_holds o)
theorem stabilizer_scheme_base (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.coordinateStabilizerBound S :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.translate_counting_assembly (projective_theta_image_invariance2 o) (degree_height_comparison o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (point_stabilizer_aux_input o) S
theorem aux_generator_point_morphisms (o : Hypotheses) : PureShimura2.LinearGroup.PointMorphisms :=
  FinitenessBranchBridge.aux_generator_point_morphisms (height_bridge_holds o)
theorem aux_generator_estimate (o : Hypotheses) : PureShimura2.LinearGroup.Transfer4 :=
  FinitenessBranchBridge.aux_generator_estimate (height_bridge_holds o)
theorem aux_generator_statement (o : Hypotheses) : PureShimura2.LinearGroup.ChartVariationExists :=
  FinitenessBranchBridge.aux_generator_statement (height_bridge_holds o)
theorem stabilizer_scheme_aux_data (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.schemeStabilizerBound S :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.explicit_counting_assembly (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (lie_domain_transport_by_isomorphism o) (algebraic_integer_galois2 o) (aux_generator_base_input o) (aux_generator_point_morphisms o) (minimal_lie_domain_galois_transport o) (aux_generator_bound o) (bounded_symplectic_diagonalization3 o) (aux_generator_estimate o) (size_bound o) (aux_generator_statement o) (valuation_matrix_bounds3 o) S
theorem point_stabilizer_structure_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.LevelSubgroupEtaleReduction :=
  FinitenessBranchBridge.point_stabilizer_structure_input (height_bridge_holds o)
theorem stabilizer_scheme_structure (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.combinedStabilizerBound S :=
  PureShimura2.GeometricPointStabilizers.SpecialPointTorsion.explicit_local_expansion_assembly (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (local_expansion_product o) (point_stabilizer_structure_input o) S
theorem stabilizer_frame_step_786 (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 786) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.combinedWitnessForAll F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.combined_witness_bounds (F := (hxPolar^[786] F)) (S := S) (effective_stabilizer_input o) (stabilizer_scheme_base o S) (stabilizer_scheme_aux_data o S) (stabilizer_scheme_structure o S) (ground_iterated_scale g 786) ((of_groundRelation n).at g l 786) ((stabilizer_frame_step_four o).at g l 786) ((x_scheme_frame_784 o S).at g l 786) ((x_double_cover_small_boundary o S n).at g l 786)
theorem galois_trace_descent_input (o : Hypotheses) : PureShimuraBounds2.Setup6.frameworkImpliesTowerBounds :=
  PureShimuraBounds2.Setup6.combined_trace_descent_consequences
theorem quadratic_projection_bound (o : Hypotheses) : PureShimura2.QuadraticProjectionBound :=
  FinitenessBranchBridge.quadratic_projection_bound (height_bridge_holds o)
theorem aux_generator_comparison (o : Hypotheses) : PureShimura2.LinearGroup.BlockStatementFamily :=
  FinitenessBranchBridge.aux_generator_comparison (height_bridge_holds o)
theorem galois_trace_descent_scheme (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.Setup6.singleTowerBoundStatement S :=
  ((galois_trace_descent_input o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (lie_domain_transport_by_isomorphism o) (adapted_polynomial_basis2 o) (quadratic_projection_bound o) (aux_generator_comparison o) (bridge_domain_consequence o) (effective_conductor_inertia_bound o) (core_lattice_reduction_step o) S (scheme_padic_comparison o S) (scheme_binary_valuation o S) (three_term_base_input o)).1
theorem stabilizer_frame_step_808 (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 808) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.uniformSubspaceWitnessBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.derive_uniform_subspace_bound (F := (hxPolar^[808] F)) (S := S) (core_projection_summary o) (galois_trace_descent_scheme o S) (ground_iterated_scale g 808) ((x_scheme_frame_808 o S n).at g l 808)
theorem stabilizer_scheme_core (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.geomProduct S :=
  PureShimuraBounds2.EffectiveStabilizerBounds.derive_paired_subspace_bound (theta_paired_row_product o) (canonical_heights_finiteness o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (algebraic_integer_galois2 o) (aux_generator_base_input o) (valuation_matrix_bounds3 o) (aux_final_consequence o) (aux_generator_bound o) (bridge_level_step_input o) S
theorem point_stabilizer_common_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.uniformPointStabilizerBound :=
  FinitenessBranchBridge.point_stabilizer_common_input (height_bridge_holds o)
theorem three_term_aux_input (o : Hypotheses) : PureShimura2.GeometricPointStabilizers.ChartPointLiftsAlongMorphism :=
  FinitenessBranchBridge.three_term_aux_input (height_bridge_holds o)
theorem stabilizer_frame_two_add_784 (o : Hypotheses) : Frame2 8 (2 + 784) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.uniformPairedDomainBound F :=
  .intStep 2 (fun G => (hxPolar (hxPolar G))) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => Nonempty.elim (rank_structure o) fun S => PureShimuraBounds2.EffectiveStabilizerBounds.paired_domain_bound_of_theta_data (F := (hxPolar^[784] F)) (S := S) (three_term_base_input o) (point_stabilizer_common_input o) (estimates_upper_branch o) (finiteness_input_fact2 o) (base_frame_input o) (projective_theta_image_invariance2 o) (three_term_aux_input o) (three_term_stabilizer_input o) (effective_stabilizer_input o) (ground_iterated_scale g 784) (PureShimuraBounds2.J.hMulBound7.at g l 784) ((stabilizer_frame_step_four o).at g l 784) ((x_scheme_frame_784 o S).at g l 784)
theorem stabilizer_scheme_core_aux (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.analyticDimensionBound S :=
  PureShimuraBounds2.EffectiveStabilizerBounds.C.derive_analytic_dimension_bound (base_frame_input o) (projective_theta_image_invariance2 o) (side_family_kernel_input o) (chart_bound_scale o) (local_expansion_closure_lemma2 o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) S
theorem periodic_set_base_input (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.ValuationLowerBound2 :=
  FinitenessBranchBridge.periodic_set_base_input (height_bridge_holds o)
theorem periodic_set_aux_input (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.truncatedSpace :=
  FinitenessBranchBridge.periodic_set_aux_input (height_bridge_holds o)
theorem periodic_set_structure_input (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.ConjugateModularFormTransfer :=
  FinitenessBranchBridge.periodic_set_structure_input (height_bridge_holds o)
theorem periodic_set_common_input (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.integralHomogeneousDescent :=
  FinitenessBranchBridge.periodic_set_common_input (height_bridge_holds o)
theorem periodic_set_data (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.transferAcrossDomain :=
  FinitenessBranchBridge.periodic_set_data (height_bridge_holds o)
theorem periodic_set_atom_input (o : Hypotheses) : PureShimura2.AlgebraicIdempotentExists.FaithfulEmbeddingsFromColumns :=
  FinitenessBranchBridge.periodic_set_atom_input (height_bridge_holds o)
theorem stabilizer_scheme_component (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.indexedSchemeStabilizerBound S :=
  PureShimuraBounds2.EffectiveStabilizerBounds.C.derive_indexed_scheme_bound (periodic_set_base_input o) (periodic_set_aux_input o) (periodic_set_structure_input o) (periodic_set_common_input o) (periodic_set_data o) (periodic_set_atom_input o) S
theorem x_base_frame_784 (o : Hypotheses) : Frame2 6 (784 + 0) fun F => PureShimuraBounds2.X.NumericalBounds F :=
  .intStep 784 (fun G => (hxPolar^[784] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => ((PureShimuraBounds2.CoreInputAssembly.w0 (core_auxiliary_count_bound o) (hxPolar^[0] F) (ground_iterated_scale g 0)).2).1
theorem x_aux_frame_784 (o : Hypotheses) : Frame2 6 (784 + 0) fun F => PureShimuraBounds2.X.RankStatement F :=
  .intStep 784 (fun G => (hxPolar^[784] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (PureShimuraBounds2.CoreInputAssembly.w0 (core_auxiliary_count_bound o) (hxPolar^[0] F) (ground_iterated_scale g 0)).1
theorem x_core_frame_784 (o : Hypotheses) : Frame2 6 (784 + 0) fun F => PureShimuraBounds2.X.uniformAuxiliaryChartBounds F :=
  .intStep 784 (fun G => (hxPolar^[784] G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => ((PureShimuraBounds2.CoreInputAssembly.w0 (core_auxiliary_count_bound o) (hxPolar^[0] F) (ground_iterated_scale g 0)).2).2
theorem stabilizer_aux_frame_step_785 (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 785) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.indexedWitnessBounds F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.derive_indexed_scheme_bound (F := (hxPolar^[785] F)) (S := S) (stabilizer_scheme_core_aux o S) (stabilizer_scheme_component o S) (ground_iterated_scale g 785) ((x_base_frame_784 o).at g l 785) ((x_aux_frame_784 o).at g l 785) ((x_core_frame_784 o).at g l 785) ((stabilizer_frame_step_784 o S n).at g l 785)
theorem stabilizer_scheme_aux_component (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.EffectiveStabilizerBounds.LinearDescentOfTrivialTorsionFiber S :=
  PureShimura2.GeometricPointStabilizers.linear_descent_of_trivial_torsion_fiber3 S
theorem double_coset_scheme_frame_step_one (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 1) fun F => PureShimuraBounds2.EffectiveBounds3.boundedFieldPointExistence S F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.bounded_field_point_existence (F := (hxPolar^[1] F)) (S := S) (ground_iterated_scale g 1) ((of_groundRelation n).at g l 1) ((frame_torsion_conclusion o).at g l 1)
theorem stabilizer_bound_frame (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 787) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.auxiliaryWitnessForAll F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.first_joint_of_inputs (F := (hxPolar^[787] F)) (S := S) (effective_stabilizer_aux o) (stabilizer_scheme_aux_component o S) (ground_iterated_scale g 787) ((stabilizer_frame_step_four o).at g l 787) ((stabilizer_frame_step_786 o S n).at g l 787) ((double_coset_scheme_frame_step_one o S n).at g l 787)
theorem galois_trace_descent (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.Setup6.pairedTowerBoundStatement S :=
  ((galois_trace_descent_input o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (finiteness_input_fact2 o) (lie_domain_transport_by_isomorphism o) (adapted_polynomial_basis2 o) (quadratic_projection_bound o) (aux_generator_comparison o) (bridge_domain_consequence o) (effective_conductor_inertia_bound o) (core_lattice_reduction_step o) S (scheme_padic_comparison o S) (scheme_binary_valuation o S) (three_term_base_input o)).2
theorem indexed_subspace_pair_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 808) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.uniformIndexedSubspacePairBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.derive_indexed_subspace_pair_bound (F := (hxPolar^[808] F)) (S := S) (core_projection_summary o) (galois_trace_descent o S) (ground_iterated_scale g 808) ((x_scheme_frame_808 o S n).at g l 808) ((stabilizer_frame_step_four o).at g l 808)
theorem paired_subspace_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 809) fun F => PureShimuraBounds2.EffectiveStabilizerBounds.uniformPairedSubspaceBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.derive_uniform_paired_subspace_bound (F := (hxPolar^[809] F)) (S := S) (stabilizer_scheme_core o S) (ground_iterated_scale g 809) ((stabilizer_frame_two_add_784 o).at g l 809) ((stabilizer_aux_frame_step_785 o S n).at g l 809) ((stabilizer_bound_frame o S n).at g l 809) ((indexed_subspace_pair_bound o S n).at g l 809)
theorem uniform_period_witness_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 810) fun F => PureShimuraBounds2.X.uniformPeriodWitnessBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.derive_uniform_period_witness_bound (F := (hxPolar^[810] F)) (S := S) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (stabilizer_scheme_data o S) (ground_iterated_scale g 810) ((double_coset_frame_step_five o).at g l 810) ((frame_lie_setup o).at g l 810) ((stabilizer_frame_step_four o).at g l 810) ((coefficient_descent_scheme_frame o S n).at g l 810) ((stabilizer_frame_step_786 o S n).at g l 810) ((stabilizer_frame_step_808 o S n).at g l 810) ((paired_subspace_bound o S n).at g l 810)
theorem uniform_period_consequence (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 811) fun F => PureShimuraBounds2.X.uniformPeriodConsequence F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.EffectiveStabilizerBounds.uniform_period_consequence2 (F := (hxPolar^[811] F)) (S := S) (bridge_domain_consequence o) (effective_conductor_inertia_bound o) (core_projection_summary o) (ground_iterated_scale g 811) ((of_groundRelation n).at g l 811) ((uniform_period_witness_bound o S n).at g l 811)
theorem domain_constant_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 812) fun F => PureShimuraBounds2.Ackermann2.DomainConstantBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.UniformConstantBounds.exit (k_index_upper_bound o) (core_auxiliary_vanishing o) (core_uniform_genus_bound o) (F := (hxPolar^[812] F)) (S := S) (scheme_core_transfer o S) (ground_iterated_scale g 812) ((frame_number_field_setup o).at g l 812) ((x_scheme_frame_808 o S n).at g l 812) ((uniform_period_consequence o S n).at g l 812)
theorem uniform_kernel_level_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 813) fun F => PureShimuraBounds2.uniformKernelLevelBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (integral_descent_prime_bound o) (integral_descent_discriminant_bound o) (integral_descent_unit_bound o) (integral_descent_index_bound o) (hxPolar^[813] F) S (ground_iterated_scale g 813) ((of_groundRelation n).at g l 813) ((frame_integral_conclusion o).at g l 813) ((frame_integral_assembly o).at g l 813) ((domain_constant_bound o S n).at g l 813)
theorem three_circles_bound (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ThreeCirclesBound :=
  FinitenessBranchBridge.three_circles_bound (height_bridge_holds o)
theorem height_or_subspace_input (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.IntegerLatticeCramerBounds :=
  Siegel2.uniformHeightOrSubspace.integer_lattice_cramer_bounds_holds
theorem recursive_bound_spec2 (o : Hypotheses) : PureShimura2.FunctionalTranscendence.recursive_bound_spec :=
  FinitenessBranchBridge.recursive_bound_spec2 (height_bridge_holds o)
theorem uniform_height_subspace_input (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.OrderDiscriminantBound :=
  FinitenessBranchBridge.uniform_height_subspace_input (height_bridge_holds o)
theorem uniform_height_torsion_rigidity (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.TorsionReductionRigidity :=
  FinitenessBranchBridge.uniform_height_torsion_rigidity (height_bridge_holds o)
theorem uniform_height_subspace_aux (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.uniformDimensionWitnessBound :=
  FinitenessBranchBridge.uniform_height_subspace_aux (height_bridge_holds o)
theorem uniform_height_subspace_fact (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SmallParameterNonvanishing :=
  FinitenessBranchBridge.uniform_height_subspace_fact (height_bridge_holds o)
theorem height_or_subspace_aux (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GoodSliceBasePointExists :=
  Siegel2.uniformHeightOrSubspace.bounded_constant_of_reduction_inputs (uniform_height_subspace_input o) (uniform_height_torsion_rigidity o) (uniform_height_subspace_aux o) (uniform_height_subspace_fact o)
theorem subspace_frame_bound_input (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.ProductModelCriterion :=
  FinitenessBranchBridge.subspace_frame_bound_input (height_bridge_holds o)
theorem height_or_subspace_step (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.DiagonalJoinBound :=
  Siegel2.uniformHeightOrSubspace.separated_sets_step_bound (subspace_frame_bound_input o)
theorem induced_hom_family_exists2 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.InducedHomFamilyExists :=
  FinitenessBranchBridge.induced_hom_family_exists2 (height_bridge_holds o)
theorem graded_family_auxiliary_data (o : Hypotheses) : PureShimura2.FinitenessEstimates.GradedFamilyAuxiliaryData :=
  FinitenessBranchBridge.graded_family_auxiliary_data (height_bridge_holds o)
theorem chart_uniform_bounds (o : Hypotheses) : PureShimura2.FunctionalTranscendence.UniformBounds2 :=
  FinitenessBranchBridge.chart_uniform_bounds (height_bridge_holds o)
theorem lie_analytic_dvd_input (o : Hypotheses) : Siegel2.AnalyticUniformization.ArithmeticComputability :=
  FinitenessBranchBridge.lie_analytic_dvd_input (height_bridge_holds o)
theorem point_map_injective (o : Hypotheses) : PureShimura2.FunctionalTranscendence.PointMapInjective :=
  FinitenessBranchBridge.point_map_injective (height_bridge_holds o)
theorem level_four_periodic_vectors_fixed (o : Hypotheses) : PureShimura2.FunctionalTranscendence.LevelFourPeriodicVectorsFixed :=
  FinitenessBranchBridge.level_four_periodic_vectors_fixed (height_bridge_holds o)
theorem frobenius_degree_input (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.hMulBound6 :=
  FinitenessBranchBridge.frobenius_degree_input (height_bridge_holds o)
theorem atom_filtration (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.MinpolyLiftBound :=
  FinitenessBranchBridge.atom_filtration (height_bridge_holds o)
theorem box_aux_index_ext (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ResiduePowerLifting :=
  FinitenessBranchBridge.box_aux_index_ext (height_bridge_holds o)
theorem binary_field (o : Hypotheses) : ThetaMatrixArithmetic.BinaryField :=
  FinitenessBranchBridge.binary_field (height_bridge_holds o)
theorem atom_star (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.vanishingCriterion :=
  FinitenessBranchBridge.atom_star (height_bridge_holds o)
theorem height_or_subspace_reduction (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.SmallRelationTransfer :=
  Siegel2.uniformHeightOrSubspace.I.lattice_kernel_generators_bound (frobenius_degree_input o) (atom_star o)
theorem mul_s2_condition (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.hErrorNonneg2 :=
  FinitenessBranchBridge.mul_s2_condition (height_bridge_holds o)
theorem additional_joint_input_proof2 (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.OrderDiscriminantBound :=
  FinitenessBranchBridge.additional_joint_input_proof2 (height_bridge_holds o)
theorem height_or_subspace_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.BoundedDefiningPolynomialsExist :=
  Siegel2.uniformHeightOrSubspace.pairedRowProduct.integral_poly_degree_exponent_bound (mul_s2_condition o) (atom_filtration o) (additional_joint_input_proof2 o)
theorem paired_row_sections (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedRationalInteriorBall :=
  FinitenessBranchBridge.paired_row_sections (height_bridge_holds o)
theorem height_comparison_input (o : Hypotheses) : PureShimura2.H.GeneratedFieldDegreeBound :=
  FinitenessBranchBridge.height_comparison_input (height_bridge_holds o)
theorem homogeneous_height_comparison3 (o : Hypotheses) : PureShimura2.H.HomogeneousHeightComparison :=
  FinitenessBranchBridge.homogeneous_height_comparison3 (height_bridge_holds o)
theorem height_estimate_input (o : Hypotheses) : PureShimura2.H.AuxiliaryVanishing :=
  FinitenessBranchBridge.height_estimate_input (height_bridge_holds o)
theorem height_regularity_fact (o : Hypotheses) : PureShimura2.H.TaggedLimitProperty :=
  FinitenessBranchBridge.height_regularity_fact (height_bridge_holds o)
theorem height_statement_fact (o : Hypotheses) : PureShimura2.H.LocalStructure3 :=
  FinitenessBranchBridge.height_statement_fact (height_bridge_holds o)
theorem rescale_unit (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.EmbeddingValuationEquidistribution :=
  FinitenessBranchBridge.rescale_unit (height_bridge_holds o)
theorem joint_index_input (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder :=
  FinitenessBranchBridge.joint_index_input (height_bridge_holds o)
theorem joint_rescale_input (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.GenericPointWithCuspValuation :=
  FinitenessBranchBridge.joint_rescale_input (height_bridge_holds o)
theorem rounded_average (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.QuotientDensityBound :=
  FinitenessBranchBridge.rounded_average (height_bridge_holds o)
theorem joint_rounding_input (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.UnionDensityBound :=
  FinitenessBranchBridge.joint_rounding_input (height_bridge_holds o)
theorem frobenius_filtration_input2 (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ShearToMonicLeadingTerm :=
  Siegel2.FrobeniusProjectiveFiltration.implies_of_gridZeros (frobenius_degree_input o)
theorem global_sections_projective_height (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.GlobalSections2 :=
  FinitenessBranchBridge.global_sections_projective_height (height_bridge_holds o)
theorem frobenius_filtration_aux (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.EqualizerValuationBound :=
  Siegel2.FrobeniusInputs.generic_point_models_of_inputs (frobenius_degree_input o) (global_sections_projective_height o) (atom_filtration o)
theorem frobenius_filtration_base (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.HeightBoundStatement4 :=
  Siegel2.FrobeniusProjectiveFiltration.kernel_test_polynomials_of_models (global_sections_projective_height o) (mul_s2_condition o)
theorem frobenius_filtration_step (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ExplicitModelExistence :=
  Siegel2.FrobeniusProjectiveFiltration.Height3.explicit_model_existence (frobenius_degree_input o) (frobenius_filtration_input2 o) (global_sections_projective_height o) (frobenius_filtration_base o)
theorem frobenius_filtration_bound (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ExplicitModelWithGenerator :=
  Siegel2.FrobeniusProjectiveFiltration.explicit_model_with_generator (frobenius_degree_input o) (frobenius_filtration_input2 o) (atom_filtration o) (frobenius_filtration_aux o) (frobenius_filtration_step o)
theorem frobenius_filtration_reduction (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.IntegerKernelVectorBound :=
  Siegel2.FrobeniusProjectiveFiltration.integer_kernel_vector_bound
theorem projective_filtration_input (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.InverseVariableReflection :=
  Siegel2.FrobeniusProjectiveFiltration.inverse_variable_reflection
theorem projective_filtration_aux (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.SmallPrimitiveElement :=
  Siegel2.FrobeniusProjectiveFiltration.BoxAuxIndex.exists_scalar_mul_integral_poly
theorem projective_filtration_step (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.derivationExtends :=
  Siegel2.FrobeniusProjectiveFiltration.BoxAuxIndex.exists_derivation_of_transcendence_basis3
theorem projective_filtration_bound (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ExplicitDerivationDiscriminantBound :=
  Siegel2.ValuationGaloisDescent.uniform_exponent_of_derivative_bounds (mul_s2_condition o) (atom_filtration o)
theorem frobenius_filtration_consequence (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.ExplicitSmallValuationElement :=
  Siegel2.FrobeniusProjectiveFiltration.assemble_chain_from_inputs (frobenius_degree_input o) (mul_s2_condition o) (frobenius_filtration_reduction o) (projective_filtration_input o) (box_aux_index_ext o) (frobenius_filtration_base o) (frobenius_filtration_aux o) (projective_filtration_aux o) (additional_joint_input_proof2 o) (projective_filtration_step o) (projective_filtration_bound o)
theorem frobenius_relation_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.valuationTransfer :=
  FinitenessBranchBridge.frobenius_relation_consequence (height_bridge_holds o)
theorem frobenius_atom_consequence (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds :=
  FinitenessBranchBridge.frobenius_atom_consequence (height_bridge_holds o)
theorem uniform_height_inertia_component (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.PrimeSumHeightBound :=
  FinitenessBranchBridge.uniform_height_inertia_component (height_bridge_holds o)
theorem height_auxiliary_identity (o : Hypotheses) : PureShimura2.H.ExtendAutomorphismMatchingValuation :=
  FinitenessBranchBridge.height_auxiliary_identity (height_bridge_holds o)
theorem height_bound_auxiliary (o : Hypotheses) : PureShimura2.H.GaloisConjugationStatement :=
  FinitenessBranchBridge.height_bound_auxiliary (height_bridge_holds o)
theorem height_combined_input (o : Hypotheses) : PureShimura2.H.ThetaEquations :=
  FinitenessBranchBridge.height_combined_input (height_bridge_holds o)
theorem height_secondary_input (o : Hypotheses) : PureShimura2.H.SlotPermutationRigidity :=
  FinitenessBranchBridge.height_secondary_input (height_bridge_holds o)
theorem integral_conjugate (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.CartanConjugacy :=
  FinitenessBranchBridge.integral_conjugate (height_bridge_holds o)
theorem bounded_field_extension_statement (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement :=
  FinitenessBranchBridge.bounded_field_extension_statement (height_bridge_holds o)
theorem height_auxiliary_bound (o : Hypotheses) : PureShimura2.H.KummerInertiaRootGeneration :=
  FinitenessBranchBridge.height_auxiliary_bound (height_bridge_holds o)
theorem height_bound_input (o : Hypotheses) : PureShimura2.H.DifferenceCoefficientValuationBound :=
  FinitenessBranchBridge.height_bound_input (height_bridge_holds o)
theorem bounded_common_field_extension3 (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.boundedCommonFieldExtension :=
  FinitenessBranchBridge.bounded_common_field_extension3 (height_bridge_holds o)
theorem height_auxiliary_input (o : Hypotheses) : PureShimura2.H.CellCommutationForAllSchemes :=
  FinitenessBranchBridge.height_auxiliary_input (height_bridge_holds o)
theorem algebraic_relation_height_bound (o : Hypotheses) : PureShimuraBounds2.H.algebraicRelationHeightBound :=
  PureShimuraBounds2.H.everyAtom.htBound6 (n_side_input o) (domain_automorphism_properties o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (three_circles_bound o) (height_or_subspace_input o) (recursive_bound_spec2 o) (height_or_subspace_aux o) (height_or_subspace_step o) (induced_hom_family_exists2 o) (graded_family_auxiliary_data o) (chart_bound_scale o) (chart_uniform_bounds o) (lie_analytic_dvd_input o) (point_map_injective o) (level_four_periodic_vectors_fixed o) (frobenius_degree_input o) (atom_filtration o) (box_aux_index_ext o) (binary_field o) (height_or_subspace_reduction o) (height_or_subspace_consequence o) (paired_row_sections o) (height_comparison_input o) (homogeneous_height_comparison3 o) (height_estimate_input o) (height_regularity_fact o) (height_statement_fact o) (rescale_unit o) (joint_index_input o) (joint_rescale_input o) (rounded_average o) (joint_rounding_input o) (frobenius_filtration_bound o) (frobenius_filtration_consequence o) (atom_star o) (frobenius_relation_consequence o) (frobenius_atom_consequence o) (uniform_height_inertia_component o) (height_auxiliary_identity o) (height_bound_auxiliary o) (base_frame_input o) (effective_conductor_inertia_bound o) (height_combined_input o) (height_secondary_input o) (integral_conjugate o) (bounded_field_extension_statement o) (height_auxiliary_bound o) (height_bound_input o) (bounded_common_field_extension3 o) (height_auxiliary_input o) (galois_transport_of_lie_domains o) (aux_final_consequence o)
theorem uniform_bound_from_theta_pairs (o : Hypotheses) : PureShimuraBounds2.Ackermann2.uniformBoundFromThetaSelfPairs :=
  PureShimura2.Top.KernelBound.closed_iff_common_zero_locus
theorem theta_bound_from_scaled_pairs (o : Hypotheses) : PureShimuraBounds2.Ackermann2.thetaBoundFromScaledSelfPairs :=
  PureShimuraBounds2.Ackermann2.ThetaRatiosAndUnitValues.theta_self_bound_of_lattice_index (core_lattice_index_bound o)
theorem uniform_theta_self_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 0) fun F => PureShimuraBounds2.Ackermann2.uniformThetaSelfBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (uniform_bound_from_theta_pairs o) (theta_bound_from_scaled_pairs o) (hxPolar^[0] F) S (ground_iterated_scale g 0) ((of_groundRelation n).at g l 0)
theorem integral_size_of_imported_inputs (o : Hypotheses) : PureShimuraBounds2.Z.integralSizeOfImportedInputs :=
  PureShimuraBounds2.Z.ThetaGraphInputTransfer.integral_size_of_representatives
theorem galois_transfer_fact (o : Hypotheses) : PureShimura2.G.AnalyticProjectionSections :=
  FinitenessBranchBridge.galois_transfer_fact (height_bridge_holds o)
theorem galois_branch_fact (o : Hypotheses) : PureShimura2.G.TranscendenceDegreeComparison :=
  FinitenessBranchBridge.galois_branch_fact (height_bridge_holds o)
theorem analytic_uniformization (o : Hypotheses) : PureShimura2.AnalyticUniformization :=
  FinitenessBranchBridge.analytic_uniformization (height_bridge_holds o)
theorem optimal_subvarieties_fact (o : Hypotheses) : MixedShimura2.Special2.GlobalSections2 :=
  FinitenessBranchBridge.optimal_subvarieties_fact (height_bridge_holds o)
theorem exponential_decay_from_grid_zeros (o : Hypotheses) : Siegel2.F.hMulBound6 :=
  FinitenessBranchBridge.exponential_decay_from_grid_zeros (height_bridge_holds o)
theorem lie_analytic_extension (o : Hypotheses) : Siegel2.AnalyticUniformization.InverseFunctionTheorem2 :=
  FinitenessBranchBridge.lie_analytic_extension (height_bridge_holds o)
theorem integral_scaling_height_bound4 (o : Hypotheses) : ThetaMatrixArithmetic.IntegralScalingHeightBound :=
  FinitenessBranchBridge.integral_scaling_height_bound4 (height_bridge_holds o)
theorem binary_polynomial (o : Hypotheses) : Siegel2.FrobeniusProjectiveFiltration.BinaryPolynomial2 :=
  Siegel2.FrobeniusProjectiveFiltration.hTwoLeShift.two_pow_mono
theorem slot_degree_bound (o : Hypotheses) : ZilberPink3.H.LinearFormsHeightBound (GrowthBounds.slotDegree 20) :=
  ZilberPink3.G.discriminant_bound_twenty (frobenius_degree_input o)
theorem directions_included (o : Hypotheses) : PureShimuraBounds2.Z.everyAtom.CompatibilityConditions :=
  ⟨(projective_theta_image_invariance2 o), (chart_bound_scale o), (side_factor_family o), (defining_matrix_height_bound3 o), (galois_transfer_fact o), (galois_branch_fact o), (analytic_uniformization o), (number_field_height_props o), (size_bound o), (optimal_subvarieties_fact o), (exponential_decay_from_grid_zeros o), (base_frame_input o), (height_bridge_frame_statement o), (holomorphic_transcendence_degree_rules o), (lie_analytic_extension o), (effective_conductor_inertia_bound o), (theta_paired_row_product o), (integral_scaling_height_bound4 o), (frobenius_degree_input o), (binary_polynomial o), (mul_s2_condition o), (slot_degree_bound o)⟩
theorem imported_inputs_aux (o : Hypotheses) : PureShimuraBounds2.Z.ThetaRatioHeightBound :=
  PureShimuraBounds2.Z.everyAtom.budget (directions_included o)
theorem imported_inputs_of_representatives (o : Hypotheses) : PureShimuraBounds2.Z.importedInputsOfRepresentatives :=
  PureShimuraBounds2.Z.ThetaGraphInputTransfer.fixesLowVectors_iff_dvd
theorem valuation_matrix_bound_frame (o : Hypotheses) : Frame2 6 (1 + 1) fun F => PureShimuraBounds2.ValuationMatrixBounds.SummableGramOverCongruence F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.rowProfile.convolveMatrix (projective_theta_image_invariance2 o) (F := (hxPolar^[1] F)) (ground_iterated_scale g 1) ((frame_torsion_setup o).at g l 1) ((frame_valuation_transfer o).at g l 1)
theorem scheme_valuation_matrix_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 10) fun F => PureShimuraBounds2.ValuationMatrixBounds.ThetaDecayBeatsPolynomial F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.ValuationMatrixBounds.ThetaNormalization3.normalization_scale (F := (hxPolar^[10] F)) (S := S) (projective_theta_image_invariance2 o) (ground_iterated_scale g 10) ((scheme_level_orbit_bound o S n).at g l 10) ((scheme_level_height_bound o S n).at g l 10)
theorem uniform_imported_inputs (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (1 + 11) fun F => PureShimuraBounds2.Z.uniformImportedInputs F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (imported_inputs_of_representatives o) (hxPolar^[11] F) S (ground_iterated_scale g 11) ((of_groundRelation n).at g l 11) ((frame_valuation_conclusion o).at g l 11) ((frame_torsion_setup o).at g l 11) ((frame_theta_chart_transfer o).at g l 11) ((valuation_matrix_bound_frame o).at g l 11) ((scheme_valuation_matrix_bound o S n).at g l 11) ((scheme_level_reduction_closure o S n).at g l 11) ((valuation_matrix_scheme_frame o S n).at g l 11) ((frame_z_conclusion o).at g l 11)
theorem integral_size_monotone_subadditive (o : Hypotheses) (S : PureShimura2.Scheme2) : PureShimuraBounds2.J.IsMonotoneSubadditive fun F => PureShimuraBounds2.Z.uniformIntegralSizeFromHeight F S :=
  PureShimuraBounds2.J.scheme_field_estimate_mono S
theorem uniform_integral_size_from_height (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 14 1 fun F => PureShimuraBounds2.Z.uniformIntegralSizeFromHeight F S :=
  .of_composed_self_iterate (m := 13) (i := 12) (integral_size_monotone_subadditive o S) 1 1 (fun G => (hxPolar (PureShimuraBounds2.integerLogHeight (hxPolar G)))) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (integral_size_of_imported_inputs o) (imported_inputs_aux o) (hxPolar^[12] F) S (ground_iterated_scale g 12) ((uniform_imported_inputs o S n).at g l 12)
theorem inertia_finiteness2 (o : Hypotheses) : PureShimura2.F.InertiaFiniteness :=
  FinitenessBranchBridge.inertia_finiteness2 (height_bridge_holds o)
theorem finiteness_degree_family (o : Hypotheses) : PureShimura2.F.IndependentFormCountBound :=
  FinitenessBranchBridge.finiteness_degree_family (height_bridge_holds o)
theorem height_submodule_bridge (o : Hypotheses) : PureShimura2.heightSubmodule.ExistsLocalDifferentialModel :=
  FinitenessBranchBridge.height_submodule_bridge (height_bridge_holds o)
theorem height_submodule_final (o : Hypotheses) : PureShimura2.heightSubmodule.FiniteCosetRepresentatives :=
  FinitenessBranchBridge.height_submodule_final (height_bridge_holds o)
theorem height_submodule_comparison (o : Hypotheses) : PureShimura2.heightSubmodule.TwistedWronskianAutomorphy :=
  FinitenessBranchBridge.height_submodule_comparison (height_bridge_holds o)
theorem height_submodule_basis (o : Hypotheses) : PureShimura2.heightSubmodule.BoundedLocalDataPrimes :=
  FinitenessBranchBridge.height_submodule_basis (height_bridge_holds o)
theorem height_submodule_input (o : Hypotheses) : PureShimura2.heightSubmodule.WitnessOfCongruenceData :=
  FinitenessBranchBridge.height_submodule_input (height_bridge_holds o)
theorem torsion_reduction_rigidity2 (o : Hypotheses) : PureShimura2.heightSubmodule.TorsionReductionRigidity :=
  FinitenessBranchBridge.torsion_reduction_rigidity2 (height_bridge_holds o)
theorem uniform_coordinate_system_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 13 (5 + 800) fun F => PureShimuraBounds2.X.uniformCoordinateSystemBound F S :=
  .intStep 5 (fun G => (hxPolar (hxPolar (hxPolar^[3] G)))) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.H.everyAtom.scheme_bound_of_valuation_and_height (lie_comparison o) (lie_domain_fact o) (projective_theta_image_invariance2 o) (canonical_heights_finiteness o) (bounded_wronskian_power_expansion2 o) (aux_generator_input_fact o) (aux_generator_reduction o) (aux_generator_special_linear o) (size_bound o) (number_field_height_props o) (local_height_bound_from_regularity2 o) (local_expansion_product o) (polynomial_perturbation_bounds o) (lie_domain_transport_by_isomorphism o) (special_point_countability_and_density o) (chart_bound_scale o) (F := (hxPolar^[800] F)) (S := S) (base_frame_input o) (height_bridge_frame_statement o) (finitely_generated_base o) (height_bridge_statement o) (inertia_finiteness2 o) (n_side_input o) (degree_height_comparison o) (finiteness_degree_family o) (aux_generator_base_input o) (height_submodule_bridge o) (height_submodule_final o) (height_submodule_estimate o) (height_submodule_comparison o) (height_submodule_basis o) (height_submodule_input o) (torsion_reduction_rigidity2 o) (ground_iterated_scale g 800) ((of_groundRelation n).at g l 800) ((frame_torsion_conclusion o).at g l 800) ((frame_torsion_large_shift o).at g l 800) ((frame_torsion_scheme_level o S n).at g l 800) ((frame_torsion_scheme_level_variant o S n).at g l 800)
theorem uniform_scheme_period_bound (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 14 (1 + 814) fun F => PureShimuraBounds2.X.uniformSchemePeriodBound F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.J.hBounds2 (F := (hxPolar^[814] F)) (S := S) (ground_iterated_scale g 814) ((of_groundRelation n).at g l 814) ((frame_valuation_transfer o).at g l 814) ((frame_torsion_setup o).at g l 814) ((frame_theta_chart_setup o).at g l 814) ((scheme_level_index_bound o S n).at g l 814) ((uniform_theta_self_bound o S n).at g l 814) ((uniform_kernel_level_bound o S n).at g l 814) ((uniform_integral_size_from_height o S n).at g l 814) ((uniform_coordinate_system_bound o S n).at g l 814)
theorem uniform_height_or_subspace (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 14 (1 + 815) fun F => PureShimuraBounds2.uniformHeightOrSubspace F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.J.ht (F := (hxPolar^[815] F)) (S := S) (algebraic_relation_height_bound o) (ground_iterated_scale g 815) ((uniform_scheme_period_bound o S n).at g l 815)
theorem uniform_descent_of_aux_bounds (o : Hypotheses) : PureShimuraBounds2.Ackermann2.uniformDescentFromAuxiliaryBounds :=
  PureShimura2.LinearGroup.CoordinateAgreement.uniform_descent_from_aux
theorem aux_generator_auxiliary (o : Hypotheses) : PureShimura2.LinearGroup.hMulLe17 :=
  FinitenessBranchBridge.aux_generator_auxiliary (height_bridge_holds o)
theorem dimension_descent_of_finite_family (o : Hypotheses) : PureShimuraBounds2.Ackermann2.dimensionDescentFromFiniteFamily :=
  PureShimura2.LinearGroup.CoordinateAgreement.descent_framework_assembly (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_input_fact2 o) (lie_domain_transport_by_isomorphism o) (bounded_symplectic_diagonalization3 o) (aux_generator_base_input o) (height_size_comparison o) (aux_generator_auxiliary o) (valuation_matrix_bounds3 o) (aux_generator_matrix_fact o)
theorem uniform_dimension_descent (o : Hypotheses) (S : PureShimura2.Scheme2) : Frame2 6 (1 + 4) fun F => PureShimuraBounds2.uniformDimensionDescent F S :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (uniform_descent_of_aux_bounds o) (dimension_descent_of_finite_family o) (hxPolar^[4] F) S (ground_iterated_scale g 4) ((frame_integral_assembly o).at g l 4) ((double_coset_frame_step_one o).at g l 4)
theorem source_three_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 14 816 fun F => PureShimuraBounds2.sourceThreeBounds F :=
  fun F g l => PureShimuraBounds2.Ackermann2.admissible_of_index (F := (hxPolar^[816] F)) (S := S) n.2 ((uniform_kernel_level_bound o S n).at g l 816) ((uniform_height_or_subspace o S n).at g l 816) ((uniform_dimension_descent o S).at g l 816)
theorem source_torsion_level (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : Frame2 14 (1 + 816) fun F => PureShimuraBounds2.sourceTorsionLevel F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => (core_from_finiteness_branch o) (hxPolar^[816] F) (scaled_pair_bound_of_family_equation.at g l 816) ((source_three_bounds o S n).at g l 816)
theorem complex_polynomial_closure (o : Hypotheses) : PureShimuraBounds2.K.polynomialClosureProperties ℂ :=
  PureShimuraBounds2.J.complex_right_base_supplement
theorem period_coordinates_in_domain (o : Hypotheses) : Frame2 13 (1 + 0) fun F => PureShimuraBounds2.PeriodCoordinatesSatisfyDomain F :=
  .intStep 1 (fun G => (hxPolar G)) (fun G => by simp only [ofNeZero, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, second_cubic_bound_le_block_size, second_block_size_dvd_two_pow_l_two]) fun F g l => PureShimuraBounds2.F.period_model_of_bounded_equations (canonical_heights_finiteness o) (bounded_coordinate_descent2 o) (local_expansion_product o) (local_expansion_chart_bound o) (numerical_bounds2 o) (automorphic_closed_set_criterion2 o) (k_index_lower_bound o) (k_index_upper_bound o) (complex_polynomial_closure o) (core_lattice_index_bound o) (hxPolar^[0] F) (scaled_pair_bound_of_family_equation.at g l 0)
theorem ackermann_component_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : PureShimuraBounds2.AckermannComponentBoundsForm :=
  use 14 fun F e g l => (automorphic_zilber_pink_reduction2 o) (bounded_auxiliary_polynomial_exists o) (iteration_count_bound_holds o) (component_bounds_from_periods o) (adic_ideal_holds o) (transfer_across_domain_holds o) (hxPolar^[817] F) ⟨⟨scaled_pair_bound_of_family_equation.at g l 817, iterated_base_le_ack_eighteen e 817⟩, (core_implication_chain o), ((frame_scheme_setup o).at g l 817), ((scheme_level_count_bound o S n).at g l 817), ((source_torsion_level o S n).at g l 817)⟩ ((period_coordinates_in_domain o).at g l 817)
theorem automorphic_zilber_pink_reduction (o : Hypotheses) : PureShimuraBounds2.AutomorphicZilberPinkReduction :=
  PureShimuraBounds2.F.hMulLe17.adjoin_eq_top_of_tower_generators
theorem core_input_f (o : Hypotheses) : PureShimuraBounds2.F.SpecialStructureSpec :=
  PureShimuraBounds2.F.everyAtom.toFamily2 (height_bridge_holds o)
theorem core_consequence_f (o : Hypotheses) : PureShimuraBounds2.F.frameExistence2 :=
  PureShimuraBounds2.F.everyAtom.survives (height_bridge_holds o)
theorem combined_explicit_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : PureShimuraBounds2.CombinedExplicitBoundsForm :=
  use 14 fun F e g l => ((automorphic_zilber_pink_reduction o) (core_input_f o) (core_consequence_f o) (transfer_across_domain_holds o) (hxPolar^[817] F) ⟨⟨scaled_pair_bound_of_family_equation.at g l 817, iterated_base_le_ack_eighteen e 817⟩, (core_implication_chain o), ((frame_scheme_setup o).at g l 817), ((scheme_level_count_bound o S n).at g l 817), ((source_torsion_level o S n).at g l 817)⟩ ((period_coordinates_in_domain o).at g l 817)).1
theorem bounded_coordinates_exist (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : PureShimuraBounds2.BoundedCoordinatesExist :=
  use 14 fun F e g l => ((automorphic_zilber_pink_reduction o) (core_input_f o) (core_consequence_f o) (transfer_across_domain_holds o) (hxPolar^[817] F) ⟨⟨scaled_pair_bound_of_family_equation.at g l 817, iterated_base_le_ack_eighteen e 817⟩, (core_implication_chain o), ((frame_scheme_setup o).at g l 817), ((scheme_level_count_bound o S n).at g l 817), ((source_torsion_level o S n).at g l 817)⟩ ((period_coordinates_in_domain o).at g l 817)).2
theorem key_consistency (o : Hypotheses) : Siegel2.uniformHeightOrSubspace.galoisClosedDescent :=
  FinitenessBranchBridge.key_consistency (height_bridge_holds o)
theorem local_expansion_closure (o : Hypotheses) : PureShimura2.CharacterizationStatement :=
  FinitenessBranchBridge.local_expansion_closure (height_bridge_holds o)
theorem local_analytic_frame_coordinates (o : Hypotheses) : PureShimura2.HasLocalProductExpansion.AnalyticFrameCoordinates :=
  FinitenessBranchBridge.local_analytic_frame_coordinates (height_bridge_holds o)
theorem uniform_from_core (o : Hypotheses) : PureShimuraBounds2.G.uniformFromCore :=
  PureShimuraBounds2.G.top (theta_height_parallelogram_bounds4 o) (combined_primary_estimate o) (key_consistency o) (canonical_heights_finiteness o) (lie_domain_transport_by_isomorphism o) (local_expansion_closure o) (automorphic_closed_set_criterion2 o) (bounded_coordinate_descent2 o) (local_analytic_frame_coordinates o) (local_expansion_product o) (theta_algebraicity_from_torsion o) (k_index_upper_bound o)
theorem minimal_subspace_span_bound (o : Hypotheses) : PureShimuraBounds2.G.MinimalSubspaceSpanBound :=
  PureShimura2.FiniteCoords.PeriodDomainPowers.relation_consequence_of_bounds
theorem invariant_coordinate_extension2 (o : Hypotheses) : PureShimuraBounds2.G.BoundedDenominator :=
  PureShimura2.FiniteCoords.PeriodDomainPowers.boundedDenominator_holds2
theorem transfer_across_domain2 (o : Hypotheses) : PureShimuraBounds2.G.transferAcrossDomain :=
  PureShimuraBounds2.G.sigma_equivariant
theorem imported_two_variety_statement (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : PureShimuraBounds2.importedTwoVarietyStatement :=
  use 14 fun F e g l => (uniform_from_core o) (core_input_f o) (core_consequence_f o) (minimal_subspace_span_bound o) (invariant_coordinate_extension2 o) (transfer_across_domain2 o) (hxPolar^[817] F) ⟨⟨scaled_pair_bound_of_family_equation.at g l 817, iterated_base_le_ack_eighteen e 817⟩, (core_implication_chain o), ((frame_scheme_setup o).at g l 817), ((scheme_level_count_bound o S n).at g l 817), ((source_torsion_level o S n).at g l 817)⟩ ((period_coordinates_in_domain o).at g l 817)
theorem counting_and_height_bounds (o : Hypotheses) (S : PureShimura2.Scheme2) (n : HasBoundedEqualityExpansion S) : PureShimuraBounds2.CountingAndHeightBounds :=
  PureShimuraBounds2.G.closing_condition (bounded_equation_environment o) (ackermann_component_bounds o S n)
theorem explicit_constants (o : Hypotheses) : PureShimuraBounds2.UniformPointCoordinateBounds :=
  PureShimuraBounds2.HeightSizeComparisons.everyAtom.explicit_constants_form2 (height_bridge_holds o) (theta_chart_existence o)
theorem explicit_and_two_variety_inputs (o : Hypotheses) : PureShimuraBounds2.J.ExplicitBoundsAndTwoVarietyInputs :=
  (exists_choice_with_source (core_implication_chain o)).elim fun S n => ⟨(ackermann_component_bounds o S n), (combined_explicit_bounds o S n), (bounded_coordinates_exist o S n), (imported_two_variety_statement o S n), (counting_and_height_bounds o S n), (explicit_constants o)⟩

theorem top : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds → PureShimuraBounds2.J.ExplicitBoundsAndTwoVarietyInputs := fun h => explicit_and_two_variety_inputs ⟨h⟩
end TwoVarietyReduction
