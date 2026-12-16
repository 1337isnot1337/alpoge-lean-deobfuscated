/- Reading edition
Collects preliminary and supplementary results into a common hypothesis package, derives
three conclusions and supplies an abelian variety example for every dimension.
-/

import P.AdditionalResults.A.AbelianVarietyConclusionHypotheses
import P.Periods.A.AlgebraicPeriodLatticeRealization
import P.AdditionalResults.I.IntegralAdjointsAndPositiveTraceForms
import P.AdditionalResults.L.LevelFourRigidityOfEndomorphisms
import P.AdditionalResults.I.IntegralBasisChangeOverRealAndComplex
import P.AdditionalResults.B.BoundedSubringCounting
import P.AdditionalResults.P.PolynomialBoundsForSupportedFamilies
import P.AdditionalResults.D.DiscriminantBoundsForMatrixOrders
import P.AdditionalResults.P.PointMapsAndGeometricMorphisms
import P.AdditionalResults.T.TorsionMatrixHomomorphisms
import P.AdditionalResults.C.ComplexConjugationFixingGroups
import P.AdditionalResults.M.ModularCoordinatesForAbelianTorsion
import P.AdditionalResults.B.BoundedIntegralMatrixGeneration
import P.AdditionalResults.B.BoundedGeneratorsAndSymplecticForms
import P.AdditionalResults.R.ReducedPositiveDefiniteForms
import P.AdditionalResults.R.RationalLieAlgebrasAndIntertwiners
import P.AdditionalResults.S.StableMatrixSumsAndCommutants
import P.AdditionalResults.I.IntegerMatrixLatticeRelations
import P.AdditionalResults.E.EndomorphismStabilityUnderConstructions
import P.AdditionalResults.E.EquivariantMapsAndFirstJointCondition
import P.AdditionalResults.R.RestrictionAndCompositionOfIntegralMaps
import P.AdditionalResults.T.TraceBoundsForScaledIdempotents
import P.AdditionalResults.U.UniformizedHomomorphismMatrices
import P.AdditionalResults.C.ComplexConjugationOfSiegelData
import P.AdditionalResults.B.BlockDiagonalPowersOfSiegelData
import P.AdditionalResults.F.FinalBaseInputConsequence
import P.AdditionalResults.P.PairedStructureAuxiliaryCondition
import P.AdditionalResults.T.TraceOrthogonalLieAlgebraDecomposition
import P.AdditionalResults.T.TorsionCoordinatesAndMatrixActions
import P.AdditionalResults.A.AckermannGrowthBounds
import P.AdditionalResults.E.EndomorphismOrdersAndJointBounds
import P.AdditionalResults.T.TorsionRemainingCondition
import P.AdditionalResults.C.CompatibleFormsAndArithmeticCharacters
import P.AdditionalResults.T.TraceProjectionsOntoCentralizers
import P.AdditionalResults.P.PairedBlockMatrixConstruction
import P.AdditionalResults.I.IntegralChangeOfBasisForRepresentations
import P.AdditionalResults.T.TorsionRelationCondition
import P.AdditionalResults.T.TorsionUpperCompanion
import P.AdditionalResults.D.DirectSumBlocksAndEquivariantMaps
import P.AdditionalResults.I.IntegralMatrixScalarInverseAndReduction
import P.AdditionalResults.S.StableSubgroupLatticeFactorization
import P.AdditionalResults.U.UniformLiftingOfModularIntertwiners
import P.AdditionalResults.P.PrimeGroupFixedTorsionBounds
import P.AdditionalResults.C.ConjugationOfTorsionEndomorphisms
import P.AdditionalResults.K.KernelMatrixFiniteness
import P.AdditionalResults.D.DiagonalTorsionAndFrobeniusAction
import P.AdditionalResults.S.StableTorsionSubgroupCoordinates
import P.AdditionalResults.D.DualTorsionHomBounds
import P.AdditionalResults.A.ArithmeticActionOnCMTorsion
import P.AdditionalResults.T.TorsionUpperCondition
import P.AdditionalResults.T.TorsionCMFieldProperties
import P.AdditionalResults.I.IntegralLiftsOfModularMatrices
import P.AdditionalResults.P.ProfiniteIntegerDivisibilityAndUnits

set_option autoImplicit false
namespace TorsionPoints2

theorem base_input : ApproximationStatement := P.base_input_of_profinite_integers
theorem base_consequence : CyclicIsogenyBounds := P.base_consequence_proof base_input
theorem paired_base_condition : EndomorphismStability := P.stability_properties_of_base base_input base_consequence
theorem common_input : IntegralAdjointsAndTraceNondegeneracy := P.integral_adjoints_and_trace_nondegeneracy_of_base base_input
theorem left_common_condition : IndexBoundStatement := P.left_common_of_level_four_rigidity base_input base_consequence common_input
theorem shared_intermediate : StableSublatticeRealization := P.shared_intermediate_of_base base_input
theorem left_intermediate_consequence : KeyVanishingStatement := P.change_support_weight_bound shared_intermediate
theorem right_common_condition : HomLiftingFromSum := P.hom_lifting_from_sum_of_adjoints base_input base_consequence common_input
theorem paired_common_condition : BoundedExistenceStatement := P.paired_common_condition_proof base_consequence common_input
theorem torsion_condition : ConditionalRationalTorsionBound := P.tor
theorem right_intermediate_consequence : DensePeriodSubspaceIsTop := P.sub2 shared_intermediate
theorem independent_condition : StableMatrixSums := P.commutant_bound_of_pow_sub
theorem preliminary_input : ReductionTheoryExists := P.preliminary_input_proof
theorem joint_input : ReducedFormGeneratorBound := P.joint_input_proof
theorem preliminary_consequence : AdaptedPolynomialBasis := P.reduce2 preliminary_input
theorem joint_consequence : SmallHomSetStatement := P.joint_consequence_of_inputs base_consequence common_input joint_input
theorem generation_condition : PrimeToPTorsionGeneration := P.gen
theorem shared_condition : NumericalBounds := P.discriminant_estimates_le_bound
theorem first_joint_condition : LinearDescentOfTrivialTorsionFiber := P.first_joint_of_inputs base_consequence preliminary_consequence joint_consequence generation_condition shared_condition
theorem additional_joint_input : OrderDiscriminantBound := P.additional_joint_input_proof
theorem second_joint_condition : EigenDecomposition := P.ord2 base_consequence common_input preliminary_consequence joint_input additional_joint_input shared_condition
theorem left_independent_input : SmallPointGapAndCounting := P.left_independent_input_proof
theorem right_independent_input : PeriodMatrixChangeOfBasis := P.right_independent_of_basis_change
theorem shared_consequence : kernelBoundTransfer := P.consequence_of_shared_condition shared_condition
theorem relation_condition : BoundedSeminormKernelGenerators := P.rel
theorem relation_consequence : MinimalSubspaceSpanBound := P.relation_consequence_of_bounds relation_condition shared_condition
theorem common_shared_consequence : SiegelProjectionStatement := P.consequence_of_common_and_shared common_input shared_condition
theorem generation_companion : HodgeAlgebraTransport := P.generation_companion_of_intertwining
theorem third_joint_condition : FormBoundFromCore := P.third_joint_of_generation_and_bounds preliminary_consequence common_shared_consequence joint_consequence generation_condition generation_companion shared_condition
theorem left_auxiliary_condition : CompatibleSumClosed := P.left_auxiliary_condition_proof
theorem right_auxiliary_condition : CompatibleConjugateClosed := P.right_auxiliary_of_conjugation
theorem additional_base_consequence : CompatiblePowerAndIsogenyClosed := P.additional_base_consequence_of_base base_input
theorem base_witness_condition : PeriodSetupExists := P.base_witness_of_siegel_input base_input (ZilberPinkAssembly3.atypical_reduction ⟨⟩)
theorem supplementary_condition : BoundedCommonFieldWithConjugation := P.bounded_common_field_with_conjugation
theorem upper_condition : DimensionUltraproduct := P.up
theorem upper_companion2 : uniformDimensionWitnessBound := P.upper_companion
theorem first_supplement : EndOrderFromDual := P.first_supplement_of_conjugation
theorem second_supplement : KernelFiniteness := P.kernel_finiteness_proof
theorem third_supplement : HomAndGaloisLiftReduction := P.third_supplement_proof
theorem fourth_supplement : SubgroupProjectorReduction := P.fourth_supplement_of_torsion_coords
theorem fifth_supplement : TorsionCountReduction := P.fifth_supplement_of_cm_action
theorem cmFieldPropertiesProof : CMFieldProperties2 := P.cm_field_properties
theorem common_statement_consequence : FixedTorsionBound := P.fixed_torsion_bound_of_cm_properties cmFieldPropertiesProof
theorem left_base_supplement : AnalyticFrameCoordinates := P.left_supplement_of_base base_input
theorem right_base_supplement : polynomialClosureProperties := P.right_base_of_compatible_forms base_input
theorem supplementary_input : UniformizedHomMatrixCorrespondence := P.uniformized_hom_matrix_correspondence
theorem left_combined_supplement : TorsionCompatibilityOfRealizations := P.left_combined_of_linear_input base_input supplementary_input
theorem right_combined_supplement : TorsionHomDuality := P.right_combined_supplement_proof base_input supplementary_input
theorem supplementary_consequence : UniformizationHomDuality := P.supplementary_consequence_of_linear supplementary_input
theorem final_base_consequence : BoundedModularityField := P.final_consequence_of_base base_input
theorem remaining_condition2 : PeriodicMapCuspLimit := P.remaining_condition
theorem preliminary_hypotheses : PreliminaryHeightHypotheses := ⟨base_consequence, paired_base_condition, left_common_condition, left_intermediate_consequence, right_common_condition, paired_common_condition, torsion_condition, right_intermediate_consequence, independent_condition, first_joint_condition,
  second_joint_condition, shared_condition, shared_consequence, relation_consequence, common_shared_consequence, third_joint_condition, left_auxiliary_condition, right_auxiliary_condition, additional_base_consequence, base_witness_condition⟩
theorem combined_hypotheses : CombinedHypotheses := ⟨uniform_bounds_of_preliminary preliminary_hypotheses, shared_condition, left_independent_input, right_independent_input, supplementary_condition, left_base_supplement, right_base_supplement, left_combined_supplement, right_combined_supplement, upper_condition, supplementary_consequence,
  final_base_consequence, upper_companion2, remaining_condition2, first_supplement, second_supplement, third_supplement, fourth_supplement, fifth_supplement, common_statement_consequence⟩

theorem first_conclusion : EndomorphismOrderFiniteness := first_conclusion_of_hypotheses combined_hypotheses
theorem second_conclusion : PeriodLatticeFiniteness := second_conclusion_of_hypotheses combined_hypotheses
theorem twoVarietyResultProof : importedTwoVarietyStatement := two_variety_result_of_hypotheses combined_hypotheses
theorem exists_abelian_setting (g : ℕ) : NumberFieldHeights4.ExistsAbelianVarietyOfDim g fun _ => True :=
  let ⟨K, n, X, _, _, _, _, _, _, d, _⟩ := PeriodLatticeRealization.exists_period_lattice_realization g
  ⟨K, n, ⟨@CategoryTheory.Grp.mk _ _ _ X.X X.grp, X.proper, X.integral⟩, d, trivial⟩

end TorsionPoints2
