/- Reading edition
Assembles the proved auxiliary statements into the prerequisite package and derives the
counting consequence from the remaining counting prerequisites.
-/

module
public import P.AbelianHeights.C.ComplexAutomorphismExtensionPart3
public import P.AbelianHeights.V.ValuationExtensionByZorn
public import P.AbelianHeights.G.GaussValuationOnTranscendentals
public import P.AbelianHeights.D.DerivationExtensionToComplex
public import P.AbelianHeights.A.AlgebraicMatroidExchange
public import P.AbelianHeights.D.DecompositionGroupApproximation
public import P.AbelianHeights.I.InertiaResidueFromDecomposition
public import P.AbelianHeights.I.InertiaSubgroupFixedFields
public import P.AbelianHeights.G.GaussValuationDerivationBoundsPart2
public import P.AbelianHeights.G.GaussExtensionValueGroup
public import P.AbelianHeights.C.ConjugateRootVectorSeparation
public import P.AbelianHeights.I.IntegralSubalgebraBound
public import P.AbelianHeights.D.DerivationDeterminantEstimates
public import P.AbelianHeights.E.EmbeddingLiftThroughTensor
public import P.AbelianHeights.I.InvariantFibersAssembly
public import P.AbelianHeights.P.PointCoordinateTranscendence
public import P.AbelianHeights.T.TraceDualIntegralBasis
public import P.AbelianHeights.D.DualPairsFromRootAdjunction
public import P.AbelianHeights.G.GaloisTwistedSumsIndependence
public import P.AbelianHeights.N.NonarchimedeanRootApproximation
public import P.AbelianHeights.A.AutomorphismFixedRatios
public import P.AbelianHeights.H.HomogeneousCoordinateRatios
public import P.AbelianHeights.T.TranscendenceEmbeddingValuation
public import P.AbelianHeights.A.AdditionLawDerivativeBound
public import P.AbelianHeights.T.TangentDeterminantLowerBound
public import P.AbelianHeights.F.FinalComponentAssembly
public import P.AbelianHeights.D.DimensionZeroModelCase
public import P.AbelianHeights.R.RegularFormMultipliers
public import P.AbelianHeights.K.KaehlerRankAndFormHeights

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm

theorem allPrerequisites : AllPrerequisites where
  automorphismBase := complex_automorphism_extension
  countingBase := valuation_extension_to_complex
  countingSetup := gauss_valuation_facts_hold
  derivationExtension2 := transcendence_main
  exchange := exchange_data_holds
  decomposition := decomposition_approximation_holds
  inertia := inertia_of_decomposition
  automorphismCount := inertia_decomposition_holds
  countingConsequence := derivation_bound_on_algebraic
  countingAux := value_group_and_basis_facts
  countingReduction2 := root_vector_separation_holds
  countingEstimate := bounded_integral_subalgebra_exists
  dual_joint_package := placeResidueProperties2
  fiberData4 := embedding_extension_holds
  invariant := invariant_fibers_holds
  jointCountingStep := determinant_eq_or_neg
  comparisonInput3 := exists_dual_pair_discr
  comparisonStep2 := dual_pair_after_root_adjunction
  independentInput3 := twisted_sums_algIndependent
  setupConsequence := automorphism_fixes_root
  automorphismEstimate := period_data_galois_facts
  tangentInput2 := coordinate_ratios_not_independent
  tangentSpace2 := embedding_with_valuation_extension
  tangentAux := derivative_bound_of_addition
  tangent := tangent_bound_holds
  mainStep4 := smoothMultiplierBound_of_prerequisites
  regularForms := dimension_zero_model_holds
  regularBound := regular_form_multiplier_bound
  finalCountingStep := form_height_bound_holds

theorem counting_bound_of_prerequisites (k : CountingPrerequisites) : CountingFromDescent := allPrerequisites.controlled_approx_of_same_point k

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
