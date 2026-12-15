/- Reading edition
Combines a tower hypothesis with slot degree and cost inputs from earlier steps to show
that the required directions are included for wide-scale parameters.
-/

import P.SurfaceInequalities.D.DerivationConjugationInvariance
import P.SurfaceInequalities.A.AdaptedBasisStepAssembly
import P.SurfaceInequalities.M.MatrixHeightUniformity
import P.SurfaceInequalities.G.GenericFiberPairingLowerBound
import P.SurfaceInequalities.L.LargeDefectBoundedness
import P.SurfaceInequalities.A.AdmissibleSystemsFromBranchFrames
import P.SurfaceInequalities.E.ExpressionBoundExistenceProof
import P.SurfaceInequalities.S.SectionSupremumHomogeneity
import P.SurfaceInequalities.D.DerivationDegreeBound
import P.SurfaceInequalities.Q.QuadraticGrowthCoefficientBound
import P.SurfaceInequalities.B.BasisChangeInvarianceOfExtensions
import P.SurfaceInequalities.A.AlgebraicClosureOverRationalFunctions
import P.SurfaceInequalities.P.PairingBoundReductionAssembly
import P.SurfaceInequalities.G.GreedyPrefixBasisApproximation
import P.SurfaceInequalities.D.DegreesUnderInjectiveIsometries
import P.SurfaceInequalities.F.FramesStepAssembly
import P.SurfaceInequalities.D.DegreeBalanceViaLeadingCoefficients
import P.SurfaceInequalities.G.GeneralPositionValuationAxioms
import P.SurfaceInequalities.G.GeneralCaseStepAssembly
import P.SurfaceInequalities.G.GlobalChoiceFromLocalStability
import P.SurfaceInequalities.S.SectionDivisorClassReduction
import P.SurfaceInequalities.G.GenericLinearCombinationWitness
import P.SurfaceInequalities.B.BranchParameterSignLemmas
import P.SurfaceInequalities.S.ShiftedDerivationLocalBounds
import P.SurfaceInequalities.C.CofiniteLogSummability
import P.SurfaceInequalities.S.SwappedGeneratorValuationLemmas
import P.SurfaceInequalities.T.TransferCostDeterminantBound
import P.SurfaceInequalities.B.BranchPairPreliminaries
import P.SurfaceInequalities.A.AutomorphismTransportInvariance
import P.SurfaceInequalities.D.DerivationSpanObstruction
import P.SurfaceInequalities.C.CubicSectionsWithoutBranches
import P.SurfaceInequalities.C.CofiniteGenericBehavior
import P.SurfaceInequalities.N.NodePointsFromIdentitiesProof
import P.SurfaceInequalities.T.TranscendenceBaseChangeStep
import P.SurfaceInequalities.D.DirectionalRigidityProof
import P.SurfaceInequalities.P.PairedPlaceLocalMembership
import P.SurfaceInequalities.F.FinitePlaceFramePairing
import P.SurfaceInequalities.L.LiftedDirectionBasis
import P.SurfaceInequalities.S.ShearedLatticeUniformBoxStep
import P.SurfaceInequalities.S.SpanFromUniformizerDerivatives
import P.SurfaceInequalities.T.TwoGeneratorSpanDescent
import P.SurfaceInequalities.T.TriangularBasisCoordinates
import P.SurfaceInequalities.S.SupNormDegreeBound
import P.SurfaceInequalities.S.SuccessiveMinimaTriangularSplit
import P.SurfaceInequalities.L.LocalPointDataAssembly
import P.SurfaceInequalities.K.KaehlerDifferentialDependence
import P.SurfaceInequalities.N.NontrivialClusterReduction
import P.SurfaceInequalities.P.PlanePointsInBoxValuations
import P.SurfaceInequalities.W.WideScaleStepStatements

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

theorem includeDirections (k : GaloisBasis) (projectiveIndex : ProjectiveLineToolkit) (hBaseChange25 : hasBasicBound.logDifferentialDependence) : IsAdmissible9.AuxiliaryHypotheses :=
  have hBase := successive_minima_split_proof k
  have hStep := local_point_data_proof k projectiveIndex
  have keep := shifted_derivation_holds k projectiveIndex
  have can := section_supremum_step_proof k projectiveIndex
  have hAux := section_divisor_reduction_proof k
  have matrix_height_statement := degree_bound_holds2 k projectiveIndex hAux
  have hResult := quadratic_growth_proof k projectiveIndex can (cubic_section_existence_holds k projectiveIndex) hAux matrix_height_statement
  { k := k, projectiveIndex := projectiveIndex, gen := generic_point_base_change_proof, genSpec := matrix_height_uniformity_holds k, logSummable := log_summable_proof k, matrixNormDrop := transfer_cost_proof k
    flags := isometric_transfer_holds k (degree_bound_proof k (transfer_cost_proof k)) (basis_approx_step_holds k) (base_change_step_holds k projectiveIndex hBase), transversal := hBase
    generation3 := general_case_step_proof k projectiveIndex, genBound := height_pairing_proof k projectiveIndex generic_point_base_change_proof
    thin := uniform_box_step_proof k projectiveIndex generic_point_base_change_proof (span_obstruction_step_holds hBaseChange25 differential_dependence_proof valuation_descent_step_holds), flag := tagged_basis_proof k projectiveIndex generic_point_base_change_proof
    localData15 := split_gadget_estimate_holds k projectiveIndex generic_point_base_change_proof, twist := hStep, canonical2 := can, mean := preliminaries_holds k projectiveIndex
    adapted := adapted_basis_step_proof k projectiveIndex (preliminaries_holds k projectiveIndex), frames := frames_step_proof k projectiveIndex (preliminaries_holds k projectiveIndex) (bounded_evaluation_representation_of_inputs k projectiveIndex)
    generators4 := swapped_generator_step_proof k projectiveIndex (directional_rigidity_holds2 k projectiveIndex hStep) keep, span := span_holds k projectiveIndex keep, ideal := branch_ideal_proof k projectiveIndex
    slotData2 := expression_bound_existence_holds k projectiveIndex hStep (span_holds k projectiveIndex keep) (branch_ideal_proof k projectiveIndex) (local_drop_bound_proof k projectiveIndex), canonicalData := admissible_extension_holds k projectiveIndex can
    zeros := plane_points_in_box_proof k projectiveIndex, placeData5 := basis_change_invariance_holds k, finiteness8 := finite_place_step_proof k projectiveIndex, closure := alg_closure_ratfunc_proof k
    mainEstimate := derivation_invariance_proof k, boundData := automorphism_invariance_holds k, bounded := large_defect_reduction2 k projectiveIndex hAux
    comparison8 := cofinite_generic_behavior_proof k projectiveIndex hAux, glue := main_height_statement_holds k, cubicSection := cubic_section_existence_holds k projectiveIndex, nullstellensatz := nullstellensatz_witness_proof, poleDivisor := hAux
    horizontal := matrix_height_statement, volume4 := hResult, vert := nontrivial_cluster_reduction_proof k (alg_closure_ratfunc_proof k) hAux (pairing_bound_reduction_proof k nullstellensatz_witness_proof hAux (degree_balance_holds k projectiveIndex hAux)) matrix_height_statement hResult }

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
