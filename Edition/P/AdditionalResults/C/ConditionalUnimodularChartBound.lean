/- Reading edition
Assembles norm, submultiplicativity, monodromy and related analytic inputs to establish
the unimodular change of coordinates statement giving bounded polynomial charts around
zeros.
-/

import P.AdditionalResults.A.AnalyticConsequencesAssembly
import P.AdditionalResults.W.WeightedNormAndAnalyticityBasics
import P.AdditionalResults.T.TruncationTailAndReindexBounds
import P.AdditionalResults.S.SliceEvaluationCompatibility
import P.AdditionalResults.W.WeightedNormPowerSeriesDivision
import P.AdditionalResults.C.ConvergentSeriesRingAndStandardBases
import P.AdditionalResults.M.MonomialRelationExponentReduction
import P.AdditionalResults.C.ConstantRankAnalyticCurve
import P.AdditionalResults.P.PrimeCountViaAlgebraicClosure
import P.AdditionalResults.C.CharacterTowerRefinementToolkit
import P.AdditionalResults.R.RepresentableFunctionClosureProperties
import P.AdditionalResults.G.GenericLogarithmicShiftSelection
import P.AdditionalResults.W.WeierstrassDivisionIntegrality
import P.AdditionalResults.P.ParameterProductAndMainReduction
import P.AdditionalResults.I.ImplicitParametrizationOfTowers
import P.AdditionalResults.S.SiegelAuxiliaryPolynomialBounds
import P.AdditionalResults.F.FullTowerRootClustering
import P.AdditionalResults.M.ModelledFunctionsAndDimensionReduction
import P.AdditionalResults.H.HeckeDivisorAndImaginaryPartBounds
import P.AdditionalResults.M.ModularMainTheoremReduction
import P.AdditionalResults.R.RelationRankInduction
import P.AdditionalResults.C.CoordinateDataTransferLemmas
import P.AdditionalResults.Q.QExpansionModelledFunctions
import P.AdditionalResults.R.RationalLinearAlgebraAndGridBounds
import P.AdditionalResults.A.AnalyticGermAlgebraicRelations
import P.AdditionalResults.T.TowerStepPolynomialReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.AlgIndependence

theorem unimodular_chart_bound_holds : ModularFiniteness.F.analyticFiber := by
  have hUniform := ModularFiniteness.B.ConvergentSeriesBasics.norm_seminorm_props
  have hPeriodic3 := ModularFiniteness.B.ConvergentSeriesBasics.norm_submultiplicative
  have hMonodromy := ModularFiniteness.B.ConvergentSeriesBasics.norm_monotone
  have hMonodromy2 := ModularFiniteness.B.ConvergentSeriesBasics.summable_series_limit
  have hTorsion4 := ModularFiniteness.B.ConvergentSeriesBasics.eval_homomorphism_props
  have hRegAux := ModularFiniteness.B.ConvergentSeriesBasics.analytic_iff_convergent
  have hRegular16 := ModularFiniteness.B.ConvergentSeriesBasics.series_unique_one_var
  have hFrameSpec := ModularFiniteness.B.TruncationAndReindexing.truncation_tail_bound
  have hFrameBound := ModularFiniteness.B.TruncationAndReindexing.evaluation_rank_bound_proof
  have hFrameCount := ModularFiniteness.B.TruncationAndReindexing.norm_reindex_le2
  have hLattice2 := ModularFiniteness.B.SliceEvaluation.eval_slice_compat_holds
  have hTraceData := ModularFiniteness.B.WeightedDivision.perturbed_division
  have hTraceAux := ModularFiniteness.B.WeightedDivision.weighted_radius_leading_monomial
  have hTraceTail := ModularFiniteness.B.WeightedDivision.weierstrass_division
  have hAssemble := ModularFiniteness.B.ConvergentPowerSeriesRing.bounded_ideal_division_of_axioms hUniform hPeriodic3 hMonodromy hTraceData
  have hAssembleBound := ModularFiniteness.B.ConvergentPowerSeriesRing.finite_generation_of_axioms hUniform hPeriodic3 hMonodromy hTraceData
  have hModBound := ModularFiniteness.B.ConvergentPowerSeriesRing.main_of_norm_division_finiteness hUniform hPeriodic3 hMonodromy hFrameBound hAssemble hAssembleBound
  have hBInput := ModularFiniteness.B.bounded_specialization_lifts2
  have hFinal9 := ModularFiniteness.B.ConstantRankCurve.constant_rank_curve
  have hLocInput := ModularFiniteness.B.Base2.prime_count_bound
  obtain ⟨exists_weierstrass_div, exists_invariant_chart_of_good_prime, hTriple, hMatrix2, -⟩ := ModularFiniteness.B.analytic_toolkit_assembly hUniform hPeriodic3 hMonodromy hMonodromy2 hTorsion4 hRegAux hRegular16 hFrameSpec hFrameBound hFrameCount hLattice2
    hTraceData hTraceAux hTraceTail hAssemble hAssembleBound hModBound hBInput hFinal9 hLocInput
  have hPackage : ModularFiniteness.F.analyticToolkit := ⟨exists_weierstrass_div, exists_invariant_chart_of_good_prime, hTriple, hMatrix2⟩
  have pf := ModularFiniteness.F.CharacterToolkit.pigeonholeLargeSubfamily_holds
  have pc := ModularFiniteness.F.CharacterToolkit.coveringLargeSubfamily_holds
  have hIterAux := ModularFiniteness.F.CharacterToolkit.eventuallyNearOrigin_holds
  have hIterMul := ModularFiniteness.F.CharacterToolkit.dominatesTrans_holds
  have hGrowth17 := ModularFiniteness.F.CharacterToolkit.commonRefinement_holds
  have hDecay2 := ModularFiniteness.F.CharacterToolkit.modelTransfer_holds
  have hStepBound8 := ModularFiniteness.F.CharacterToolkit.towerTransfer_holds
  have hOffset := ModularFiniteness.F.CharacterToolkit.adjoinLambdaParams_holds
  have hWidth4 := ModularFiniteness.F.CharacterToolkit.adjoinCharacters_holds
  have hHeight9 := ModularFiniteness.F.CharacterToolkit.rescaleCharacter_holds
  have hDepth4 := ModularFiniteness.F.CharacterToolkit.rescaleCoeffsAdmissible_holds
  have hRootLow := ModularFiniteness.F.RepresentableClosure.closedUnderAdd_holds
  have hRootHigh := ModularFiniteness.F.RepresentableClosure.closedUnderMul_holds
  have hCoeffBound11 := ModularFiniteness.F.RepresentableClosure.representable_smul_seq
  have hDegBound11 := ModularFiniteness.F.RepresentableClosure.representable_fderiv
  have hNormBound20 := ModularFiniteness.F.RepresentableClosure.representable_const_and_coords
  have hFinite19 := ModularFiniteness.F.subfamily_closed
  have f2 := ModularFiniteness.F.binaryField_holds
  have hRowNorm := ModularFiniteness.F.WeierstrassIntegrality.finite_generation_mod_system exists_weierstrass_div
  have hColNorm := ModularFiniteness.F.WeierstrassIntegrality.integral_dependence_of_division exists_weierstrass_div
  have norm : ModularFiniteness.F.integralFractionGeneratorBounds := ModularFiniteness.F.reduction_of_hypotheses f2 hIterAux hStepBound8 hDepth4 pf
  have hParam2 := ModularFiniteness.F.ParamProductReduction.main_reduction3 f2 hRowNorm hColNorm norm hPackage
  have ga := ModularFiniteness.F.implicit_parametrization
  have gb := ModularFiniteness.F.bordered_jacobian_modelled
  have hColAux := ModularFiniteness.F.AuxiliaryPolynomialConstruction.auxiliary_bounds_of_finiteness hRowNorm
  have hColBound := ModularFiniteness.F.FullTowerConcentration.false_of_full_tower_ell_zero hColNorm
  have hColTail := ModularFiniteness.F.FullTowerConcentration.concentration_of_full_tower hColNorm
  have hFAssembly := ModularFiniteness.F.analytic_toolkit_assembly hPackage pf pc hIterAux hIterMul hGrowth17 hDecay2 hStepBound8 hOffset hWidth4 hHeight9
    hRootLow hRootHigh hCoeffBound11 hDegBound11 hNormBound20 hFinite19 hParam2 ga gb hColAux hColBound hColTail
  exact hFAssembly

end ModularFiniteness.AlgIndependence
